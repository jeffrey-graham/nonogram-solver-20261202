// Clean-sheet deterministic Nonogram solver (Node 22).
// Windowed O(L*K) line propagator, overflow-proof exact-line sum-product BP
// (fast, converged, safe attenuated backbone + smooth cascade + probe-cascade),
// belief-guided exact DFS, and cell-focused 2-WL CDCL SAT solver.

import { mkdirSync, readdirSync, readFileSync, writeFileSync } from 'node:fs';
import { join } from 'node:path';

const U = 0, F = 1, E = 2;
const sig = (x) => (x > 12 ? 1 - 6e-6 : x < -12 ? 6e-6 : 1 / (1 + Math.exp(-x)));

function readPuzzle(text) {
  const ls = text.trim().split('\n');
  const [w, h] = ls[0].trim().split(/\s+/).map(Number);
  const parse = (s) => {
    const t = s.trim();
    return t === '0' || t === '' ? [] : t.split(/\s+/).map(Number);
  };
  const rows = [], cols = [];
  for (let y = 0; y < h; y++) rows.push(parse(ls[1 + y]));
  for (let x = 0; x < w; x++) cols.push(parse(ls[1 + h + x]));
  return { w, h, rows, cols };
}

function formatGrid(p, g) {
  const out = [];
  for (let y = 0; y < p.h; y++) {
    let s = '';
    for (let x = 0, b = y * p.w; x < p.w; x++) s += g[b + x] === F ? '#' : '.';
    out.push(s);
  }
  return out.join('\n') + '\n';
}

// Cell-focused 2-Watched-Literal CDCL SAT Solver (1-UIP, minimization, Luby)
class CellCDCL {
  constructor(nVars, nCells) {
    this.nVars = nVars;
    this.nCells = nCells;
    this.cl = [];
    this.w = Array.from({ length: 2 * nVars }, () => []);
    this.val = new Int8Array(nVars).fill(-1);
    this.lvl = new Int32Array(nVars);
    this.rsn = new Int32Array(nVars).fill(-1);
    this.ph = new Int8Array(nVars);
    this.tr = new Int32Array(nVars);
    this.lim = [];
    this.tLen = 0;
    this.qh = 0;
    this.act = new Float64Array(nVars);
    this.inc = 1;
    this.hp = new Int32Array(nCells);
    this.pos = new Int32Array(nCells);
    this.hLen = nCells;
    for (let v = 0; v < nCells; v++) this.hp[v] = this.pos[v] = v;
    this.seen = new Uint8Array(nVars);
    this.unsat = false;
    this.confl = 0;
  }

  up(i) {
    const { hp, pos, act } = this, v = hp[i], av = act[v];
    while (i > 0) {
      const p = (i - 1) >> 1, pv = hp[p];
      if (av <= act[pv]) break;
      hp[i] = pv; pos[pv] = i; i = p;
    }
    hp[i] = v; pos[v] = i;
  }

  down(i) {
    const { hp, pos, act, hLen } = this, v = hp[i], av = act[v];
    for (;;) {
      const l = (i << 1) + 1;
      if (l >= hLen) break;
      const r = l + 1, c = r < hLen && act[hp[r]] > act[hp[l]] ? r : l, cv = hp[c];
      if (act[cv] <= av) break;
      hp[i] = cv; pos[cv] = i; i = c;
    }
    hp[i] = v; pos[v] = i;
  }

  pop() {
    const { hp, pos } = this, top = hp[0];
    pos[top] = -1;
    const last = hp[--this.hLen];
    if (this.hLen > 0) { hp[0] = last; pos[last] = 0; this.down(0); }
    return top;
  }

  ins(v) {
    if (v >= this.nCells || this.pos[v] >= 0) return;
    const i = this.hLen++;
    this.hp[i] = v; this.pos[v] = i; this.up(i);
  }

  bump(v) {
    if (v >= this.nCells) return;
    if ((this.act[v] += this.inc) > 1e100) {
      for (let i = 0; i < this.nCells; i++) this.act[i] *= 1e-100;
      this.inc *= 1e-100;
    }
    if (this.pos[v] >= 0) this.up(this.pos[v]);
  }

  rebuild() {
    this.hLen = 0;
    this.pos.fill(-1);
    for (let v = 0; v < this.nCells; v++) if (this.val[v] === -1) this.ins(v);
  }

  lv(l) { const v = this.val[l >> 1]; return v === -1 ? -1 : v ^ (l & 1); }

  assign(l, rsn) {
    const v = l >> 1, s = (l & 1) ^ 1;
    this.val[v] = s;
    if (v < this.nCells) this.ph[v] = s;
    this.lvl[v] = this.lim.length;
    this.rsn[v] = rsn;
    this.tr[this.tLen++] = l;
  }

  add(lits) {
    if (this.unsat) return;
    const c = [];
    for (let i = 0; i < lits.length; i++) {
      const l = lits[i], v = this.lv(l);
      if (v === 1) return;
      if (v !== 0) c.push(l);
    }
    if (!c.length) { this.unsat = true; return; }
    if (c.length === 1) {
      this.assign(c[0], -1);
      if (this.prop() !== -1) this.unsat = true;
      return;
    }
    const a = Int32Array.from(c), id = this.cl.length;
    this.cl.push(a);
    this.w[a[0] ^ 1].push(id); this.w[a[1] ^ 1].push(id);
  }

  prop() {
    const { cl, w, tr } = this;
    while (this.qh < this.tLen) {
      const p = tr[this.qh++], ws = w[p], fl = p ^ 1;
      let j = 0;
      for (let i = 0; i < ws.length; i++) {
        const cid = ws[i], c = cl[cid];
        if (c[0] === fl) { c[0] = c[1]; c[1] = fl; }
        const f = c[0];
        if (this.lv(f) === 1) { ws[j++] = cid; continue; }
        let ok = false;
        for (let k = 2; k < c.length; k++) {
          if (this.lv(c[k]) !== 0) {
            c[1] = c[k]; c[k] = fl; w[c[1] ^ 1].push(cid);
            ok = true; break;
          }
        }
        if (ok) continue;
        ws[j++] = cid;
        if (this.lv(f) === 0) {
          for (let m = i + 1; m < ws.length; m++) ws[j++] = ws[m];
          ws.length = j; this.qh = this.tLen;
          return cid;
        }
        this.assign(f, cid);
      }
      ws.length = j;
    }
    return -1;
  }

  bt(tl) {
    const lim = this.lim[tl];
    for (let i = this.tLen - 1; i >= lim; i--) {
      const v = this.tr[i] >> 1;
      this.val[v] = -1; this.rsn[v] = -1;
      if (v < this.nCells) this.ins(v);
    }
    this.tLen = this.qh = lim;
    this.lim.length = tl;
  }

  analyze(cid) {
    const { cl, seen, lvl, rsn, tr } = this, cur = this.lim.length;
    const learnt = [0], clr = [];
    let pathC = 0, p = -1, idx = this.tLen - 1;
    for (;;) {
      const c = cl[cid];
      for (let i = p === -1 ? 0 : 1; i < c.length; i++) {
        const q = c[i], v = q >> 1;
        if (!seen[v] && lvl[v] > 0) {
          this.bump(v); seen[v] = 1; clr.push(v);
          if (lvl[v] >= cur) pathC++; else learnt.push(q);
        }
      }
      while (!seen[tr[idx] >> 1]) idx--;
      p = tr[idx--];
      const pv = p >> 1;
      seen[pv] = 0;
      if (--pathC === 0) break;
      cid = rsn[pv];
    }
    learnt[0] = p ^ 1;
    let outLen = 1;
    for (let i = 1; i < learnt.length; i++) {
      const q = learnt[i], r = rsn[q >> 1];
      let red = false;
      if (r !== -1) {
        red = true;
        for (let k = 1; k < cl[r].length; k++) {
          const rv = cl[r][k] >> 1;
          if (lvl[rv] > 0 && !seen[rv]) { red = false; break; }
        }
      }
      if (!red) learnt[outLen++] = q;
    }
    learnt.length = outLen;
    let btLvl = 0, mxI = 1;
    for (let i = 1; i < learnt.length; i++) {
      const lv = lvl[learnt[i] >> 1];
      if (lv > btLvl) { btLvl = lv; mxI = i; }
    }
    for (let i = 0; i < clr.length; i++) seen[clr[i]] = 0;
    if (learnt.length > 1) { const t = learnt[1]; learnt[1] = learnt[mxI]; learnt[mxI] = t; }
    this.inc /= 0.95;
    return { learnt, btLvl };
  }

  luby(i) {
    let sz = 1, seq = 0;
    while (sz < i + 1) { seq++; sz = 2 * sz + 1; }
    while (sz - 1 !== i) { sz = (sz - 1) >> 1; seq--; i %= sz; }
    return 1 << seq;
  }

  solve(maxC) {
    if (this.unsat || this.prop() !== -1) { this.unsat = true; return false; }
    let rIdx = 0, nextR = 64, sinceR = 0;
    while (this.confl < maxC) {
      const cf = this.prop();
      if (cf !== -1) {
        this.confl++; sinceR++;
        if (!this.lim.length) { this.unsat = true; return false; }
        const { learnt, btLvl } = this.analyze(cf);
        this.bt(btLvl);
        if (learnt.length === 1) this.assign(learnt[0], -1);
        else {
          const c = Int32Array.from(learnt), id = this.cl.length;
          this.cl.push(c);
          this.w[c[0] ^ 1].push(id); this.w[c[1] ^ 1].push(id);
          this.assign(c[0], id);
        }
      } else {
        if (sinceR >= nextR) {
          if (this.lim.length) this.bt(0);
          nextR = 64 * this.luby(++rIdx); sinceR = 0;
        }
        let nv = -1;
        while (this.hLen > 0) { const v = this.pop(); if (this.val[v] === -1) { nv = v; break; } }
        if (nv === -1) {
          for (let v = this.nCells; v < this.nVars; v++) if (this.val[v] === -1) { nv = v; break; }
          if (nv === -1) return true;
        }
        this.lim.push(this.tLen);
        this.assign((nv << 1) | (this.ph[nv] ? 0 : 1), -1);
      }
    }
    return null;
  }
}

// Core Nonogram Solver: Exact Propagator + Exact-Line BP + Portfolio
class NonogramSolver {
  constructor(p) {
    this.p = p;
    const W = (this.W = p.w), H = (this.H = p.h), N = (this.N = W * H);
    const maxL = Math.max(W, H);
    let maxK = 0;
    for (const c of p.rows) if (c.length > maxK) maxK = c.length;
    for (const c of p.cols) if (c.length > maxK) maxK = c.length;

    const minS = (c) => {
      const a = new Int32Array(c.length);
      for (let j = 0, pos = 0; j < c.length; j++) { a[j] = pos; pos += c[j] + 1; }
      return a;
    };
    const maxS = (c, L) => {
      const a = new Int32Array(c.length);
      for (let j = c.length - 1, pos = L; j >= 0; j--) { pos -= c[j]; a[j] = pos--; }
      return a;
    };
    this.rMin = p.rows.map(minS); this.rMax = p.rows.map((c) => maxS(c, W));
    this.cMin = p.cols.map(minS); this.cMax = p.cols.map((c) => maxS(c, H));

    this.ep = new Int32Array(maxL + 1);
    this.fp = new Int32Array(maxL + 1);
    this.fwd = new Uint8Array((maxK + 1) * (maxL + 2));
    this.bwd = new Uint8Array((maxK + 1) * (maxL + 2));
    this.fDiff = new Int32Array(maxL + 2);
    this.lBuf = new Uint8Array(maxL);
    this.oBuf = new Uint8Array(maxL);
    this.dRow = new Uint8Array(H);
    this.dCol = new Uint8Array(W);
    this.tr = new Int32Array(N + 4);

    this.pB = new Float64Array(maxL);
    this.qB = new Float64Array(maxL);
    this.prefP = new Float64Array(maxL + 1);
    this.invP = new Float64Array(maxL + 1);
    this.lPB = new Float64Array(maxL + 1);
    this.zP = new Int32Array(maxL + 1);
    this.bF = new Float64Array((maxK + 1) * (maxL + 2));
    this.bB = new Float64Array((maxK + 1) * (maxL + 2));
    this.fLS = new Float64Array(maxL + 2);
    this.bLS = new Float64Array(maxL + 2);
    this.bFD = new Float64Array(maxL + 2);
    this.rIn = new Float64Array(W); this.rOut = new Float64Array(W);
    this.cIn = new Float64Array(H); this.cOut = new Float64Array(H);

    this.work = 0;
    this.bpUsed = 0;
    this.bpCap = 1380;
    this.cdclUsed = 0;
    this.cdclCap = 24000;
  }

  verifyLine(buf, L, clue) {
    const k = clue.length;
    let j = 0, run = 0;
    for (let i = 0; i < L; i++) {
      if (buf[i] === F) run++;
      else if (run > 0) { if (j >= k || clue[j] !== run) return false; j++; run = 0; }
    }
    if (run > 0) { if (j >= k || clue[j] !== run) return false; j++; }
    return j === k;
  }

  countBad(cand) {
    const { W, H, p, lBuf } = this;
    let bad = 0;
    for (let y = 0; y < H; y++) {
      for (let x = 0, b = y * W; x < W; x++) lBuf[x] = cand[b + x];
      if (!this.verifyLine(lBuf, W, p.rows[y])) bad++;
    }
    for (let x = 0; x < W; x++) {
      for (let y = 0; y < H; y++) lBuf[y] = cand[y * W + x];
      if (!this.verifyLine(lBuf, H, p.cols[x])) bad++;
    }
    return bad;
  }

  verifyGrid(g) {
    for (let i = 0; i < this.N; i++) if (g[i] === U) return false;
    return this.countBad(g) === 0;
  }

  // Exact windowed O(L * K) line propagator (also fills ep/fwd/bwd for SAT encoding)
  solveLine(line, L, clue, minS, maxS, out) {
    const k = clue.length;
    if (k === 0) {
      for (let i = 0; i < L; i++) { if (line[i] === F) return false; out[i] = E; }
      return true;
    }
    if (minS[k - 1] + clue[k - 1] > L) return false;

    const { ep, fp, fwd, bwd, fDiff } = this;
    ep[0] = fp[0] = 0;
    for (let i = 0; i < L; i++) {
      const c = line[i];
      ep[i + 1] = ep[i] + (c === E ? 1 : 0);
      fp[i + 1] = fp[i] + (c === F ? 1 : 0);
    }

    const W1 = L + 1, W2 = L + 2;
    fwd.fill(0, 0, (k + 1) * W1);
    bwd.fill(0, 0, (k + 1) * W2);

    for (let i = 0; i <= L && fp[i] === 0; i++) fwd[i] = 1;
    for (let j = 1; j <= k; j++) {
      const len = clue[j - 1], iLo = minS[j - 1] + len, iHi = j < k ? maxS[j] - 1 : L;
      const xS = maxS[j - 1], rJ = j * W1, rP = (j - 1) * W1;
      for (let i = iLo; i <= iHi; i++) {
        let ok = i > iLo && line[i - 1] !== F && fwd[rJ + i - 1] === 1;
        if (!ok) {
          const s = i - len;
          if (s <= xS && ep[i] === ep[s]) {
            ok = j === 1 ? fwd[s] === 1 : line[s - 1] !== F && fwd[rP + s - 1] === 1;
          }
        }
        if (ok) fwd[rJ + i] = 1;
      }
    }
    if (!fwd[k * W1 + L]) return false;

    const totF = fp[L];
    for (let i = L; i >= 0 && fp[i] === totF; i--) bwd[k * W2 + i] = 1;
    for (let j = k - 1; j >= 0; j--) {
      const len = clue[j], mS = minS[j], xS = maxS[j];
      const bLo = j > 0 ? minS[j - 1] + clue[j - 1] + 1 : 0, rJ = j * W2, rN = (j + 1) * W2;
      for (let i = xS; i >= bLo; i--) {
        let ok = i < xS && line[i] !== F && bwd[rJ + i + 1] === 1;
        if (!ok) {
          const e = i + len;
          if (i >= mS && ep[e] === ep[i]) {
            ok = j === k - 1 ? bwd[rN + e] === 1 : line[e] !== F && bwd[rN + e + 1] === 1;
          }
        }
        if (ok) bwd[rJ + i] = 1;
      }
    }

    fDiff.fill(0, 0, L + 1);
    for (let j = 0; j < k; j++) {
      const len = clue[j], fR = j * W1, bR = (j + 1) * W2;
      for (let s = minS[j]; s <= maxS[j]; s++) {
        const e = s + len;
        if (ep[e] !== ep[s]) continue;
        if (!(j === 0 ? fwd[s] === 1 : line[s - 1] !== F && fwd[fR + s - 1] === 1)) continue;
        if (!(j === k - 1 ? bwd[bR + e] === 1 : line[e] !== F && bwd[bR + e + 1] === 1)) continue;
        fDiff[s]++; fDiff[e]--;
      }
    }

    let run = 0;
    for (let c = 0; c < L; c++) {
      run += fDiff[c];
      const cur = line[c];
      if (cur !== U) { if (cur === F && run <= 0) return false; out[c] = cur; continue; }
      const canF = run > 0;
      let canE = false;
      for (let j = 0; j <= k; j++) if (fwd[j * W1 + c] === 1 && bwd[j * W2 + c + 1] === 1) { canE = true; break; }
      if (!canF && !canE) return false;
      out[c] = canF && canE ? U : canF ? F : E;
    }
    return true;
  }

  // Exact constraint propagation; status: 1=solved, 0=stuck, -1=contradiction, -2=workLimit
  propagate(grid, initAll, dR, dC, workLim, trailStart = -1) {
    const { W, H, p, lBuf, oBuf, dRow, dCol, rMin, rMax, cMin, cMax, tr } = this;
    if (initAll) { dRow.fill(1); dCol.fill(1); }
    else { dRow.set(dR); dCol.set(dC); }
    let tLen = trailStart, more = true;

    const pass = (count, len, isRow) => {
      const dSelf = isRow ? dRow : dCol, dOth = isRow ? dCol : dRow;
      const clues = isRow ? p.rows : p.cols;
      const mn = isRow ? rMin : cMin, mx = isRow ? rMax : cMax;
      for (let a = 0; a < count; a++) {
        if (!dSelf[a]) continue;
        dSelf[a] = 0;
        let unk = 0;
        for (let b = 0; b < len; b++) {
          const v = grid[isRow ? a * W + b : b * W + a];
          lBuf[b] = v;
          if (v === U) unk++;
        }
        if (unk === 0) { if (!this.verifyLine(lBuf, len, clues[a])) return -1; continue; }
        if (++this.work > workLim) return -2;
        if (!this.solveLine(lBuf, len, clues[a], mn[a], mx[a], oBuf)) return -1;
        for (let b = 0; b < len; b++) {
          if (oBuf[b] !== lBuf[b]) {
            const idx = isRow ? a * W + b : b * W + a;
            grid[idx] = oBuf[b];
            if (tLen >= 0) tr[tLen++] = idx;
            dOth[b] = 1;
            more = true;
          }
        }
      }
      return 0;
    };

    while (more) {
      more = false;
      const s1 = pass(H, W, true); if (s1 < 0) return { status: s1, trailEnd: tLen };
      const s2 = pass(W, H, false); if (s2 < 0) return { status: s2, trailEnd: tLen };
    }
    for (let i = 0; i < this.N; i++) if (grid[i] === U) return { status: 0, trailEnd: tLen };
    return { status: this.verifyGrid(grid) ? 1 : -1, trailEnd: tLen };
  }

  propCell(g, c, val, dr, dc, workAdd, trailStart = -1) {
    g[c] = val;
    dr.fill(0); dc.fill(0);
    dr[(c / this.W) | 0] = 1; dc[c % this.W] = 1;
    return this.propagate(g, false, dr, dc, this.work + workAdd, trailStart);
  }

  // Overflow/underflow-proof O(L * K) exact-line Sum-Product BP (O(1) block products)
  lineBP(pIn, L, clue, minS, maxS, outLO) {
    const k = clue.length;
    if (k === 0) {
      for (let i = 0; i < L; i++) { if (pIn[i] >= 1) return false; outLO[i] = -12; }
      return true;
    }
    if (minS[k - 1] + clue[k - 1] > L) return false;
    const K1 = k + 1;
    const { pB, qB, prefP, invP, lPB, zP, bF: fwd, bB: bwd, fLS, bLS, bFD } = this;
    zP[0] = 0; prefP[0] = 1; invP[0] = 1;
    let fastP = true;
    for (let i = 0; i < L; i++) {
      const pi = pIn[i], pb = pi * 2;
      pB[i] = pb; qB[i] = (1 - pi) * 2;
      if (pi <= 0) {
        zP[i + 1] = zP[i] + 1;
        prefP[i + 1] = 1; invP[i + 1] = 1;
      } else {
        zP[i + 1] = zP[i];
        const np = prefP[i] * pb;
        if (np < 1e-100 || np > 1e100) { fastP = false; prefP[i + 1] = 1; invP[i + 1] = 1; }
        else { prefP[i + 1] = np; invP[i + 1] = 1 / np; }
      }
    }
    let hasLog = false;
    const ensureLog = () => {
      if (hasLog) return;
      lPB[0] = 0;
      for (let t = 0; t < L; t++) lPB[t + 1] = lPB[t] + (pB[t] > 0 ? Math.log(pB[t]) : 0);
      hasLog = true;
    };

    fwd.fill(0, 0, (L + 1) * K1);
    fwd[0] = 1; fLS[0] = 0;
    let anyS = false;

    for (let i = 1; i <= L; i++) {
      const bI = i * K1, pI = (i - 1) * K1, qi = qB[i - 1];
      let fScale = fLS[i - 1], fShift = 1, mx = 0;
      if (i <= maxS[0]) { const v = fwd[pI] * qi; fwd[bI] = v; if (v > mx) mx = v; }
      for (let j = 1; j <= k; j++) {
        const len = clue[j - 1];
        if (i > (j < k ? maxS[j] - 1 : L)) continue;
        let val = fwd[pI + j] * qi * fShift;
        const s = i - len;
        if (s >= minS[j - 1] && s <= maxS[j - 1] && zP[i] === zP[s]) {
          const base = j === 1 ? fwd[s * K1] : fwd[(s - 1) * K1 + j - 1] * qB[s - 1];
          if (base > 0) {
            const ls = j === 1 ? fLS[s] : fLS[s - 1];
            let prod = base;
            if (fastP) prod *= prefP[i] * invP[s];
            else for (let t = s; t < i; t++) prod *= pB[t];
            if (ls === fScale && prod > 1e-150 && prod < 1e150) {
              val += prod;
            } else {
              let lt;
              if (prod > 1e-300 && Number.isFinite(prod)) lt = Math.log(prod) + (ls - fScale);
              else { ensureLog(); lt = Math.log(base) + (lPB[i] - lPB[s]) + (ls - fScale); }
              if (lt > 100) {
                const sh = lt - 50, dec = Math.exp(-sh);
                for (let u = 0; u < j; u++) fwd[bI + u] *= dec;
                val *= dec; mx *= dec; fScale += sh; fShift *= dec; lt = 50; anyS = true;
              } else if (mx === 0 && val === 0 && lt < -100) {
                let laterPos = false;
                if (qi > 0 && fShift > 0) {
                  for (let u = j + 1; u <= k; u++) if (i <= (u < k ? maxS[u] - 1 : L) && fwd[pI + u] > 0) { laterPos = true; break; }
                }
                if (!laterPos) { fScale += lt; fShift = 0; lt = 0; anyS = true; }
              }
              if (lt > -700) val += Math.exp(lt);
            }
          }
        }
        fwd[bI + j] = val;
        if (val > mx) mx = val;
      }
      if (mx > 0 && (mx < 1e-50 || mx > 1e50)) {
        const inv = 1 / mx;
        for (let j = 0; j <= k; j++) fwd[bI + j] *= inv;
        fLS[i] = fScale + Math.log(mx); anyS = true;
      } else fLS[i] = fScale;
    }

    const fTot = fwd[L * K1 + k];
    if (!(fTot > 0) || !Number.isFinite(fTot)) return false;
    const invT = 1 / fTot;

    bwd.fill(0, 0, (L + 1) * K1);
    bwd[L * K1 + k] = 1; bLS[L] = 0;
    const minEndLast = minS[k - 1] + clue[k - 1];
    for (let i = L - 1; i >= 0; i--) {
      const bI = i * K1, nI = (i + 1) * K1, qi = qB[i];
      let bScale = bLS[i + 1], bShift = 1, mx = 0;
      if (i >= minEndLast) { const v = bwd[nI + k] * qi; bwd[bI + k] = v; if (v > mx) mx = v; }
      for (let j = k - 1; j >= 0; j--) {
        const len = clue[j], bLo = j > 0 ? minS[j - 1] + clue[j - 1] + 1 : 0;
        if (i < bLo || i > maxS[j]) continue;
        let val = qi * bwd[nI + j] * bShift;
        if (i >= minS[j]) {
          const e = i + len;
          if (zP[e] === zP[i]) {
            const base = j === k - 1 ? bwd[e * K1 + k] : qB[e] * bwd[(e + 1) * K1 + j + 1];
            if (base > 0) {
              const rs = j === k - 1 ? bLS[e] : bLS[e + 1];
              let prod = base;
              if (fastP) prod *= prefP[e] * invP[i];
              else for (let t = i; t < e; t++) prod *= pB[t];
              if (rs === bScale && prod > 1e-150 && prod < 1e150) {
                val += prod;
              } else {
                let lt;
                if (prod > 1e-300 && Number.isFinite(prod)) lt = Math.log(prod) + (rs - bScale);
                else { ensureLog(); lt = Math.log(base) + (lPB[e] - lPB[i]) + (rs - bScale); }
                if (lt > 100) {
                  const sh = lt - 50, dec = Math.exp(-sh);
                  for (let u = j + 1; u <= k; u++) bwd[bI + u] *= dec;
                  val *= dec; mx *= dec; bScale += sh; bShift *= dec; lt = 50; anyS = true;
                } else if (mx === 0 && val === 0 && lt < -100) {
                  let laterPos = false;
                  if (qi > 0 && bShift > 0) {
                    for (let u = j - 1; u >= 0; u--) if (i <= maxS[u] && bwd[nI + u] > 0) { laterPos = true; break; }
                  }
                  if (!laterPos) { bScale += lt; bShift = 0; lt = 0; anyS = true; }
                }
                if (lt > -700) val += Math.exp(lt);
              }
            }
          }
        }
        bwd[bI + j] = val;
        if (val > mx) mx = val;
      }
      if (mx > 0 && (mx < 1e-50 || mx > 1e50)) {
        const inv = 1 / mx;
        for (let j = 0; j <= k; j++) bwd[bI + j] *= inv;
        bLS[i] = bScale + Math.log(mx); anyS = true;
      } else bLS[i] = bScale;
    }

    const logT = anyS ? fLS[L] + Math.log(fTot) : 0;
    bFD.fill(0, 0, L + 1);
    for (let j = 0; j < k; j++) {
      const len = clue[j];
      for (let s = minS[j]; s <= maxS[j]; s++) {
        const e = s + len;
        if (zP[e] !== zP[s]) continue;
        const left = j === 0 ? fwd[s * K1] : fwd[(s - 1) * K1 + j] * qB[s - 1];
        if (!(left > 0)) continue;
        const right = j === k - 1 ? bwd[e * K1 + k] : qB[e] * bwd[(e + 1) * K1 + j + 1];
        if (!(right > 0)) continue;
        let w = 0;
        if (!anyS) {
          let prod = left * right;
          if (fastP) prod *= prefP[e] * invP[s];
          else for (let t = s; t < e; t++) prod *= pB[t];
          w = prod * invT;
        } else {
          ensureLog();
          const lw = Math.log(left) + Math.log(right) + (lPB[e] - lPB[s]) +
            (j === 0 ? fLS[s] : fLS[s - 1]) + (j === k - 1 ? bLS[e] : bLS[e + 1]) - logT;
          if (lw > -700) w = Math.exp(lw);
        }
        if (Number.isFinite(w) && w > 0) { bFD[s] += w; bFD[e] -= w; }
      }
    }

    let runF = 0;
    for (let c = 0; c < L; c++) {
      runF += bFD[c];
      const pi = pIn[c];
      if (pi <= 0) { outLO[c] = -14; continue; }
      if (pi >= 1) { outLO[c] = 14; continue; }
      let sumE = 0;
      for (let j = 0, fO = c * K1, bO = (c + 1) * K1; j <= k; j++) sumE += fwd[fO + j] * bwd[bO + j];
      const e0 = sumE > 0 ? (anyS ? 2 * Math.exp(Math.log(sumE) + fLS[c] + bLS[c + 1] - logT) : 2 * sumE * invT) : 0;
      const e1 = runF > 0 ? runF / pi : 0;
      let lo = 0;
      if (Number.isFinite(e0) && Number.isFinite(e1)) {
        if (e1 <= 0 && e0 > 0) lo = -12;
        else if (e0 <= 0 && e1 > 0) lo = 12;
        else if (e1 > 0 && e0 > 0) lo = Math.max(-12, Math.min(12, Math.log(e1 / e0)));
      } else if (Number.isFinite(e1) && !Number.isFinite(e0)) lo = -12;
      else if (Number.isFinite(e0) && !Number.isFinite(e1)) lo = 12;
      outLO[c] = lo;
    }
    return true;
  }

  runBP(g, lR, lC, maxIt, damp, eta) {
    const { W, H, p, rIn, rOut, cIn, cOut, rMin, rMax, cMin, cMax } = this;
    let used = 0;
    const sweep = (count, len, isRow) => {
      const inp = isRow ? rIn : cIn, out = isRow ? rOut : cOut;
      const src = isRow ? lC : lR, dst = isRow ? lR : lC;
      const clues = isRow ? p.rows : p.cols, mn = isRow ? rMin : cMin, mx = isRow ? rMax : cMax;
      let dm = 0;
      for (let a = 0; a < count; a++) {
        let hasU = false;
        for (let b = 0; b < len; b++) {
          const idx = isRow ? a * W + b : b * W + a, v = g[idx];
          inp[b] = v === F ? 1 : v === E ? 0 : sig(src[idx]);
          if (v === U) hasU = true;
        }
        if (!hasU) continue;
        if (!this.lineBP(inp, len, clues[a], mn[a], mx[a], out)) return -1;
        for (let b = 0; b < len; b++) {
          const idx = isRow ? a * W + b : b * W + a;
          if (g[idx] === U) {
            const nw = damp * dst[idx] + (1 - damp) * (eta * out[b]);
            const d = Math.abs(nw - dst[idx]);
            if (d > dm) dm = d;
            dst[idx] = nw;
          }
        }
      }
      return dm;
    };
    for (let it = 1; it <= maxIt; it++) {
      if (this.bpUsed >= this.bpCap) break;
      const m1 = sweep(H, W, true); if (m1 < 0) return { ok: false, used };
      const m2 = sweep(W, H, false); if (m2 < 0) return { ok: false, used };
      this.bpUsed++;
      used = it;
      if (it >= 6 && Math.max(m1, m2) < 0.02) break;
    }
    return { ok: true, used };
  }

  // Trail-based exact DFS with MRV + belief ordering
  exactDFS(startGrid, belief, maxWork) {
    const { W, H, tr } = this, g = startGrid.slice(), lim = this.work + maxWork;
    const dr = new Uint8Array(H), dc = new Uint8Array(W);
    const undo = (a, b) => { for (let i = b - 1; i >= a; i--) g[tr[i]] = U; };

    const r0 = this.propagate(g, true, null, null, lim, 0);
    if (r0.status === 1) return { sol: g, unsat: false };
    if (r0.status !== 0) return { sol: null, unsat: r0.status === -1 };

    let complete = true;
    const dfs = (tPos) => {
      if (this.work >= lim) { complete = false; return false; }
      let bestC = -1, minU = 1e9, bestCf = -1;
      const scan = (len, st, step) => {
        let c = 0;
        for (let t = 0; t < len; t++) if (g[st + t * step] === U) c++;
        if (c > 0 && c <= minU) {
          for (let t = 0; t < len; t++) {
            const idx = st + t * step;
            if (g[idx] === U) {
              const cf = belief ? Math.abs(belief[idx]) : 0;
              if (c < minU || cf > bestCf) { minU = c; bestCf = cf; bestC = idx; }
            }
          }
        }
      };
      for (let y = 0; y < H; y++) scan(W, y * W, 1);
      for (let x = 0; x < W; x++) scan(H, x, W);
      if (bestC < 0) return this.verifyGrid(g);

      const fv = belief ? (belief[bestC] >= 0 ? F : E) : F;
      for (let s = 0; s < 2; s++) {
        tr[tPos] = bestC;
        const r = this.propCell(g, bestC, s === 0 ? fv : fv === F ? E : F, dr, dc, lim - this.work, tPos + 1);
        if (r.status === 1) return true;
        if (r.status === 0 && dfs(r.trailEnd)) return true;
        undo(tPos, r.trailEnd);
        if (r.status === -2 || !complete) { complete = false; return false; }
      }
      return false;
    };
    return dfs(r0.trailEnd) ? { sol: g, unsat: false } : { sol: null, unsat: complete };
  }

  // Window-pruned SAT encoding (reusing solveLine DP tables) + Cell-focused 2-WL CDCL
  solveCDCL(g, totL, maxC) {
    const budget = Math.min(maxC, this.cdclCap - this.cdclUsed);
    if (budget <= 0) return { sol: null, unsat: false };
    const { W, H, N, p, rMin, rMax, cMin, cMax, lBuf, oBuf, ep, fwd, bwd } = this;
    let nv = N;
    const specs = [];

    const prep = (cells, L, clue, mn, mx) => {
      const k = clue.length;
      if (k === 0) { specs.push({ cells, L, k: 0, blocks: [] }); return true; }
      for (let i = 0; i < L; i++) lBuf[i] = g[cells[i]];
      if (!this.solveLine(lBuf, L, clue, mn, mx, oBuf)) return false;
      const W1 = L + 1, W2 = L + 2, blocks = [];
      for (let j = 0; j < k; j++) {
        const len = clue[j], starts = [];
        for (let s = mn[j]; s <= mx[j]; s++) {
          const e = s + len;
          if (ep[e] !== ep[s]) continue;
          if (!(j === 0 ? fwd[s] === 1 : lBuf[s - 1] !== F && fwd[j * W1 + s - 1] === 1)) continue;
          if (!(j === k - 1 ? bwd[(j + 1) * W2 + e] === 1 : lBuf[e] !== F && bwd[(j + 1) * W2 + e + 1] === 1)) continue;
          starts.push(s);
        }
        const m = starts.length, bV = new Array(m), pV = new Array(m);
        for (let i = 0; i < m; i++) { bV[i] = nv++; pV[i] = i === 0 ? bV[0] : nv++; }
        blocks.push({ len, starts, bV, pV });
      }
      specs.push({ cells, L, k, blocks });
      return true;
    };

    for (let y = 0; y < H; y++) {
      const c = new Int32Array(W);
      for (let x = 0; x < W; x++) c[x] = y * W + x;
      if (!prep(c, W, p.rows[y], rMin[y], rMax[y])) return { sol: null, unsat: true };
    }
    for (let x = 0; x < W; x++) {
      const c = new Int32Array(H);
      for (let y = 0; y < H; y++) c[y] = y * W + x;
      if (!prep(c, H, p.cols[x], cMin[x], cMax[x])) return { sol: null, unsat: true };
    }

    const sat = new CellCDCL(nv, N), P = (v) => v << 1, Q = (v) => (v << 1) | 1;
    for (let i = 0; i < N; i++) if (g[i] === F) sat.add([P(i)]); else if (g[i] === E) sat.add([Q(i)]);

    for (const { cells, L, k, blocks } of specs) {
      if (k === 0) { for (let i = 0; i < L; i++) sat.add([Q(cells[i])]); continue; }
      const cov = Array.from({ length: L }, () => []);
      for (let j = 0; j < k; j++) {
        const { len, starts, bV, pV } = blocks[j], m = starts.length;
        if (!m) { sat.unsat = true; break; }
        sat.add([P(pV[m - 1])]);
        for (let i = 1; i < m; i++) {
          const b = bV[i], pc = pV[i], pp = pV[i - 1];
          sat.add([Q(b), P(pc)]); sat.add([Q(pp), P(pc)]);
          sat.add([Q(pc), P(b), P(pp)]); sat.add([Q(pp), Q(b)]);
        }
        if (j > 0) {
          const pr = blocks[j - 1];
          for (let i = 0, ptr = -1; i < m; i++) {
            const mp = starts[i] - pr.len - 1;
            while (ptr + 1 < pr.starts.length && pr.starts[ptr + 1] <= mp) ptr++;
            sat.add(ptr < 0 ? [Q(bV[i])] : [Q(bV[i]), P(pr.pV[ptr])]);
          }
        }
        for (let i = 0; i < m; i++) {
          const s = starts[i], b = bV[i];
          if (s > 0) sat.add([Q(b), Q(cells[s - 1])]);
          if (s + len < L) sat.add([Q(b), Q(cells[s + len])]);
          for (let t = s; t < s + len; t++) { sat.add([Q(b), P(cells[t])]); cov[t].push(P(b)); }
        }
      }
      for (let t = 0; t < L; t++) {
        if (g[cells[t]] === E) continue;
        sat.add(cov[t].length ? [Q(cells[t]), ...cov[t]] : [Q(cells[t])]);
      }
    }

    if (totL) {
      for (let i = 0; i < N; i++) if (sat.val[i] === -1) {
        sat.ph[i] = totL[i] >= 0 ? 1 : 0;
        sat.act[i] = 0.05 + 0.02 * Math.abs(totL[i]);
      }
      sat.rebuild();
    }

    const res = sat.solve(budget);
    this.cdclUsed += sat.confl;
    if (res === true) {
      const sol = new Uint8Array(N);
      for (let i = 0; i < N; i++) sol[i] = sat.val[i] === 1 ? F : E;
      if (this.verifyGrid(sol)) return { sol, unsat: false };
    }
    return { sol: null, unsat: res === false };
  }

  countUnk(g) { let u = 0; for (let i = 0; i < this.N; i++) if (g[i] === U) u++; return u; }

  evalBP(g, lR, lC, totL, cand, fb) {
    for (let i = 0; i < this.N; i++) {
      totL[i] = lR[i] + lC[i];
      cand[i] = g[i] !== U ? g[i] : totL[i] >= 0 ? F : E;
    }
    const nb = this.countBad(cand);
    if (nb < fb.bad) { fb.bad = nb; fb.grid.set(cand); }
    return nb;
  }

  tryThreshold(g, totL, ths, allowCDCL) {
    const { W, H, N } = this, dr = new Uint8Array(H), dc = new Uint8Array(W);
    let prevFixed = -1, bestU2 = 361, bestTr = null;
    for (const T of ths) {
      const tr = g.slice();
      dr.fill(0); dc.fill(0);
      let fixed = 0, remU = 0;
      for (let i = 0; i < N; i++) if (tr[i] === U) {
        if (Math.abs(totL[i]) >= T) {
          tr[i] = totL[i] >= 0 ? F : E;
          dr[(i / W) | 0] = 1; dc[i % W] = 1; fixed++;
        } else remU++;
      }
      if (!fixed || fixed === prevFixed || remU > 800) continue;
      prevFixed = fixed;
      const r = this.propagate(tr, false, dr, dc, this.work + 15000);
      if (r.status === 1) return tr;
      if (r.status === 0) {
        const u2 = this.countUnk(tr);
        if (u2 <= 480) {
          const f = this.exactDFS(tr, totL, allowCDCL ? 3000 : 1500);
          if (f.sol) return f.sol;
          if (!f.unsat && allowCDCL && u2 < bestU2) { bestU2 = u2; bestTr = tr; }
        }
      }
    }
    if (bestTr) {
      const c = this.solveCDCL(bestTr, totL, 1200);
      if (c.sol) return c.sol;
    }
    return null;
  }

  tryEndgame(g, totL, unk) {
    if (unk <= 420) { const f = this.exactDFS(g, totL, 10000); if (f.sol || f.unsat) return f; }
    if (unk <= 650) { const c = this.solveCDCL(g, totL, 5000); if (c.sol || c.unsat) return c; }
    return { sol: null, unsat: false };
  }

  commitTopK(g, totL, idxs, startK, dr, dc) {
    const { W } = this;
    for (let K = startK; K >= 1; K >>= 1) {
      const tr = g.slice();
      dr.fill(0); dc.fill(0);
      for (let t = 0; t < K; t++) {
        const c = idxs[t];
        tr[c] = totL[c] >= 0 ? F : E;
        dr[(c / W) | 0] = 1; dc[c % W] = 1;
      }
      const r = this.propagate(tr, false, dr, dc, this.work + 20000);
      if (r.status >= 0) { g.set(tr); return r.status; }
    }
    return -1;
  }

  // Prove forced cells among top-K confident unknowns (opposite contradiction or
  // intersection), else commit the cell with maximum weighted propagation cascade.
  probeCascade(g, lR, lC, totL, maxP) {
    const { W, H, N } = this, dr = new Uint8Array(H), dc = new Uint8Array(W);
    const cands = [];
    for (let i = 0; i < N; i++) if (g[i] === U) {
      const lr = lR[i], lc = lC[i], m = lr * lc > 0 ? Math.min(Math.abs(lr), Math.abs(lc)) : 0;
      const y = (i / W) | 0, x = i % W;
      const adj = x === 0 || x === W - 1 || y === 0 || y === H - 1 ||
        (x > 0 && g[i - 1] !== U) || (x + 1 < W && g[i + 1] !== U) ||
        (y > 0 && g[i - W] !== U) || (y + 1 < H && g[i + W] !== U) ? 1 : 0;
      cands.push([m * 3 + Math.abs(totL[i]) + adj * 3, i]);
    }
    cands.sort((a, b) => b[0] - a[0] || a[1] - b[1]);

    let bestC = -1, bestS = -1, bestV = F, proved = false;
    for (let t = 0, topN = Math.min(maxP, cands.length); t < topN; t++) {
      const c = cands[t][1];
      if (g[c] !== U) continue;
      const fav = totL[c] >= 0 ? F : E, opp = fav === F ? E : F;

      const trO = g.slice(), rO = this.propCell(trO, c, opp, dr, dc, 1500);
      if (rO.status === 1) { g.set(trO); return 1; }
      if (rO.status === -1) {
        const rr = this.propCell(g, c, fav, dr, dc, 20000);
        if (rr.status !== 0) return rr.status;
        proved = true; continue;
      }

      const trF = g.slice(), rF = this.propCell(trF, c, fav, dr, dc, 1500);
      if (rF.status === 1) { g.set(trF); return 1; }
      if (rF.status === -1) {
        if (rO.status === 0) g.set(trO);
        else {
          const rr = this.propCell(g, c, opp, dr, dc, 20000);
          if (rr.status !== 0) return rr.status;
        }
        proved = true; continue;
      }

      let gotI = false, gainF = 0;
      dr.fill(0); dc.fill(0);
      for (let i = 0; i < N; i++) if (g[i] === U) {
        if (trF[i] !== U) gainF++;
        if (trF[i] !== U && trF[i] === trO[i]) {
          g[i] = trF[i]; dr[(i / W) | 0] = 1; dc[i % W] = 1; gotI = true;
        }
      }
      if (gotI) {
        const rr = this.propagate(g, false, dr, dc, this.work + 20000);
        if (rr.status !== 0) return rr.status;
        proved = true; continue;
      }
      const cf = Math.abs(totL[c]), sc = gainF * (1 + Math.min(12, cf) * 0.3) + cf * 0.5;
      if (sc > bestS) { bestS = sc; bestC = c; bestV = fav; }
    }
    if (proved) return 0;
    return bestC >= 0 ? this.propCell(g, bestC, bestV, dr, dc, 20000).status : 0;
  }

  // Stage 1 / Stage 2: Pure-BP decimation + Threshold Completion + Endgame
  stagePureBP(root, damp, initIt, stepIt, maxRds, cut, frac, chkEv, conv, fb) {
    const { W, H, N } = this, g = root.slice();
    const lR = new Float64Array(N), lC = new Float64Array(N), totL = new Float64Array(N);
    const cand = new Uint8Array(N), dr = new Uint8Array(H), dc = new Uint8Array(W);
    let lastEndUnk = 1e9, slow = 0;

    for (let rd = 1; rd <= maxRds; rd++) {
      if (this.bpUsed >= this.bpCap) return null;
      const unk = this.countUnk(g);
      if (unk === 0) return this.verifyGrid(g) ? g : null;
      if (unk <= 420 && rd > 1 && (unk <= lastEndUnk - 60 || unk <= 220)) {
        lastEndUnk = unk;
        for (let i = 0; i < N; i++) totL[i] = lR[i] + lC[i];
        const end = this.tryEndgame(g, totL, unk);
        if (end.sol) return end.sol;
        if (end.unsat) return null;
      }

      const maxIt = rd === 1 ? initIt : stepIt;
      for (let ran = 0; ran < maxIt; ) {
        if (this.bpUsed >= this.bpCap) return null;
        const ch = chkEv > 0 ? Math.min(chkEv, maxIt - ran) : maxIt - ran;
        const bp = this.runBP(g, lR, lC, ch, damp, 1);
        if (!bp.ok || bp.used === 0) return null;
        ran += bp.used;
        const nb = this.evalBP(g, lR, lC, totL, cand, fb);
        if (nb === 0) return cand.slice();
        if (conv || nb <= 30 || ran >= maxIt) {
          const tc = this.tryThreshold(g, totL, [2, 4, 6, 10], conv);
          if (tc) return tc;
        }
        if (bp.used < ch) break;
      }

      const list = [];
      for (let i = 0; i < N; i++) if (g[i] === U) {
        const lr = lR[i], lc = lC[i], m = lr * lc > 0 ? Math.min(Math.abs(lr), Math.abs(lc)) : 0;
        list.push([m * 3 + Math.abs(totL[i]), m, i]);
      }
      list.sort((a, b) => b[0] - a[0] || a[2] - b[2]);

      let sc = 0;
      while (sc < list.length && list[sc][1] >= cut) sc++;
      let K;
      if (sc > 0) K = Math.min(sc, Math.min(250, Math.max(1, Math.floor(unk * frac))));
      else if (conv) K = Math.min(list.length, Math.max(1, Math.min(15, Math.floor(unk * 0.01))));
      else { if (Math.abs(totL[list[0][2]]) < 10) return null; K = 1; }

      const st = this.commitTopK(g, totL, list.slice(0, K).map((e) => e[2]), K, dr, dc);
      if (st === 1) return g;
      if (st < 0) {
        const c = list[0][2], r = this.propCell(g, c, totL[c] >= 0 ? E : F, dr, dc, 20000);
        if (r.status === 1) return g;
        if (r.status < 0) return null;
      }
      if (!conv) {
        if (unk - this.countUnk(g) < 15) slow++; else slow = 0;
        if (slow >= 3) return null;
      }
    }
    return null;
  }

  // Stage 3: Zero-Guess Safe Attenuated Backbone -> PureBP/CDCL fast-path,
  // then Smooth Attenuated Cascade (0.84 -> 0.90 -> 1.00) + Probe-Cascade + CDCL.
  stageThreePhase(root, fb) {
    const { H, W, N } = this, g = root.slice();
    const lR = new Float64Array(N), lC = new Float64Array(N), totL = new Float64Array(N);
    const cand = new Uint8Array(N), dr = new Uint8Array(H), dc = new Uint8Array(W);

    const getUnan = (grid, r, c, cut) => {
      const u = [];
      for (let i = 0; i < N; i++) if (grid[i] === U) {
        const m = r[i] * c[i] > 0 ? Math.min(Math.abs(r[i]), Math.abs(c[i])) : 0;
        if (m >= cut) u.push([m * 3 + Math.abs(totL[i]), i]);
      }
      u.sort((a, b) => b[0] - a[0] || a[1] - b[1]);
      return u;
    };

    // Sub-phase A: Zero-guess safe backbone (eta 0.84 -> 0.90, unanimous cells only)
    let g84, r84, c84, subAOk = true;
    for (let pi = 0; pi < 2; pi++) {
      const [eta, damp, cut, iIt, sIt] = pi === 0 ? [0.84, 0.55, 6.8, 70, 18] : [0.9, 0.62, 8.2, 55, 18];
      for (let rd = 1; rd <= 10; rd++) {
        if (this.bpUsed >= this.bpCap) return null;
        const unk = this.countUnk(g);
        if (unk === 0) return this.verifyGrid(g) ? g : null;
        const bp = this.runBP(g, lR, lC, rd === 1 ? iIt : sIt, damp, eta);
        if (!bp.ok || bp.used === 0) {
          if (pi === 0) return null;
          subAOk = false; break;
        }
        if (this.evalBP(g, lR, lC, totL, cand, fb) === 0) return cand.slice();
        const unan = getUnan(g, lR, lC, cut);
        if (unan.length < 6) break;
        const K = Math.min(unan.length, Math.min(220, Math.max(6, Math.floor(unk * 0.18))));
        const st = this.commitTopK(g, totL, unan.slice(0, K).map((e) => e[1]), K, dr, dc);
        if (st === 1) return g;
        if (st < 0) break;
      }
      if (pi === 0) { g84 = g.slice(); r84 = lR.slice(); c84 = lC.slice(); }
    }

    // Quick zero-guess PureBP + Threshold + CDCL completion when safe backbone shrank board <= 1800
    if (subAOk && this.countUnk(g) <= 1800) {
      const gS = g.slice(), sR = new Float64Array(N), sC = new Float64Array(N);
      let lastEndS = 1e9;
      for (let rd = 1; rd <= 2; rd++) {
        if (this.bpUsed >= this.bpCap) return null;
        const unk = this.countUnk(gS);
        if (unk === 0) return this.verifyGrid(gS) ? gS : null;
        if (unk <= 650 && (unk <= lastEndS - 60 || unk <= 220)) {
          lastEndS = unk;
          if (rd > 1) for (let i = 0; i < N; i++) totL[i] = sR[i] + sC[i];
          const end = this.tryEndgame(gS, totL, unk);
          if (end.sol) return end.sol;
          if (end.unsat) break;
        }
        const bp = this.runBP(gS, sR, sC, rd === 1 ? 80 : 25, 0.68, 1);
        if (!bp.ok || bp.used === 0) break;
        if (this.evalBP(gS, sR, sC, totL, cand, fb) === 0) return cand.slice();
        const tc = this.tryThreshold(gS, totL, [1.5, 3, 5, 8, 12], true);
        if (tc) return tc;
        const unan = getUnan(gS, sR, sC, 10.5);
        if (unan.length < 4) break;
        const K = Math.min(unan.length, Math.min(220, Math.max(4, Math.floor(unk * 0.18))));
        const st = this.commitTopK(gS, totL, unan.slice(0, K).map((e) => e[1]), K, dr, dc);
        if (st === 1) return gS;
        if (st < 0) break;
      }
    }

    // Sub-phase B: Smooth Attenuated Cascade (0.84 -> 0.90 -> 1.00) + Probe-Cascade from g84
    if (g84) { g.set(g84); lR.set(r84); lC.set(c84); }
    const phases = [
      [0.84, 0.55, 6.8, 18, 18, 20, 1100],
      [0.90, 0.62, 8.2, 50, 20, 22, 700],
      [1.00, 0.68, 10.5, 90, 24, 16, 0],
    ];
    let lastEndB = 1e9;
    for (let pi = 0; pi < phases.length; pi++) {
      const [eta, damp, cut, iIt, sIt, maxR, tU] = phases[pi];
      if (pi === 2) { lR.fill(0); lC.fill(0); }
      let slow = 0;
      for (let rd = 1; rd <= maxR; rd++) {
        if (this.bpUsed >= this.bpCap) return null;
        const unk = this.countUnk(g);
        if (unk === 0) return this.verifyGrid(g) ? g : null;
        if (unk <= tU) break;
        if (unk <= 650 && rd > 1 && (unk <= lastEndB - 60 || unk <= 220)) {
          lastEndB = unk;
          for (let i = 0; i < N; i++) totL[i] = lR[i] + lC[i];
          const end = this.tryEndgame(g, totL, unk);
          if (end.sol) return end.sol;
          if (end.unsat) return null;
        }
        const bp = this.runBP(g, lR, lC, rd === 1 ? iIt : sIt, damp, eta);
        if (!bp.ok || bp.used === 0) return null;
        if (this.evalBP(g, lR, lC, totL, cand, fb) === 0) return cand.slice();
        if (pi >= 1 || unk <= 1200) {
          const tc = this.tryThreshold(g, totL, [1.5, 3, 5, 8, 12], true);
          if (tc) return tc;
        }
        const unan = getUnan(g, lR, lC, cut);
        let st = -1;
        if (unan.length >= 8) {
          const K = Math.min(unan.length, Math.min(220, Math.max(8, Math.floor(unk * 0.16))));
          st = this.commitTopK(g, totL, unan.slice(0, K).map((e) => e[1]), K, dr, dc);
          if (st === 1) return g;
        }
        if (st < 0) {
          const pc = this.probeCascade(g, lR, lC, totL, 42);
          if (pc === 1) return g;
          if (pc < 0) return null;
        }
        if (unk - this.countUnk(g) < 15) slow++; else slow = 0;
        if (pi < 2 && slow >= 5) break;
      }
    }
    return null;
  }

  solve() {
    const root = new Uint8Array(this.N);
    if (this.propagate(root, true, null, null, 100000).status === 1) return root;

    const unk0 = this.countUnk(root);
    if (unk0 <= 160) {
      const s = this.exactDFS(root, null, 30000); if (s.sol) return s.sol;
      const c = this.solveCDCL(root, null, 5000); if (c.sol) return c.sol;
    }

    const fb = { grid: root.slice(), bad: this.W + this.H + 1 };
    return (
      this.stagePureBP(root, 0.55, 30, 10, 14, 10.5, 0.18, 0, false, fb) ||
      this.stagePureBP(root, 0.68, 140, 35, 6, 10.5, 0.2, 35, true, fb) ||
      this.stageThreePhase(root, fb) ||
      (unk0 > 160 && unk0 <= 500 && this.solveCDCL(root, null, 4000).sol) ||
      fb.grid
    );
  }
}

const I = process.env.MAKEFUN_INPUT_DIR ?? '/input';
const O = process.env.MAKEFUN_OUTPUT_DIR ?? '/output';

for (const id of readdirSync(I).sort()) {
  const puzzle = readPuzzle(readFileSync(join(I, id, 'puzzle.txt'), 'utf8'));
  const grid = new NonogramSolver(puzzle).solve();
  mkdirSync(join(O, id), { recursive: true });
  writeFileSync(join(O, id, 'solution.txt'), formatGrid(puzzle, grid));
}
