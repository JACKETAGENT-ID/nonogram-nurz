// nurz nonogram solver for make.fun nonogram-solver-01-run-20261202.
//
// Design (original): exact line analysis by forward/backward dynamic
// programming over each row and column. For a line the DP counts how many
// placements of its blocks fit the cells already known, and from the two
// passes it learns, for every cell, whether it can be filled and whether it
// can be empty in some placement; a cell that can only be one way is forced.
// Lines are re-solved to a fixed point through a work queue. When
// propagation stalls, the search branches on the first unknown cell of the
// most-constrained unsolved line (fewest placements, ties broken by line
// order), trying filled first, then empty, propagating after each guess and
// backtracking on contradiction. Everything is deterministic: fixed
// iteration orders, no clock, no randomness, no environment reads beyond
// the input/output directories. Each puzzle gets a node budget scaled by
// its area only, never by elapsed time, so two runs write identical bytes.
//
// Local run on the practice set:
//   mkdir -p out && MAKEFUN_INPUT_DIR=practice/input MAKEFUN_OUTPUT_DIR=out node main.ts
import { mkdirSync, readdirSync, readFileSync, writeFileSync } from 'node:fs';
import { join } from 'node:path';

const INPUT_DIR = process.env.MAKEFUN_INPUT_DIR ?? '/input';
const OUTPUT_DIR = process.env.MAKEFUN_OUTPUT_DIR ?? '/output';

const UNKNOWN = 0;
const FILLED = 1;
const EMPTY = 2;
/** Placement counts above this are all treated as "many". */
const COUNT_CAP = 1000000000;

function parsePuzzle(text: string) {
  const lines = text.split('\n');
  const [w, h] = lines[0]!.trim().split(/\s+/).map(Number);
  const clue = (l: string): number[] => {
    const t = l.trim();
    if (t === '' || t === '0') return [];
    return t.split(/\s+/).map(Number);
  };
  const rows: number[][] = [];
  for (let y = 0; y < h; y++) rows.push(clue(lines[1 + y] ?? '0'));
  const cols: number[][] = [];
  for (let x = 0; x < w; x++) cols.push(clue(lines[1 + h + x] ?? '0'));
  return { w, h, rows, cols };
}

/**
 * Exact line analysis. `known` holds UNKNOWN/FILLED/EMPTY per cell.
 * Writes the forced state of every cell into `forced` (0 = still unknown)
 * and returns the number of placements consistent with `known` (capped),
 * or -1 when no placement fits (contradiction).
 */
class LineTool {
  private pref: Uint8Array;
  private suff: Uint8Array;
  private cnt: Float64Array;
  private bcnt: Float64Array;
  private canFill: Uint8Array;
  private canEmpty: Uint8Array;
  private emptyPref: Int16Array;
  private filledPref: Int16Array;
  private stride: number;

  constructor(maxLen: number, maxBlocks: number) {
    this.stride = maxBlocks + 1;
    const size = (maxLen + 1) * this.stride;
    this.pref = new Uint8Array(size);
    this.suff = new Uint8Array(size);
    this.cnt = new Float64Array(size);
    this.bcnt = new Float64Array(size);
    this.canFill = new Uint8Array(maxLen);
    this.canEmpty = new Uint8Array(maxLen);
    this.emptyPref = new Int16Array(maxLen + 1);
    this.filledPref = new Int16Array(maxLen + 1);
  }

  analyze(clue: number[], known: Int8Array, n: number, forced: Int8Array): number {
    const k = clue.length;
    const S = this.stride;
    const pref = this.pref;
    const suff = this.suff;
    const cnt = this.cnt;
    pref.fill(0);
    suff.fill(0);
    cnt.fill(0);
    this.canFill.fill(0);
    this.canEmpty.fill(0);
    // Prefix counts of known cells, so "does this span hold an EMPTY (or
    // FILLED) cell" is one subtraction instead of a scan.
    for (let i = 0; i < n; i++) {
      this.emptyPref[i + 1] = this.emptyPref[i]! + (known[i] === EMPTY ? 1 : 0);
      this.filledPref[i + 1] = this.filledPref[i]! + (known[i] === FILLED ? 1 : 0);
    }
    const noEmpty = (a: number, b: number): boolean => this.emptyPref[b]! - this.emptyPref[a]! === 0;
    const noFilled = (a: number, b: number): boolean => this.filledPref[b]! - this.filledPref[a]! === 0;

    // pref[p][j]: the first j blocks fit inside the first p cells.
    pref[0] = 1;
    for (let p = 1; p <= n; p++) {
      pref[p * S] = pref[(p - 1) * S] && known[p - 1] !== FILLED ? 1 : 0;
    }
    for (let p = 1; p <= n; p++) {
      for (let j = 1; j <= k; j++) {
        let v = 0;
        if (pref[(p - 1) * S + j] && known[p - 1] !== FILLED) {
          v = 1;
        } else {
          const len = clue[j - 1]!;
          if (p >= len) {
            const start = p - len;
            const sepOk = start === 0 || known[start - 1] !== FILLED;
            const baseOk = start === 0 ? j === 1 : !!pref[(start - 1) * S + j - 1];
            if (sepOk && baseOk && noEmpty(start, p)) v = 1;
          }
        }
        pref[p * S + j] = v;
      }
    }
    if (!pref[n * S + k]) return -1;

    // suff[p][j]: blocks j..k-1 fit inside cells [p, n).
    suff[n * S + k] = 1;
    for (let p = n - 1; p >= 0; p--) {
      suff[p * S + k] = suff[(p + 1) * S + k] && known[p] !== FILLED ? 1 : 0;
    }
    for (let p = n - 1; p >= 0; p--) {
      for (let j = k - 1; j >= 0; j--) {
        let v = 0;
        if (suff[(p + 1) * S + j] && known[p] !== FILLED) {
          v = 1;
        } else {
          const len = clue[j]!;
          const end = p + len;
          if (end <= n) {
            const sufOk = end === n ? j + 1 === k : !!(suff[(end + 1) * S + j + 1] && known[end] !== FILLED);
            if (sufOk && noEmpty(p, end)) v = 1;
          }
        }
        suff[p * S + j] = v;
      }
    }

    // Placement count, capped (same transitions as pref, summed).
    cnt[0] = 1;
    for (let p = 1; p <= n; p++) {
      cnt[p * S] = pref[(p - 1) * S] && known[p - 1] !== FILLED ? cnt[(p - 1) * S] : 0;
    }
    for (let p = 1; p <= n; p++) {
      for (let j = 1; j <= k; j++) {
        let v = 0;
        if (pref[(p - 1) * S + j] && known[p - 1] !== FILLED) v += cnt[(p - 1) * S + j];
        const len = clue[j - 1]!;
        if (p >= len) {
          const start = p - len;
          const sepOk = start === 0 || known[start - 1] !== FILLED;
          if (sepOk && noEmpty(start, p)) {
            v += start === 0 ? (j === 1 ? 1 : 0) : cnt[(start - 1) * S + j - 1];
          }
        }
        cnt[p * S + j] = v > COUNT_CAP ? COUNT_CAP : v;
      }
    }

    // Which cells can be empty: some split of the blocks around the cell.
    for (let i = 0; i < n; i++) {
      if (known[i] === FILLED) continue;
      for (let j = 0; j <= k; j++) {
        if (pref[i * S + j] && suff[(i + 1) * S + j]) { this.canEmpty[i] = 1; break; }
      }
    }
    // Which cells can be filled: some block covering the cell, with a
    // fitting prefix before it and suffix after it.
    for (let j = 0; j < k; j++) {
      const len = clue[j]!;
      for (let s = 0; s + len <= n; s++) {
        const preOk = s === 0 ? j === 0 : !!(pref[(s - 1) * S + j] && known[s - 1] !== FILLED);
        if (!preOk) continue;
        const end = s + len;
        const sufOk = end === n ? j + 1 === k : !!(suff[(end + 1) * S + j + 1] && known[end] !== FILLED);
        if (!sufOk) continue;
        if (!noEmpty(s, end)) continue;
        for (let t = s; t < end; t++) this.canFill[t] = 1;
      }
    }

    for (let i = 0; i < n; i++) {
      const f = this.canFill[i];
      const e = this.canEmpty[i];
      if (!f && !e) return -1;
      forced[i] = f && !e ? FILLED : e && !f ? EMPTY : UNKNOWN;
    }
    return cnt[n * S + k];
  }

  /**
   * Enumerate every placement of the clue that fits `known`, as a BigInt
   * mask with one bit per filled cell (bit i = cell i). Placements come
   * out in increasing start order, which is deterministic. Returns null
   * when the count would exceed `cap`, so the caller can fall back to
   * branching on a single cell instead of enumerating a huge set.
   */
  enumerate(clue: number[], known: Int8Array, n: number, cap: number): bigint[] | null {
    const k = clue.length;
    const out: bigint[] = [];
    // Minimum cells the blocks from j on still need, separators included.
    const need = new Int16Array(k + 1);
    for (let j = k - 1; j >= 0; j--) need[j] = need[j + 1]! + clue[j]! + (j + 1 < k ? 1 : 0);
    const rec = (j: number, pos: number, mask: bigint): boolean => {
      if (out.length > cap) return false;
      if (j === k) {
        for (let t = pos; t < n; t++) if (known[t] === FILLED) return true;
        out.push(mask);
        return true;
      }
      const len = clue[j]!;
      // Last start that still leaves room for the blocks after this one.
      const last = n - need[j]!;
      for (let s = pos; s <= last; s++) {
        let ok = true;
        for (let t = pos; t < s; t++) if (known[t] === FILLED) { ok = false; break; }
        if (!ok) break; // a filled cell before s blocks every later start too
        for (let t = s; t < s + len; t++) if (known[t] === EMPTY) { ok = false; break; }
        if (!ok) continue;
        const after = s + len;
        if (j + 1 < k && after < n && known[after] === FILLED) continue;
        let m = mask;
        for (let t = s; t < s + len; t++) m |= 1n << BigInt(t);
        if (!rec(j + 1, after + 1, m)) return false;
      }
      return true;
    };
    if (!rec(0, 0, 0n)) return null;
    return out;
  }

  /**
   * Best single cell to branch on in this line: the unknown cell whose
   * filled/empty split of the line's placements is closest to even, so
   * either guess prunes about half the placements. Returns the cell index
   * and whether the filled guess should be tried first (the more likely
   * value, by placement count, goes first). Backward placement counts
   * (bcnt[p][j]: blocks j..k-1 fit in [p, n)) are computed here, only
   * when a branch cell is needed, so propagation stays cheap.
   */
  split(clue: number[], known: Int8Array, n: number, forced: Int8Array): { cell: number; filledFirst: boolean } {
    const total = this.analyze(clue, known, n, forced);
    const k = clue.length;
    const S = this.stride;
    const bcnt = this.bcnt;
    const cnt = this.cnt;
    bcnt.fill(0);
    bcnt[n * S + k] = 1;
    for (let p = n - 1; p >= 0; p--) {
      bcnt[p * S + k] = known[p] !== FILLED ? bcnt[(p + 1) * S + k] : 0;
    }
    for (let p = n - 1; p >= 0; p--) {
      for (let j = k - 1; j >= 0; j--) {
        let v = 0;
        if (known[p] !== FILLED) v += bcnt[(p + 1) * S + j];
        const len = clue[j]!;
        const end = p + len;
        if (end <= n) {
          const sufOk = end === n ? j + 1 === k : known[end] !== FILLED;
          if (sufOk && this.emptyPref[end]! - this.emptyPref[p]! === 0) {
            v += end === n ? (j + 1 === k ? 1 : 0) : bcnt[(end + 1) * S + j + 1];
          }
        }
        bcnt[p * S + j] = v > COUNT_CAP ? COUNT_CAP : v;
      }
    }
    let bestCell = -1;
    let bestGap = Infinity;
    let bestFilled = 0;
    for (let i = 0; i < n; i++) {
      if (known[i] !== UNKNOWN) continue;
      let filled = 0;
      for (let j = 0; j < k; j++) {
        const len = clue[j]!;
        for (let s = i - len + 1; s <= i; s++) {
          if (s < 0 || s + len > n) continue;
          const pre = s === 0 ? (j === 0 ? 1 : 0) : known[s - 1] !== FILLED ? cnt[(s - 1) * S + j] : 0;
          if (!pre) continue;
          const end = s + len;
          const suf = end === n ? (j + 1 === k ? 1 : 0) : known[end] !== FILLED ? bcnt[(end + 1) * S + j + 1] : 0;
          if (!suf) continue;
          if (this.emptyPref[end]! - this.emptyPref[s]! !== 0) continue;
          filled += pre * suf;
          if (filled > COUNT_CAP) filled = COUNT_CAP;
        }
      }
      const gap = Math.abs(filled * 2 - total);
      if (gap < bestGap) { bestGap = gap; bestCell = i; bestFilled = filled; }
    }
    if (bestCell < 0) return { cell: -1, filledFirst: true };
    return { cell: bestCell, filledFirst: bestFilled * 2 >= total };
  }
}

class Puzzle {
  w: number;
  h: number;
  rows: number[][];
  cols: number[][];
  tool: LineTool;
  forced: Int8Array;
  colKnown: Int8Array;
  rowCnt: Float64Array;
  colCnt: Float64Array;
  nodes: number;
  nodeBudget: number;
  probeTrials: number;
  probeBudget: number;

  constructor(p: ReturnType<typeof parsePuzzle>) {
    this.w = p.w;
    this.h = p.h;
    this.rows = p.rows;
    this.cols = p.cols;
    let maxBlocks = 0;
    for (const c of [...p.rows, ...p.cols]) if (c.length > maxBlocks) maxBlocks = c.length;
    this.tool = new LineTool(Math.max(p.w, p.h), maxBlocks);
    this.forced = new Int8Array(Math.max(p.w, p.h));
    this.colKnown = new Int8Array(p.h);
    this.rowCnt = new Float64Array(p.h);
    this.colCnt = new Float64Array(p.w);
    this.nodes = 0;
    // Deterministic work budgets: scaled by area only, never by the clock.
    // After probing, a solvable puzzle needs only a handful of search
    // nodes, while a resistant one would burn any budget without solving,
    // so the node budget is sized to bound the wasted work per puzzle
    // (about the same work for every size: fewer nodes on bigger grids,
    // where each node costs more), never below 300 nodes.
    this.nodeBudget = Math.max(300, Math.floor(1500000 / (p.w * p.h)));
    // Probing snowballs: early passes fix few cells, later passes many, so
    // the trial budget has to cover several full passes over the grid.
    this.probeTrials = 0;
    this.probeBudget = 12 * p.w * p.h;
  }

  private applyLine(grid: Int8Array, isRow: boolean, idx: number, counts: Float64Array): boolean {
    const n = isRow ? this.w : this.h;
    const clue = isRow ? this.rows[idx]! : this.cols[idx]!;
    let known: Int8Array;
    if (isRow) {
      known = grid.subarray(idx * this.w, (idx + 1) * this.w);
    } else {
      for (let y = 0; y < this.h; y++) this.colKnown[y] = grid[y * this.w + idx]!;
      known = this.colKnown;
    }
    const placements = this.tool.analyze(clue, known, n, this.forced);
    if (placements < 0) return false;
    counts[idx] = placements;
    for (let i = 0; i < n; i++) {
      const f = this.forced[i]!;
      if (f === UNKNOWN) continue;
      const pos = isRow ? idx * this.w + i : i * this.w + idx;
      const cur = grid[pos]!;
      if (cur === UNKNOWN) {
        grid[pos] = f;
        (this as unknown as { _changed: number[] })._changed.push(pos);
      } else if (cur !== f) {
        return false;
      }
    }
    return true;
  }

  /**
   * Propagate to a fixed point, in rounds: each round solves every dirty
   * line at most once, and rounds repeat while any round changed a cell.
   * Batching the re-solves this way (instead of re-solving a line every
   * time one of its cells moves) keeps a cascade cheap: a line whose
   * cells trickle in one by one is solved once a round, not once a cell.
   */
  propagate(grid: Int8Array, rowCnt: Float64Array, colCnt: Float64Array, seedRows: number[], seedCols: number[]): boolean {
    const rowDirty = new Uint8Array(this.h);
    const colDirty = new Uint8Array(this.w);
    for (const y of seedRows) rowDirty[y] = 1;
    for (const x of seedCols) colDirty[x] = 1;
    const changed: number[] = [];
    (this as unknown as { _changed: number[] })._changed = changed;
    for (;;) {
      let moved = false;
      for (let y = 0; y < this.h; y++) {
        if (!rowDirty[y]) continue;
        rowDirty[y] = 0;
        changed.length = 0;
        if (!this.applyLine(grid, true, y, rowCnt)) return false;
        if (changed.length > 0) {
          moved = true;
          for (const pos of changed) colDirty[pos % this.w] = 1;
        }
      }
      for (let x = 0; x < this.w; x++) {
        if (!colDirty[x]) continue;
        colDirty[x] = 0;
        changed.length = 0;
        if (!this.applyLine(grid, false, x, colCnt)) return false;
        if (changed.length > 0) {
          moved = true;
          for (const pos of changed) rowDirty[Math.floor(pos / this.w)] = 1;
        }
      }
      if (!moved) return true;
    }
  }

  private solved(grid: Int8Array): boolean {
    for (let i = 0; i < grid.length; i++) if (grid[i] === UNKNOWN) return false;
    return true;
  }

  /**
   * Most-constrained unsolved line: the one with the fewest unknown cells
   * (closest to determined), ties broken by the fewest placements. A line
   * with few unknowns is where a guess pays off fastest.
   */
  private pickLine(grid: Int8Array, rowCnt: Float64Array, colCnt: Float64Array): number {
    let best = -1;
    let bestUnknown = Infinity;
    let bestCount = Infinity;
    for (let y = 0; y < this.h; y++) {
      let n = 0;
      for (let x = 0; x < this.w; x++) if (grid[y * this.w + x] === UNKNOWN) n++;
      if (n > 0 && (n < bestUnknown || (n === bestUnknown && rowCnt[y]! < bestCount))) {
        bestUnknown = n; bestCount = rowCnt[y]!; best = y;
      }
    }
    for (let x = 0; x < this.w; x++) {
      let n = 0;
      for (let y = 0; y < this.h; y++) if (grid[y * this.w + x] === UNKNOWN) n++;
      if (n > 0 && (n < bestUnknown || (n === bestUnknown && colCnt[x]! < bestCount))) {
        bestUnknown = n; bestCount = colCnt[x]!; best = this.h + x;
      }
    }
    return best;
  }

  private dfs(grid: Int8Array, rowCnt: Float64Array, colCnt: Float64Array): Int8Array | null {
    if (this.solved(grid)) return grid;
    if (this.nodes >= this.nodeBudget) return null;
    this.nodes++;
    const line = this.pickLine(grid, rowCnt, colCnt);
    if (line < 0) {
      // No line reports more than one placement: fall back to the first
      // unknown cell in row order (deterministic).
      for (let i = 0; i < grid.length; i++) {
        if (grid[i] === UNKNOWN) {
          const y = Math.floor(i / this.w);
          const x = i % this.w;
          for (const value of [FILLED, EMPTY]) {
            const g2 = grid.slice();
            const r2 = rowCnt.slice();
            const c2 = colCnt.slice();
            g2[i] = value;
            if (!this.propagate(g2, r2, c2, [y], [x])) continue;
            const found = this.dfs(g2, r2, c2);
            if (found) return found;
            if (this.nodes >= this.nodeBudget) return null;
          }
          return null;
        }
      }
      return null;
    }
    const isRow = line < this.h;
    const idx = isRow ? line : line - this.h;
    const n = isRow ? this.w : this.h;
    const clue = isRow ? this.rows[idx]! : this.cols[idx]!;
    const known = new Int8Array(n);
    for (let i = 0; i < n; i++) known[i] = isRow ? grid[idx * this.w + i]! : grid[i * this.w + idx]!;
    // Branch on whole placements of the most-constrained line, but only
    // when it has few of them: one guess then fixes the entire line, so
    // the search stays shallow. With many placements the fan-out would
    // explode, so those lines fall back to single-cell branching below.
    const placements = this.tool.enumerate(clue, known, n, 24);
    if (placements !== null) {
      placements.sort((a, b) => (a < b ? -1 : a > b ? 1 : 0));
      for (const mask of placements) {
        const g2 = grid.slice();
        const r2 = rowCnt.slice();
        const c2 = colCnt.slice();
        for (let i = 0; i < n; i++) {
          g2[isRow ? idx * this.w + i : i * this.w + idx] = (mask >> BigInt(i)) & 1n ? FILLED : EMPTY;
        }
        const seedsR = isRow ? [idx] : Array.from({ length: this.h }, (_, y) => y);
        const seedsC = isRow ? Array.from({ length: this.w }, (_, x) => x) : [idx];
        if (!this.propagate(g2, r2, c2, seedsR, seedsC)) continue;
        const found = this.dfs(g2, r2, c2);
        if (found) return found;
        if (this.nodes >= this.nodeBudget) return null;
      }
      return null;
    }
    // Too many placements to enumerate: branch on the line's most
    // balanced unknown cell, the value with more placements first.
    const { cell, filledFirst } = this.tool.split(clue, known, n, this.forced);
    if (cell < 0) return null;
    const pos = isRow ? idx * this.w + cell : cell * this.w + idx;
    const y = Math.floor(pos / this.w);
    const x = pos % this.w;
    for (const value of filledFirst ? [FILLED, EMPTY] : [EMPTY, FILLED]) {
      const g2 = grid.slice();
      const r2 = rowCnt.slice();
      const c2 = colCnt.slice();
      g2[pos] = value;
      if (!this.propagate(g2, r2, c2, [y], [x])) continue;
      const found = this.dfs(g2, r2, c2);
      if (found) return found;
      if (this.nodes >= this.nodeBudget) return null;
    }
    return null;
  }

  /**
   * Probing: for each unknown cell, try it filled and empty with a full
   * propagation after each guess. A guess that contradicts rules out that
   * value (the other value is forced, and the whole surviving trial grid
   * is adopted, since propagation already settled its consequences). When
   * both guesses survive, any cell both trials agree on is forced. Passes
   * repeat until a full pass moves nothing. Returns 'solved', 'stuck' or
   * 'contradiction'; the trial budget caps the work deterministically.
   */
  probe(grid: Int8Array, rowCnt: Float64Array, colCnt: Float64Array): string {
    const countUnknown = (): number => {
      let u = 0;
      for (let i = 0; i < grid.length; i++) if (grid[i] === UNKNOWN) u++;
      return u;
    };
    for (;;) {
      const unkStart = countUnknown();
      let moved = false;
      for (let cell = 0; cell < grid.length; cell++) {
        if (grid[cell] !== UNKNOWN) continue;
        if (this.probeTrials >= this.probeBudget) return 'stuck';
        const y = Math.floor(cell / this.w);
        const x = cell % this.w;
        // Guess filled.
        const gF = grid.slice();
        const rF = rowCnt.slice();
        const cF = colCnt.slice();
        gF[cell] = FILLED;
        this.probeTrials++;
        const okF = this.propagate(gF, rF, cF, [y], [x]);
        if (okF && this.solved(gF)) {
          grid.set(gF); rowCnt.set(rF); colCnt.set(cF);
          return 'solved';
        }
        // Guess empty.
        const gE = grid.slice();
        const rE = rowCnt.slice();
        const cE = colCnt.slice();
        gE[cell] = EMPTY;
        this.probeTrials++;
        const okE = this.propagate(gE, rE, cE, [y], [x]);
        if (okE && this.solved(gE)) {
          grid.set(gE); rowCnt.set(rE); colCnt.set(cE);
          return 'solved';
        }
        if (!okF && !okE) return 'contradiction';
        if (!okF) {
          grid.set(gE); rowCnt.set(rE); colCnt.set(cE);
          moved = true;
          continue;
        }
        if (!okE) {
          grid.set(gF); rowCnt.set(rF); colCnt.set(cF);
          moved = true;
          continue;
        }
        // Both guesses survive: keep what they agree on.
        const seedsR: number[] = [];
        const seedsC: number[] = [];
        const seenR = new Uint8Array(this.h);
        const seenC = new Uint8Array(this.w);
        for (let i = 0; i < grid.length; i++) {
          if (grid[i] === UNKNOWN && gF[i] !== UNKNOWN && gF[i] === gE[i]) {
            grid[i] = gF[i];
            const yy = Math.floor(i / this.w);
            const xx = i % this.w;
            if (!seenR[yy]) { seenR[yy] = 1; seedsR.push(yy); }
            if (!seenC[xx]) { seenC[xx] = 1; seedsC.push(xx); }
          }
        }
        if (seedsR.length > 0) {
          if (!this.propagate(grid, rowCnt, colCnt, seedsR, seedsC)) return 'contradiction';
          if (this.solved(grid)) return 'solved';
          moved = true;
        }
      }
      if (!moved) return 'stuck';
      // Probing snowballs or fizzles: when a whole pass settles under 1%
      // of the unknown cells, later passes will not catch fire either, so
      // stop spending trials here and let the search take over.
      const fixed = unkStart - countUnknown();
      if (fixed < Math.max(8, Math.floor(unkStart / 100))) return 'stuck';
    }
  }

  solve(): Int8Array {
    const grid = new Int8Array(this.w * this.h);
    const allRows = Array.from({ length: this.h }, (_, i) => i);
    const allCols = Array.from({ length: this.w }, (_, i) => i);
    if (this.propagate(grid, this.rowCnt, this.colCnt, allRows, allCols)) {
      if (this.solved(grid)) return grid;
      const probed = this.probe(grid, this.rowCnt, this.colCnt);
      if (probed === 'solved') return grid;
      if (probed === 'stuck') {
        const found = this.dfs(grid, this.rowCnt, this.colCnt);
        if (found) return found;
      }
    }
    // Budget exhausted or contradiction (cannot happen for a drawn puzzle):
    // answer the propagated partial grid, unknowns left empty, so the
    // answer stays in the stated format.
    return grid;
  }
}

function gridText(p: { w: number; h: number }, grid: Int8Array): string {
  const lines: string[] = [];
  for (let y = 0; y < p.h; y++) {
    let row = '';
    for (let x = 0; x < p.w; x++) row += grid[y * p.w + x] === FILLED ? '#' : '.';
    lines.push(row);
  }
  return lines.join('\n') + '\n';
}

const ids = readdirSync(INPUT_DIR).sort();
// Largest puzzles first, so the work budget is spent where it matters most.
const jobs = ids
  .map((id) => {
    const p = parsePuzzle(readFileSync(join(INPUT_DIR, id, 'puzzle.txt'), 'utf8'));
    return { id, p };
  })
  .sort((a, b) => b.p.w * b.p.h - a.p.w * a.p.h || (a.id < b.id ? -1 : 1));

for (const { id, p } of jobs) {
  const solver = new Puzzle(p);
  const grid = solver.solve();
  if (process.env.NURZ_DEBUG) {
    console.error(`${id} ${p.w}x${p.h} nodes=${solver.nodes} budget=${solver.nodeBudget} probeTrials=${solver.probeTrials} probeBudget=${solver.probeBudget}`);
  }
  mkdirSync(join(OUTPUT_DIR, id), { recursive: true });
  writeFileSync(join(OUTPUT_DIR, id, 'solution.txt'), gridText(p, grid));
}
