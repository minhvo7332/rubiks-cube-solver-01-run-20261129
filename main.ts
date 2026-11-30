// Two-Phase + Pattern-DB Cube Solver v1
// Written in-session for make.fun's rubiks-cube-solver-01-run-20261129.
// Method: Herbert Kociemba's two-phase algorithm, implemented from scratch here
// (own cubie model, own coordinate tables, own pruning-table BFS, own branch
// and bound search). Phase 1 drives the cube into the subgroup G1 (all edges
// and corners oriented, middle-slice edges in the middle slice) using the
// twist / flip / slice coordinates with combined slice-twist and slice-flip
// pruning tables; phase 2 finishes inside G1 using corner-permutation,
// UD-edge-permutation and middle-edge-permutation coordinates with a combined
// corner x middle-edge pruning table. The search first finds any solution
// at total length 22, then improves it one length at a time: each round
// searches for a solution of length bestLen - 1 with a capped node budget,
// stopping at the first round that finds none. It spends a fixed node
// budget per cube (node counts, never the wall clock, so two runs write
// the same bytes). Pruning tables are built at start-up by BFS from the
// solved state, so the repository ships no tables and stays small.
//
// Input:  /input/iNNN/cube.txt (54-letter Kociemba facelet string, U R F D L B)
// Output: /output/iNNN/solution.txt (space-separated moves, half-turn metric)
// Budget: one 60 s wall for the whole set of 10; this program budgets by
// nodes, calibrated so the whole run stays well inside it.
import { mkdirSync, readdirSync, readFileSync, writeFileSync } from 'node:fs';
import { join } from 'node:path';

// ---------------------------------------------------------------------------
// Cube model: corners URF UFL ULB UBR DFR DLF DBL DRB (0..7),
// edges UR UF UL UB DR DF DL DB FR FL BL BR (0..11).
// A move is face*3+power, faces U R F D L B (0..5), power 0 quarter,
// 1 half, 2 counter-quarter; each counts one move (half-turn metric).
// ---------------------------------------------------------------------------
const FACES = 'URFDLB';
const MOVE_NAMES = ['U', 'U2', "U'", 'R', 'R2', "R'", 'F', 'F2', "F'", 'D', 'D2', "D'", 'L', 'L2', "L'", 'B', 'B2', "B'"];
// Opposite face of each face: U<->D, R<->L, F<->B.
const OPP = [3, 4, 5, 0, 1, 2];
// The six face turns as cubie permutations / orientation deltas. This is the
// puzzle's own definition (the generator's subject file states the same six
// turns): newCp[to] = cp[m.cp[to]], newCo[to] = (co[m.cp[to]] + m.co[to]) % 3,
// and the same for edges mod 2.
const BASIC_CP = [
  [3, 0, 1, 2, 4, 5, 6, 7], // U
  [4, 1, 2, 0, 7, 5, 6, 3], // R
  [1, 5, 2, 3, 0, 4, 6, 7], // F
  [0, 1, 2, 3, 5, 6, 7, 4], // D
  [0, 2, 6, 3, 4, 1, 5, 7], // L
  [0, 1, 3, 7, 4, 5, 2, 6], // B
];
const BASIC_CO = [
  [0, 0, 0, 0, 0, 0, 0, 0],
  [2, 0, 0, 1, 1, 0, 0, 2],
  [1, 2, 0, 0, 2, 1, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0],
  [0, 1, 2, 0, 0, 2, 1, 0],
  [0, 0, 1, 2, 0, 0, 2, 1],
];
const BASIC_EP = [
  [3, 0, 1, 2, 4, 5, 6, 7, 8, 9, 10, 11], // U
  [8, 1, 2, 3, 11, 5, 6, 7, 4, 9, 10, 0], // R
  [0, 9, 2, 3, 4, 8, 6, 7, 1, 5, 10, 11], // F
  [0, 1, 2, 3, 5, 6, 7, 4, 8, 9, 10, 11], // D
  [0, 1, 10, 3, 4, 5, 9, 7, 8, 2, 6, 11], // L
  [0, 1, 2, 11, 4, 5, 6, 10, 8, 9, 3, 7], // B
];
const BASIC_EO = [
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 1, 0, 0, 0, 1, 0, 0, 1, 1, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 1, 1],
];
// Facelet layout (Kociemba order, faces U R F D L B, nine facelets each).
// CORNER_FACELET[i] lists the three facelets of corner position i, the U/D
// one first; EDGE_FACELET[i] the two of edge position i, the U/D (or F/B for
// middle edges) one first. CORNER_COLOR / EDGE_COLOR name the pieces.
const fl = (face: string, n: number): number => 9 * FACES.indexOf(face) + n - 1;
const CORNER_FACELET = [
  [fl('U', 9), fl('R', 1), fl('F', 3)], [fl('U', 7), fl('F', 1), fl('L', 3)],
  [fl('U', 1), fl('L', 1), fl('B', 3)], [fl('U', 3), fl('B', 1), fl('R', 3)],
  [fl('D', 3), fl('F', 9), fl('R', 7)], [fl('D', 1), fl('L', 9), fl('F', 7)],
  [fl('D', 7), fl('B', 9), fl('L', 7)], [fl('D', 9), fl('R', 9), fl('B', 7)],
];
const EDGE_FACELET = [
  [fl('U', 6), fl('R', 2)], [fl('U', 8), fl('F', 2)], [fl('U', 4), fl('L', 2)], [fl('U', 2), fl('B', 2)],
  [fl('D', 6), fl('R', 8)], [fl('D', 2), fl('F', 8)], [fl('D', 4), fl('L', 8)], [fl('D', 8), fl('B', 8)],
  [fl('F', 6), fl('R', 4)], [fl('F', 4), fl('L', 6)], [fl('B', 6), fl('L', 4)], [fl('B', 4), fl('R', 6)],
];
const CORNER_COLOR = ['URF', 'UFL', 'ULB', 'UBR', 'DFR', 'DLF', 'DBL', 'DRB'];
const EDGE_COLOR = ['UR', 'UF', 'UL', 'UB', 'DR', 'DF', 'DL', 'DB', 'FR', 'FL', 'BL', 'BR'];
// Piece index by its colour set (sorted letters), for facelet parsing.
const cornerByColors = new Map<string, number>();
for (let i = 0; i < 8; i++) cornerByColors.set([...CORNER_COLOR[i]].sort().join(''), i);
const edgeByColors = new Map<string, number>();
for (let i = 0; i < 12; i++) edgeByColors.set([...EDGE_COLOR[i]].sort().join(''), i);

// Factorials and binomials for Lehmer codes and combination ranks.
const FACT = [1, 1, 2, 6, 24, 120, 720, 5040, 40320];
const Cnk: number[][] = [];
for (let n = 0; n <= 12; n++) {
  Cnk[n] = [];
  for (let k = 0; k <= 4; k++) {
    if (k === 0) Cnk[n][k] = 1;
    else if (k > n) Cnk[n][k] = 0;
    else Cnk[n][k] = Cnk[n - 1][k - 1] + Cnk[n - 1][k];
  }
}

// ---------------------------------------------------------------------------
// Cubie state helpers (plain arrays; the hot search keeps its own buffers).
// ---------------------------------------------------------------------------
function applyFace(cp: number[], co: number[], ep: number[], eo: number[], face: number, times: number): void {
  const mcp = BASIC_CP[face], mco = BASIC_CO[face], mep = BASIC_EP[face], meo = BASIC_EO[face];
  for (let k = 0; k < times; k++) {
    for (let i = 0; i < 8; i++) { TMP8[i] = cp[i]; TMP8C[i] = co[i]; }
    for (let i = 0; i < 12; i++) { TMP12[i] = ep[i]; TMP12C[i] = eo[i]; }
    for (let to = 0; to < 8; to++) { cp[to] = TMP8[mcp[to]]; co[to] = (TMP8C[mcp[to]] + mco[to]) % 3; }
    for (let to = 0; to < 12; to++) { ep[to] = TMP12[mep[to]]; eo[to] = (TMP12C[mep[to]] + meo[to]) % 2; }
  }
}

// Scratch buffers for the allocation-free face turns above/below (the search
// calls these millions of times; array slices there were the hot cost).
const TMP8 = new Array<number>(8).fill(0);
const TMP8C = new Array<number>(8).fill(0);
const TMP12 = new Array<number>(12).fill(0);
const TMP12C = new Array<number>(12).fill(0);

/** Applies a face turn to the permutation arrays only (phase-1 search tracks
 * cp/ep; orientations travel through the move tables). */
function applyFacePerm(cp: number[], ep: number[], face: number, times: number): void {
  const mcp = BASIC_CP[face], mep = BASIC_EP[face];
  for (let k = 0; k < times; k++) {
    for (let i = 0; i < 8; i++) TMP8[i] = cp[i];
    for (let i = 0; i < 12; i++) TMP12[i] = ep[i];
    for (let to = 0; to < 8; to++) cp[to] = TMP8[mcp[to]];
    for (let to = 0; to < 12; to++) ep[to] = TMP12[mep[to]];
  }
}

/** Parse a 54-letter facelet string into cubie arrays. Returns false when invalid. */
function fromFacelets(s: string, cp: number[], co: number[], ep: number[], eo: number[]): boolean {
  if (s.length !== 54) return false;
  for (let i = 0; i < 8; i++) {
    const a = s[CORNER_FACELET[i][0]], b = s[CORNER_FACELET[i][1]], c = s[CORNER_FACELET[i][2]];
    const piece = cornerByColors.get([a, b, c].sort().join(''));
    if (piece === undefined) return false;
    cp[i] = piece;
    // Orientation: position (in this corner's facelet list) of the facelet
    // carrying the piece's U/D colour.
    const primary = CORNER_COLOR[piece][0];
    co[i] = a === primary ? 0 : b === primary ? 1 : 2;
  }
  for (let i = 0; i < 12; i++) {
    const a = s[EDGE_FACELET[i][0]], b = s[EDGE_FACELET[i][1]];
    const piece = edgeByColors.get([a, b].sort().join(''));
    if (piece === undefined) return false;
    ep[i] = piece;
    eo[i] = a === EDGE_COLOR[piece][0] ? 0 : 1;
  }
  return true;
}

// ---------------------------------------------------------------------------
// Coordinates. Twist: corner orientations as a base-3 number over the first
// 7 corners (0..2186). Flip: edge orientations as bits over the first 11
// edges (0..2047). Slice: rank of the 4 middle-slice edge positions among
// the 12 slots (0..494). Corner perm: Lehmer code of cp (0..40319).
// UD edge perm: Lehmer code of ep[0..7] (0..40319). Middle edge perm:
// Lehmer code of ep[8..11]-8 (0..23).
// ---------------------------------------------------------------------------
function twistOf(co: number[]): number {
  let t = 0;
  for (let i = 0; i < 7; i++) t = t * 3 + co[i];
  return t;
}
function flipOf(eo: number[]): number {
  let f = 0;
  for (let i = 0; i < 11; i++) f = f * 2 + eo[i];
  return f;
}
function sliceOf(ep: number[]): number {
  // Positions of the 4 middle-slice pieces (8..11), ascending.
  const q: number[] = [];
  for (let i = 0; i < 12; i++) if (ep[i] >= 8) q.push(i);
  return Cnk[q[0]][1] + Cnk[q[1]][2] + Cnk[q[2]][3] + Cnk[q[3]][4];
}
function permIndex(p: number[], n: number): number {
  let idx = 0;
  for (let i = 0; i < n; i++) {
    let c = 0;
    for (let j = i + 1; j < n; j++) if (p[j] < p[i]) c++;
    idx += c * FACT[n - 1 - i];
  }
  return idx;
}
function cornerPermOf(cp: number[]): number { return permIndex(cp, 8); }
function udEdgePermOf(ep: number[]): number { return permIndex(ep.slice(0, 8), 8); }
function midEdgePermOf(ep: number[]): number {
  return permIndex([ep[8] - 8, ep[9] - 8, ep[10] - 8, ep[11] - 8], 4);
}

// Inverse mappings: coordinate -> cubie arrays (for move-table generation).
function twistToCo(t: number, co: number[]): void {
  let sum = 0;
  for (let i = 6; i >= 0; i--) { co[i] = t % 3; sum += co[i]; t = (t / 3) | 0; }
  co[7] = (3 - (sum % 3)) % 3;
}
function flipToEo(f: number, eo: number[]): void {
  let sum = 0;
  for (let i = 10; i >= 0; i--) { eo[i] = f % 2; sum += eo[i]; f = (f / 2) | 0; }
  eo[11] = sum % 2;
}
function sliceToEp(s: number, ep: number[]): void {
  // Unrank: largest q3 with C(q3,4) <= s, then q2, q1, q0.
  const q = [0, 0, 0, 0];
  let r = s;
  for (let k = 4; k >= 1; k--) {
    let n = k - 1;
    while (Cnk[n + 1][k] <= r) n++;
    q[k - 1] = n;
    r -= Cnk[n][k];
  }
  let mid = 0, ud = 0;
  for (let i = 0; i < 12; i++) {
    if (mid < 4 && q[mid] === i) { ep[i] = 8 + mid; mid++; }
    else { ep[i] = ud; ud++; }
  }
}
function permToArray(idx: number, n: number, out: number[]): void {
  const avail: number[] = [];
  for (let i = 0; i < n; i++) avail.push(i);
  for (let i = 0; i < n; i++) {
    const f = FACT[n - 1 - i];
    const c = (idx / f) | 0;
    idx -= c * f;
    out[i] = avail.splice(c, 1)[0];
  }
}

// ---------------------------------------------------------------------------
// Move tables. Each is built by taking every value of a coordinate, forming
// the cubie state with that coordinate (everything else solved), applying
// each of the 18 moves, and reading the coordinate back.
// ---------------------------------------------------------------------------
const N_TWIST = 2187, N_FLIP = 2048, N_SLICE = 495, N_CPERM = 40320, N_EPERM = 40320, N_MEPERM = 24;
const SOLVED_SLICE = 494; // sliceOf(identity)

let twistMove: Uint16Array;
let flipMove: Uint16Array;
let sliceMove: Uint16Array;
let cornerPermMove: Uint16Array; // [cpIdx*10 + g1slot], G1 moves only
let udEdgeMove: Uint16Array;
let midEdgeMove: Uint16Array;
// The 10 moves of G1 (quarter turns of U/D, half turns of the rest).
const G1_MOVES = [0, 1, 2, 4, 7, 9, 10, 11, 13, 16];
const G1_SLOT = new Map<number, number>();
G1_MOVES.forEach((m, i) => G1_SLOT.set(m, i));

function buildMoveTables(): void {
  const cp = [0, 1, 2, 3, 4, 5, 6, 7], co = [0, 0, 0, 0, 0, 0, 0, 0];
  const ep = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], eo = [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0];
  const reset = (): void => {
    for (let i = 0; i < 8; i++) { cp[i] = i; co[i] = 0; }
    for (let i = 0; i < 12; i++) { ep[i] = i; eo[i] = 0; }
  };
  twistMove = new Uint16Array(N_TWIST * 18);
  for (let t = 0; t < N_TWIST; t++) {
    reset(); twistToCo(t, co);
    for (let m = 0; m < 18; m++) {
      const f = (m / 3) | 0, p = m % 3;
      applyFace(cp, co, ep, eo, f, p + 1);
      twistMove[t * 18 + m] = twistOf(co);
      applyFace(cp, co, ep, eo, f, 3 - p);
    }
  }
  flipMove = new Uint16Array(N_FLIP * 18);
  for (let f0 = 0; f0 < N_FLIP; f0++) {
    reset(); flipToEo(f0, eo);
    for (let m = 0; m < 18; m++) {
      const f = (m / 3) | 0, p = m % 3;
      applyFace(cp, co, ep, eo, f, p + 1);
      flipMove[f0 * 18 + m] = flipOf(eo);
      applyFace(cp, co, ep, eo, f, 3 - p);
    }
  }
  sliceMove = new Uint16Array(N_SLICE * 18);
  for (let s = 0; s < N_SLICE; s++) {
    reset(); sliceToEp(s, ep);
    for (let m = 0; m < 18; m++) {
      const f = (m / 3) | 0, p = m % 3;
      applyFace(cp, co, ep, eo, f, p + 1);
      sliceMove[s * 18 + m] = sliceOf(ep);
      applyFace(cp, co, ep, eo, f, 3 - p);
    }
  }
  cornerPermMove = new Uint16Array(N_CPERM * 10);
  for (let c = 0; c < N_CPERM; c++) {
    reset(); permToArray(c, 8, cp);
    for (let g = 0; g < 10; g++) {
      const m = G1_MOVES[g], f = (m / 3) | 0, p = m % 3;
      applyFace(cp, co, ep, eo, f, p + 1);
      cornerPermMove[c * 10 + g] = cornerPermOf(cp);
      applyFace(cp, co, ep, eo, f, 3 - p);
    }
  }
  udEdgeMove = new Uint16Array(N_EPERM * 10);
  for (let e = 0; e < N_EPERM; e++) {
    reset(); permToArray(e, 8, ep);
    // Keep the middle-slice edges solved (pieces 8..11 in slots 8..11).
    for (let g = 0; g < 10; g++) {
      const m = G1_MOVES[g], f = (m / 3) | 0, p = m % 3;
      applyFace(cp, co, ep, eo, f, p + 1);
      udEdgeMove[e * 10 + g] = udEdgePermOf(ep);
      applyFace(cp, co, ep, eo, f, 3 - p);
    }
  }
  midEdgeMove = new Uint16Array(N_MEPERM * 10);
  for (let e = 0; e < N_MEPERM; e++) {
    reset();
    const me = [0, 1, 2, 3];
    permToArray(e, 4, me);
    for (let i = 0; i < 4; i++) ep[8 + i] = 8 + me[i];
    for (let g = 0; g < 10; g++) {
      const m = G1_MOVES[g], f = (m / 3) | 0, p = m % 3;
      applyFace(cp, co, ep, eo, f, p + 1);
      midEdgeMove[e * 10 + g] = midEdgePermOf(ep);
      applyFace(cp, co, ep, eo, f, 3 - p);
    }
  }
}

// ---------------------------------------------------------------------------
// Pruning tables: BFS distances to the solved coordinate, built at start-up.
// A table entry is the fewest moves that reach the solved value of that
// coordinate, hence a lower bound on the moves still needed: an admissible
// heuristic for the search. Combined tables (slice x twist, slice x flip,
// corner-perm x middle-edge-perm) prune far harder than the single ones.
// ---------------------------------------------------------------------------
let twistPrun: Int8Array;
let flipPrun: Int8Array;
let slicePrun: Int8Array;
let sliceTwistPrun: Int8Array;
let sliceFlipPrun: Int8Array;
let cornerPrun: Int8Array;
let udEdgePrun: Int8Array;
let midEdgePrun: Int8Array;
let cornerMidPrun: Int8Array;

/** BFS over one coordinate with a move table [state*nMoves + m]. */
function bfsSingle(n: number, move: Uint16Array, nMoves: number, start: number): Int8Array {
  const dist = new Int8Array(n).fill(-1);
  const q = new Int32Array(n);
  let head = 0, tail = 0;
  dist[start] = 0;
  q[tail++] = start;
  while (head < tail) {
    const s = q[head++];
    const d = dist[s] + 1;
    const base = s * nMoves;
    for (let m = 0; m < nMoves; m++) {
      const ns = move[base + m];
      if (dist[ns] < 0) { dist[ns] = d; q[tail++] = ns; }
    }
  }
  return dist;
}

/** BFS over a pair of coordinates with two move tables. Index = a*n2 + b. */
function bfsPair(n1: number, n2: number, move1: Uint16Array, move2: Uint16Array, nMoves: number, start1: number, start2: number): Int8Array {
  const n = n1 * n2;
  const dist = new Int8Array(n).fill(-1);
  const q1 = new Int32Array(n), q2 = new Int32Array(n);
  let head = 0, tail = 0;
  dist[start1 * n2 + start2] = 0;
  q1[tail] = start1; q2[tail] = start2; tail++;
  while (head < tail) {
    const a = q1[head], b = q2[head]; head++;
    const d = dist[a * n2 + b] + 1;
    const ba = a * nMoves, bb = b * nMoves;
    for (let m = 0; m < nMoves; m++) {
      const na = move1[ba + m], nb = move2[bb + m];
      const idx = na * n2 + nb;
      if (dist[idx] < 0) { dist[idx] = d; q1[tail] = na; q2[tail] = nb; tail++; }
    }
  }
  return dist;
}

function buildPruningTables(): void {
  twistPrun = bfsSingle(N_TWIST, twistMove, 18, 0);
  flipPrun = bfsSingle(N_FLIP, flipMove, 18, 0);
  slicePrun = bfsSingle(N_SLICE, sliceMove, 18, SOLVED_SLICE);
  sliceTwistPrun = bfsPair(N_SLICE, N_TWIST, sliceMove, twistMove, 18, SOLVED_SLICE, 0);
  sliceFlipPrun = bfsPair(N_SLICE, N_FLIP, sliceMove, flipMove, 18, SOLVED_SLICE, 0);
  cornerPrun = bfsSingle(N_CPERM, cornerPermMove, 10, 0);
  udEdgePrun = bfsSingle(N_EPERM, udEdgeMove, 10, 0);
  midEdgePrun = bfsSingle(N_MEPERM, midEdgeMove, 10, 0);
  cornerMidPrun = bfsPair(N_CPERM, N_MEPERM, cornerPermMove, midEdgeMove, 10, 0, 0);
}

// ---------------------------------------------------------------------------
// Search: descending improvement on total move count.
// For target total T, a bounded two-phase search: phase 1 walks move
// sequences toward G1, pruned by the combined slice-twist / slice-flip
// tables, trying the moves that reduce h1 most first; the phase-1 depth is
// deepened one step at a time, so G1 states are completed shallowest first
// (where the phase-2 budget is largest), each exactly once. A G1 state is
// finished by a phase-2 iterative-deepening search (pruned by the corner /
// edge / combined corner x middle-edge tables) limited to T - depth.
// ---------------------------------------------------------------------------
const DEBUG = process.env.SOLVER_DEBUG === '1';
const MAX_PHASE1 = 12;
let nodes = 0;
let nodeBudget = 0;
let aborted = false;
let bestLen = 23;
let bestMoves: number[] | null = null;
const path1: number[] = new Array(12).fill(0);
const path2: number[] = new Array(18).fill(0);
// Candidate moves per phase-1 depth: five parallel arrays per depth (move,
// h1, and the three coordinates the move leaves behind), so the move loop
// never recomputes a transition the candidate scan already made.
const candM: Int32Array[] = [];
const candH: Int32Array[] = [];
const candTw: Int32Array[] = [];
const candFl: Int32Array[] = [];
const candSl: Int32Array[] = [];
for (let d = 0; d <= MAX_PHASE1; d++) {
  candM.push(new Int32Array(18));
  candH.push(new Int32Array(18));
  candTw.push(new Int32Array(18));
  candFl.push(new Int32Array(18));
  candSl.push(new Int32Array(18));
}
// Working cubie arrays for one G1 leaf's replay (see dfs1).
const cpW = [0, 1, 2, 3, 4, 5, 6, 7];
const epW = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11];
// The cube's starting permutations, for the leaf replay.
let cp0G: number[] = cpW;
let ep0G: number[] = epW;

function h2fun(cpI: number, epI: number, meI: number): number {
  let h = cornerPrun[cpI];
  const he = udEdgePrun[epI];
  if (he > h) h = he;
  const hm = midEdgePrun[meI];
  if (hm > h) h = hm;
  const hcm = cornerMidPrun[cpI * 24 + meI];
  if (hcm > h) h = hcm;
  return h;
}

/** Phase-2 depth-first search with an exact depth limit. Records any solution found. */
function dfs2(cpI: number, epI: number, meI: number, depth: number, maxDepth: number, lastFace: number, prevFace: number, d1: number): boolean {
  if (++nodes > nodeBudget) { aborted = true; return false; }
  const h = h2fun(cpI, epI, meI);
  if (h === 0) {
    const total = d1 + depth;
    if (total < bestLen) {
      bestLen = total;
      bestMoves = path1.slice(0, d1).concat(path2.slice(0, depth));
    }
    return true;
  }
  if (depth >= maxDepth || h > maxDepth - depth) return false;
  for (let g = 0; g < 10; g++) {
    const m = G1_MOVES[g];
    const f = (m / 3) | 0;
    if (f === lastFace) continue;
    if (f === OPP[lastFace] && f === prevFace) continue;
    const ncp = cornerPermMove[cpI * 10 + g];
    const nep = udEdgeMove[epI * 10 + g];
    const nme = midEdgeMove[meI * 10 + g];
    path2[depth] = m;
    if (dfs2(ncp, nep, nme, depth + 1, maxDepth, f, lastFace, d1)) return true;
    if (aborted) return false;
  }
  return false;
}

/** Phase-1 depth-first search for one phase-1 depth cap d1max, bounded by
 * total length maxTotal. Phase 2 is attempted only at nodes of depth exactly
 * d1max that are in G1: shallower G1 states were tried by earlier caps, so
 * every G1 state is completed exactly once, shallowest first (where the
 * phase-2 budget T - depth is largest). Returns true on a solution. */
function dfs1(tw: number, fl: number, sl: number, depth: number, lastFace: number, prevFace: number, d1max: number, maxTotal: number): boolean {
  if (++nodes > nodeBudget) { aborted = true; return false; }
  const h1 = Math.max(sliceTwistPrun[sl * 2187 + tw], sliceFlipPrun[sl * 2048 + fl]);
  if (depth + h1 > d1max) return false;
  if (depth === d1max) {
    if (h1 !== 0) return false;
    const R = maxTotal - d1max;
    // Rebuild the leaf's cubie state by replaying this phase-1 path from the
    // cube's start (the search itself tracks only the twist/flip/slice
    // coordinates; replaying once per G1 leaf is far cheaper than carrying
    // the permutations through every phase-1 node).
    for (let i = 0; i < 8; i++) cpW[i] = cp0G[i];
    for (let i = 0; i < 12; i++) epW[i] = ep0G[i];
    for (let i = 0; i < d1max; i++) {
      const m = path1[i];
      applyFacePerm(cpW, epW, (m / 3) | 0, (m % 3) + 1);
    }
    const cpI = cornerPermOf(cpW);
    const epI = udEdgePermOf(epW);
    const meI = midEdgePermOf(epW);
    const h2 = h2fun(cpI, epI, meI);
    if (h2 > R) return false;
    for (let l2 = h2; l2 <= R; l2++) {
      if (dfs2(cpI, epI, meI, 0, l2, -1, -1, d1max)) return true;
      if (aborted) return false;
    }
    return false;
  }
  // Candidate moves, ordered by the h1 they leave behind (best first), with
  // each move's resulting coordinates packed beside it.
  const cM = candM[depth], cH = candH[depth], cTw = candTw[depth], cFl = candFl[depth], cSl = candSl[depth];
  let nc = 0;
  for (let m = 0; m < 18; m++) {
    const f = (m / 3) | 0;
    if (f === lastFace) continue;
    if (f === OPP[lastFace] && f === prevFace) continue;
    const ntw = twistMove[tw * 18 + m];
    const nfl = flipMove[fl * 18 + m];
    const nsl = sliceMove[sl * 18 + m];
    const h = Math.max(sliceTwistPrun[nsl * 2187 + ntw], sliceFlipPrun[nsl * 2048 + nfl]);
    if (depth + 1 + h > d1max) continue;
    cM[nc] = m; cH[nc] = h; cTw[nc] = ntw; cFl[nc] = nfl; cSl[nc] = nsl; nc++;
  }
  // Insertion sort by (h, m): the candidate list is tiny and nearly sorted
  // in move order, so this beats a general sort here.
  for (let i = 1; i < nc; i++) {
    const vm = cM[i], vh = cH[i], vt = cTw[i], vf = cFl[i], vs = cSl[i];
    const key = (vh << 5) | vm;
    let j = i - 1;
    while (j >= 0 && ((cH[j] << 5) | cM[j]) > key) {
      cM[j + 1] = cM[j]; cH[j + 1] = cH[j]; cTw[j + 1] = cTw[j]; cFl[j + 1] = cFl[j]; cSl[j + 1] = cSl[j];
      j--;
    }
    cM[j + 1] = vm; cH[j + 1] = vh; cTw[j + 1] = vt; cFl[j + 1] = vf; cSl[j + 1] = vs;
  }
  for (let i = 0; i < nc; i++) {
    const m = cM[i];
    const f = (m / 3) | 0;
    path1[depth] = m;
    if (dfs1(cTw[i], cFl[i], cSl[i], depth + 1, f, lastFace, d1max, maxTotal)) return true;
    if (aborted) return false;
  }
  return false;
}

// ---------------------------------------------------------------------------// ---------------------------------------------------------------------------
// Per-cube solve. Round 0 finds any solution at T=22; improvement rounds
// then try T = bestLen - 1, one length at a time. A round that is cut by
// its node cap is retried once with the cube's remaining budget; a round
// that finishes without finding a solution proves the cube two-phase
// optimal at bestLen, so improving stops. `resume` restarts from a
// previously found solution (pass 2), skipping round 0.
// ---------------------------------------------------------------------------
type RoundStatus = 'found' | 'exhausted' | 'cut';

/** One round at total length T: deepens the phase-1 depth one step at a
 * time. 'found' a solution of length <= T; 'exhausted' proved none exists;
 * 'cut' ran out of the round's node cap before deciding. */
function runRound(T: number, cap: number, tw: number, fl: number, sl: number, cp0: number[], ep0: number[]): RoundStatus {
  aborted = false;
  nodeBudget = nodes + cap;
  const startNodes = nodes;
  cp0G = cp0;
  ep0G = ep0;
  const d1lo = Math.max(sliceTwistPrun[sl * 2187 + tw], sliceFlipPrun[sl * 2048 + fl]);
  const d1hi = Math.min(MAX_PHASE1, T);
  for (let d1max = d1lo; d1max <= d1hi; d1max++) {
    if (dfs1(tw, fl, sl, 0, -1, -1, d1max, T)) {
      if (DEBUG) console.error(`[solver] round T=${T} d1max=${d1max} found len=${bestLen} nodes=${nodes - startNodes}`);
      return 'found';
    }
    if (aborted) {
      if (DEBUG) console.error(`[solver] round T=${T} cut len=${bestLen} nodes=${nodes - startNodes}`);
      return 'cut';
    }
  }
  if (DEBUG) console.error(`[solver] round T=${T} exhausted len=${bestLen} nodes=${nodes - startNodes}`);
  return 'exhausted';
}

interface CubeResult {
  moves: number[];
  usedNodes: number;
  exhausted: boolean;
  solved: boolean;
}

function solveCube(facelets: string, budget: number, resume?: { moves: number[]; len: number }): CubeResult {
  const cp = [0, 1, 2, 3, 4, 5, 6, 7], co = [0, 0, 0, 0, 0, 0, 0, 0];
  const ep = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], eo = [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0];
  if (!fromFacelets(facelets, cp, co, ep, eo)) return { moves: [], usedNodes: 0, exhausted: false, solved: false };
  if (cp.every((v, i) => v === i) && co.every((v) => v === 0) && ep.every((v, i) => v === i) && eo.every((v) => v === 0)) {
    return { moves: [], usedNodes: 0, exhausted: true, solved: true };
  }
  nodes = 0;
  aborted = false;
  bestLen = resume ? resume.len : 23;
  bestMoves = resume ? resume.moves.slice() : null;
  // Pass 1 (no resume) caps each improvement round at ROUND_CAP; a pass-2
  // retry (resume) is uncapped within its share, so it can push past the
  // point where pass 1 was cut.
  const roundCap = resume ? Infinity : ROUND_CAP;
  const tw = twistOf(co), fl = flipOf(eo), sl = sliceOf(ep);
  if (!resume) {
    // Round 0 must land (an unsolved cube scores 0), so it gets the whole
    // share as one cap: a retry after a cut would only re-run the same
    // deterministic search and cut at the same point.
    const st = runRound(22, budget, tw, fl, sl, cp, ep);
    if (bestMoves === null) return { moves: [], usedNodes: nodes, exhausted: false, solved: false };
  }
  while (bestLen > 1 && nodes < budget) {
    const remaining = budget - nodes;
    if (remaining < 200000) break;
    // One cap per round: proving a length impossible must never eat the
    // whole remaining budget (that proof buys no points); a round cut short
    // simply stops this cube's improvement in this pass, and pass 2 may
    // retry it with a larger share.
    const st = runRound(bestLen - 1, Math.min(remaining, roundCap), tw, fl, sl, cp, ep);
    if (st === 'found') continue;
    if (st === 'exhausted') return { moves: bestMoves ?? [], usedNodes: nodes, exhausted: true, solved: true };
    break;
  }
  return { moves: bestMoves ?? [], usedNodes: nodes, exhausted: false, solved: true };
}

/** Replays moves on the parsed cube; true when the cube ends solved. The
 * checker does this too, but catching a bad solution here (a bug would cost
 * the whole cube) is worth the few microseconds. */
function verifySolved(facelets: string, moves: number[]): boolean {
  const cp = [0, 1, 2, 3, 4, 5, 6, 7], co = [0, 0, 0, 0, 0, 0, 0, 0];
  const ep = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], eo = [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0];
  if (!fromFacelets(facelets, cp, co, ep, eo)) return false;
  for (const m of moves) applyFace(cp, co, ep, eo, (m / 3) | 0, (m % 3) + 1);
  return cp.every((v, i) => v === i) && co.every((v) => v === 0) && ep.every((v, i) => v === i) && eo.every((v) => v === 0);
}

// ---------------------------------------------------------------------------
// Main: one run answers the whole set. Pass 1 gives every cube an equal
// share of the node budget; pass 2 hands the leftover to the cubes that
// can still improve (unsolved cubes first). Node counts, never the clock,
// bound the work, so two runs write the same bytes.
// ---------------------------------------------------------------------------
const TOTAL_NODES = 90000000;
// One improvement round never spends more than this: proving a single length
// impossible buys no points, and the leftover is worth more on other cubes
// (pass 2 redistributes it). Round 0 (finding any solution) is uncapped
// within the cube's share. Calibrated: the costliest single improvement
// round on the practice set was ~4.3M nodes (an optimality proof), so 6M
// never cuts a round that would have finished, it only bounds the proofs.
const ROUND_CAP = 6000000;
const I = process.env.MAKEFUN_INPUT_DIR ?? '/input';
const O = process.env.MAKEFUN_OUTPUT_DIR ?? '/output';

const t0 = Date.now();
buildMoveTables();
if (DEBUG) console.error(`[solver] move tables built in ${Date.now() - t0} ms`);
const t1 = Date.now();
buildPruningTables();
if (DEBUG) console.error(`[solver] pruning tables built in ${Date.now() - t1} ms`);
const ids = readdirSync(I).sort();
const share = Math.floor(TOTAL_NODES / ids.length);
interface CubeState { id: string; facelets: string; moves: number[]; exhausted: boolean; solved: boolean; }
const states: CubeState[] = [];
let spent = 0;
const writeOut = (st: CubeState): void => {
  mkdirSync(join(O, st.id), { recursive: true });
  writeFileSync(join(O, st.id, 'solution.txt'), st.moves.map((m) => MOVE_NAMES[m]).join(' ') + '\n');
};
for (const id of ids) {
  const facelets = readFileSync(join(I, id, 'cube.txt'), 'utf8').trim();
  const s0 = Date.now();
  const r = solveCube(facelets, share);
  spent += r.usedNodes;
  const st: CubeState = { id, facelets, moves: r.moves, exhausted: r.exhausted, solved: r.solved && verifySolved(facelets, r.moves) };
  states.push(st);
  writeOut(st);
  if (DEBUG) console.error(`[solver] pass1 ${id}: len=${r.moves.length} nodes=${r.usedNodes} exhausted=${r.exhausted} ${Date.now() - s0} ms`);
}
// Pass 2: redistribute the leftover budget, unsolved cubes first.
let budgetLeft = TOTAL_NODES - spent;
for (let round = 0; round < 4 && budgetLeft > 1000000; round++) {
  const todo = states.filter((s) => !s.exhausted && (s.solved || round === 0));
  if (todo.length === 0) break;
  // Unsolved cubes (no solution at all) go first.
  todo.sort((a, b) => Number(a.solved) - Number(b.solved));
  let usedThisRound = 0;
  for (const st of todo) {
    if (budgetLeft <= 200000) break;
    const b = Math.floor(budgetLeft / todo.length);
    if (b < 200000) break;
    const s0 = Date.now();
    const r = st.solved
      ? solveCube(st.facelets, b, { moves: st.moves, len: st.moves.length })
      : solveCube(st.facelets, b);
    usedThisRound += r.usedNodes;
    budgetLeft -= r.usedNodes;
    if (r.moves.length > 0) st.moves = r.moves;
    st.exhausted = r.exhausted;
    st.solved = (r.solved || st.solved) && verifySolved(st.facelets, st.moves);
    writeOut(st);
    if (DEBUG) console.error(`[solver] pass2.${round} ${st.id}: len=${st.moves.length} nodes=${r.usedNodes} exhausted=${r.exhausted} ${Date.now() - s0} ms`);
  }
  if (usedThisRound === 0) break;
}
if (DEBUG) console.error(`[solver] total ${Date.now() - t0} ms lens=${states.map((s) => s.moves.length).join(',')} spent=${spent} budgetLeft=${budgetLeft}`);
