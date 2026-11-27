// Fast exact drop-in for makefun-diff 1.0.0 (make.fun's own line diff).
//
// `run(input)` returns, for every input `{ old, new }`, exactly the answer
// makefun-diff 1.0.0 returns: make.fun's own patch of the two texts, as one
// string. The rule, from the reference's header:
//
//   Lines. A text is cut after every "\n" (the only separator; a "\r" is part
//   of its line), and a last line with no "\n" is a line too. The empty text
//   has no lines; "\n" has one, an empty line. Two lines are equal when they
//   are the same code units, their "\n" (or its absence) included.
//
//   The edit script. The lines both texts share at their start are kept (the
//   longest common prefix), then the lines both share at their end, of the
//   lines left (the longest common suffix). Between them, Myers's greedy
//   search runs from the first lines: for d = 0, 1, 2, ... edits and each
//   diagonal k = x - y from -d to d in steps of 2, the furthest point a path
//   of d edits reaches on k is either one old line past the furthest (d-1)
//   point on diagonal k - 1 (a deletion) or one new line past the furthest
//   (d-1) point on diagonal k + 1 (an insertion), whichever lies further
//   into the old text, and the deletion when both reach the same point; a
//   move past the end of either text is no candidate, and no diagonal is
//   pruned at the edges. From that point the path keeps every line equal in
//   both texts as far as it can. The first path to reach the ends of both
//   texts is the edit script.
//
//   The patch. A first line "makefun-diff/1 old=<N> new=<M> hunks=<H>
//   deleted=<D> inserted=<I>", then each hunk: a line "@ <os> <ol> <ns>
//   <nl>", then one line per line it covers: "=" for a kept line, "-" for a
//   deleted one, "+" for an inserted one. Each run of changes between two
//   kept lines lists its deletions, then its insertions. A hunk holds every
//   change run with up to 3 kept lines before and after it, and two runs with
//   at most 6 kept lines between them share a hunk. A line that ends its
//   file without a newline is written with one and followed by a line "%".
//   Identical texts are the first line alone.
//
// How this is faster than the reference while returning the same answer:
//
//   - The reference keeps a path object per (d, k) step, with a linked list
//     of components, and allocates a new object for every step. This code
//     keeps only the furthest x per diagonal in two reused Int32Arrays (the
//     current and the previous row) and stores one Int32 per (d, k) in a
//     single growing trace, from which the winning path is rebuilt by
//     walking back. Same decisions at every step (same candidates, same
//     bounds, same tie-break, same k order), so the script is identical.
//   - Lines are tokenized with indexOf/slice (sliced strings share the
//     parent's storage; no per-line copy, no interning map). Line equality
//     is a plain string ===, which is all the search needs: the snake work
//     is tiny next to the (d, k) loop, so interning would only add cost.
//   - No allocation inside the search loop: the V rows and the trace are
//     reused across cases and only grow when a case needs more room.
//   - The patch is built with the reference's own grouping, straight from
//     the rebuilt runs, into one array joined once.
//
// Determinism: no clock, no randomness, no environment reads; the same
// input always yields the same output byte for byte.

/** The patch's first word. */
export const FORMAT = 'makefun-diff/1';

/** The kept lines a hunk shows before and after each change run. */
export const CONTEXT = 3;

const KEEP = 0;
const DELETE = 1;
const INSERT = 2;

// ---------------------------------------------------------------- scratch

/** The two V rows, reused across cases; grown when a case needs more room. */
let Vprev = new Int32Array(0);
let Vcur = new Int32Array(0);
let vCap = 0;

/** The trace, reused across cases; row d starts at d*d and holds 2d+1 ints. */
let trace = new Int32Array(0);
let traceCap = 0;

function ensureV(size) {
  if (vCap >= size) return;
  vCap = size;
  Vprev = new Int32Array(size);
  Vcur = new Int32Array(size);
}

function ensureTrace(need) {
  if (traceCap >= need) return;
  let next = traceCap === 0 ? 1 << 20 : traceCap;
  while (next < need) next *= 2;
  const grown = new Int32Array(next);
  if (traceCap > 0) grown.set(trace);
  trace = grown;
  traceCap = next;
}

// ---------------------------------------------------------------- tokenize

/** A text's lines, each with its "\n" (the last one without, when the text does not end in one). */
function tokenize(text) {
  const lines = [];
  let start = 0;
  for (;;) {
    const nl = text.indexOf('\n', start);
    if (nl === -1) {
      if (start < text.length) lines.push(text.slice(start));
      break;
    }
    lines.push(text.slice(start, nl + 1));
    start = nl + 1;
  }
  return lines;
}

// ---------------------------------------------------------------- Myers

/**
 * The runs of the edit script of a[a0..a1) into b[b0..b1): [[kind, count]],
 * in order, kinds KEEP/DELETE/INSERT, consecutive runs merged. The script is
 * the reference's: same candidates, same bounds, same tie-break, same k
 * order, same first path to reach both ends.
 */
function myersRuns(a, b, a0, a1, b0, b1) {
  const N = a1 - a0;
  const M = b1 - b0;
  if (N === 0) return M === 0 ? [] : [[INSERT, M]];
  if (M === 0) return [[DELETE, N]];

  const maxD = N + M;
  const width = 2 * maxD + 3;
  const off = maxD + 1;
  ensureV(width);
  Vprev.fill(-1);
  Vcur.fill(-1);

  // d = 0: the snake from the first lines.
  let x = 0;
  while (x < N && x < M && a[a0 + x] === b[b0 + x]) x++;
  Vprev[off] = x;
  ensureTrace(1);
  trace[0] = x;
  let D = 0;
  let Dk = 0;
  if (x < N || x < M) {
    let found = false;
    for (let d = 1; d <= maxD && !found; d++) {
      ensureTrace((d + 1) * (d + 1));
      const rowBase = d * d;
      let p = off - d; // V index for k = -d
      let tp = rowBase; // trace index for k = -d
      for (let k = -d; k <= d; k += 2, p += 2, tp += 2) {
        const xDel = Vprev[p - 1];
        const xIns = Vprev[p + 1];
        // A deletion needs an old line to delete; an insertion needs a new
        // line to insert. (A slot of -1 means no path reached that diagonal.)
        const canDel = xDel >= 0 && xDel < N;
        const canIns = xIns >= 0 && xIns - k <= M;
        let nx;
        if (canDel && (!canIns || xDel + 1 >= xIns)) nx = xDel + 1;
        else if (canIns) nx = xIns;
        else {
          Vcur[p] = -1;
          trace[tp] = -1;
          continue;
        }
        // The snake: every line equal in both, as far as it goes.
        let y = nx - k;
        while (nx < N && y < M && a[a0 + nx] === b[b0 + y]) {
          nx++;
          y++;
        }
        Vcur[p] = nx;
        trace[tp] = nx;
        if (nx >= N && y >= M) {
          D = d;
          Dk = k;
          found = true;
          break;
        }
      }
      const tmp = Vprev;
      Vprev = Vcur;
      Vcur = tmp;
    }
    if (!found) throw new Error('makefun-diff: the search ended without reaching both ends');
  }

  // Walk the winning path back through the trace. At each step the
  // predecessor is recomputed with the same rule the forward pass used, so
  // the rebuilt path is the one the forward pass found first.
  const runs = [];
  let d = D;
  let k = Dk;
  let xEnd = trace[d * d + k + d];
  while (d > 0) {
    const prevBase = (d - 1) * (d - 1);
    const prevOff = d - 1;
    const jDel = k - 1;
    const jIns = k + 1;
    const xPrevDel = jDel >= -prevOff && jDel <= prevOff ? trace[prevBase + jDel + prevOff] : -1;
    const xPrevIns = jIns >= -prevOff && jIns <= prevOff ? trace[prevBase + jIns + prevOff] : -1;
    const canDel = xPrevDel >= 0 && xPrevDel < N;
    const canIns = xPrevIns >= 0 && xPrevIns - k <= M;
    const del = canDel && (!canIns || xPrevDel + 1 >= xPrevIns);
    const xBefore = del ? xPrevDel + 1 : xPrevIns;
    const snake = xEnd - xBefore;
    if (snake > 0) runs.push([KEEP, snake]);
    runs.push([del ? DELETE : INSERT, 1]);
    xEnd = del ? xPrevDel : xPrevIns;
    k = del ? k - 1 : k + 1;
    d--;
  }
  if (xEnd > 0) runs.push([KEEP, xEnd]);
  runs.reverse();
  // Merge consecutive runs of one kind.
  const merged = [];
  for (let i = 0; i < runs.length; i++) {
    const r = runs[i];
    const last = merged[merged.length - 1];
    if (last !== undefined && last[0] === r[0]) last[1] += r[1];
    else merged.push([r[0], r[1]]);
  }
  return merged;
}

// ---------------------------------------------------------------- the patch

/** A line as the patch writes it: its op, the line, a newline, and "%" on a line of its own when it had none. */
function written(op, line) {
  return line.endsWith('\n') ? op + line : op + line + '\n%\n';
}

/** make.fun's own patch of input.old into input.new. */
export function diffPatch(input) {
  if (input === null || typeof input !== 'object' || typeof input.old !== 'string' || typeof input.new !== 'string') {
    throw new TypeError('makefun-diff: the input is { old, new }, two strings');
  }
  const a = tokenize(input.old);
  const b = tokenize(input.new);
  const n = a.length;
  const m = b.length;
  // The common prefix, then the common suffix of what is left.
  let prefix = 0;
  while (prefix < n && prefix < m && a[prefix] === b[prefix]) prefix++;
  let suffix = 0;
  while (suffix < n - prefix && suffix < m - prefix && a[n - 1 - suffix] === b[m - 1 - suffix]) suffix++;
  const runs = [];
  if (prefix > 0) runs.push([KEEP, prefix]);
  const mid = myersRuns(a, b, prefix, n - suffix, prefix, m - suffix);
  for (let i = 0; i < mid.length; i++) runs.push(mid[i]);
  if (suffix > 0) runs.push([KEEP, suffix]);

  // The change runs: each a stretch of deletions and insertions between two kept lines, at old line o and new line p.
  const changes = [];
  let o = 0;
  let p = 0;
  let deleted = 0;
  let inserted = 0;
  for (let i = 0; i < runs.length; i++) {
    const kind = runs[i][0];
    const count = runs[i][1];
    if (kind === KEEP) {
      o += count;
      p += count;
      continue;
    }
    let c = changes[changes.length - 1];
    if (c === undefined || c.o + c.dels !== o || c.p + c.ins !== p) {
      c = { o, p, dels: 0, ins: 0 };
      changes.push(c);
    }
    if (kind === DELETE) {
      c.dels += count;
      o += count;
      deleted += count;
    } else {
      c.ins += count;
      p += count;
      inserted += count;
    }
  }

  // The hunks: change runs at most 2 * CONTEXT kept lines apart share one.
  const hunks = [];
  for (let i = 0; i < changes.length; i++) {
    const c = changes[i];
    const h = hunks[hunks.length - 1];
    const prev = h !== undefined ? h[h.length - 1] : undefined;
    if (prev !== undefined && c.o - (prev.o + prev.dels) <= 2 * CONTEXT) h.push(c);
    else hunks.push([c]);
  }
  const out = [`${FORMAT} old=${n} new=${m} hunks=${hunks.length} deleted=${deleted} inserted=${inserted}\n`];
  for (let hi = 0; hi < hunks.length; hi++) {
    const h = hunks[hi];
    const first = h[0];
    const last = h[h.length - 1];
    const oldStart = Math.max(0, first.o - CONTEXT);
    const newStart = first.p - (first.o - oldStart);
    const after = Math.min(CONTEXT, n - (last.o + last.dels));
    const oldEnd = last.o + last.dels + after;
    const newEnd = last.p + last.ins + after;
    out.push(`@ ${oldStart + 1} ${oldEnd - oldStart} ${newStart + 1} ${newEnd - newStart}\n`);
    let at = oldStart;
    for (let ci = 0; ci < h.length; ci++) {
      const c = h[ci];
      for (; at < c.o; at++) out.push(written('=', a[at]));
      for (let j = 0; j < c.dels; j++) out.push(written('-', a[c.o + j]));
      for (let j = 0; j < c.ins; j++) out.push(written('+', b[c.p + j]));
      at = c.o + c.dels;
    }
    for (; at < oldEnd; at++) out.push(written('=', a[at]));
  }
  return out.join('');
}

/** makefun-diff 1.0.0's answer for one case's input. */
export function run(input) {
  return diffPatch(input);
}
