// Faster drop-in for makefun-diff 1.0.0: returns exactly the same patch string
// for every input { old, new }, with the search rebuilt for speed.
//
// Format recap (identical to makefun-diff 1.0.0):
// - A text is cut into lines after every "\n" (a "\r" belongs to its line); a
//   trailing line without "\n" is still a line, and lines compare code unit for
//   code unit, newline included.
// - The edit script keeps the common line prefix, then the common line suffix
//   of the remainder; between them it is the path found by Myers's greedy
//   search that, per diagonal, keeps the furthest reach into the old text and
//   prefers the deletion on a tie, never stepping past either text's end and
//   pruning no edge diagonal.
// - The patch is a header line, then hunks with up to 3 kept lines of context
//   around each change run (runs at most 6 kept lines apart share a hunk);
//   inside a run, deletions are listed before insertions; a line that ends its
//   text without a newline is written with one and followed by a "%" line.
//
// How this version is faster than the reference, without changing one byte:
// - Lines are interned to integer ids once, so every equality test in the
//   search is an integer compare on typed arrays instead of a string compare.
// - The greedy search keeps, per edit count d, only the furthest old position
//   reached on each diagonal, in a flat Int32Array snapshot — no path objects,
//   no linked lists, no per-step allocation. The winning script is recovered
//   afterwards by walking the snapshots backwards and re-applying the same
//   candidate rule (same validity tests, same deletion-on-a-tie choice), so
//   the script — and therefore the patch — is the reference's own.
// - Pure insertion / pure deletion middles skip the search entirely, and the
//   output builder special-cases the only line that can lack a newline (a
//   text's last one) instead of testing every line it writes.

const FORMAT = 'makefun-diff/1';
const CONTEXT = 3;
const KEEP = 0;
const DELETE = 1;
const INSERT = 2;
const OPCHAR = ['=', '-', '+'];

/**
 * A text's lines, each keeping its "\n" (the last one without, when absent).
 * Returns the split parts reused in place plus the line count: every part but
 * a bare final one gains its "\n"; a trailing empty part is not a line.
 */
function tokenize(text) {
  const parts = text.split('\n');
  const bare = parts[parts.length - 1] !== '';
  const count = bare ? parts.length : parts.length - 1;
  const withNl = bare ? count - 1 : count;
  for (let i = 0; i < withNl; i++) parts[i] += '\n';
  return { lines: parts, count };
}

/**
 * The middle edit script (after prefix/suffix trim) as maximal runs of
 * { kind, count } in reverse order, recovered from per-d furthest-reach
 * snapshots. A and B are the interned line ids of the two middles.
 */
function middleRuns(A, B) {
  const n = A.length;
  const m = B.length;
  if (n === 0 && m === 0) return [];
  if (n === 0) return [{ kind: INSERT, count: m }];
  if (m === 0) return [{ kind: DELETE, count: n }];

  // Forward greedy search. snaps[d] holds, for each diagonal k = -d, -d+2,
  // ..., d (slot (k + d) / 2), the furthest old position X reached on k with
  // d edits, after its run of equal lines; -1 marks a diagonal no path reaches.
  const snaps = [];
  let first = 0;
  while (first < n && first < m && A[first] === B[first]) first++;
  snaps.push(Int32Array.of(first));
  let foundD = -1;
  let foundK = 0;
  let foundX = first;
  if (first >= n && first >= m) {
    foundD = 0;
  } else {
    for (let d = 1; foundD < 0; d++) {
      const prev = snaps[d - 1];
      const cur = new Int32Array(d + 1);
      for (let slot = 0; slot <= d; slot++) {
        const k = -d + 2 * slot;
        // Deletion candidate: from diagonal k - 1 (slot - 1 of prev), one old
        // line further, valid while an old line remains unconsumed.
        const hasDel = slot > 0 && prev[slot - 1] >= 0;
        const xDel = hasDel ? prev[slot - 1] : 0;
        const canDel = hasDel && xDel < n;
        // Insertion candidate: from diagonal k + 1 (slot of prev), valid
        // while a new line remains unconsumed.
        const hasIns = slot < d && prev[slot] >= 0;
        const xIns = hasIns ? prev[slot] : 0;
        const canIns = hasIns && xIns - (k + 1) < m;
        if (!canDel && !canIns) {
          cur[slot] = -1;
          continue;
        }
        // Furthest into the old text wins; the deletion wins a tie. Compared
        // as the post-step old positions: deletion reaches xDel, insertion
        // stays at xIns - 1 in the reference's last-consumed indexing, which
        // is xDel + 1 >= xIns in the consumed-count indexing used here.
        let x = canDel && (!canIns || xDel + 1 >= xIns) ? xDel + 1 : xIns;
        let y = x - k;
        while (x < n && y < m && A[x] === B[y]) {
          x++;
          y++;
        }
        cur[slot] = x;
        if (x >= n && y >= m) {
          foundD = d;
          foundK = k;
          foundX = x;
          break;
        }
      }
      snaps.push(cur);
    }
  }

  // Walk the snapshots backwards from the winning point, re-applying the
  // forward candidate rule at each level to learn which step was taken, and
  // coalesce the steps into maximal runs (built in reverse order).
  const rev = [];
  const pushRev = (kind, count) => {
    if (count <= 0) return;
    const last = rev[rev.length - 1];
    if (last !== undefined && last.kind === kind) last.count += count;
    else rev.push({ kind, count });
  };
  let x = foundX;
  let k = foundK;
  for (let d = foundD; d >= 1; d--) {
    const prev = snaps[d - 1];
    const slot = (k + d) >> 1;
    const hasDel = slot > 0 && prev[slot - 1] >= 0;
    const xDel = hasDel ? prev[slot - 1] : 0;
    const canDel = hasDel && xDel < n;
    const hasIns = slot < d && prev[slot] >= 0;
    const xIns = hasIns ? prev[slot] : 0;
    const canIns = hasIns && xIns - (k + 1) < m;
    const byDeletion = canDel && (!canIns || xDel + 1 >= xIns);
    let x0;
    if (byDeletion) {
      x0 = xDel + 1;
      pushRev(KEEP, x - x0);
      pushRev(DELETE, 1);
      x = xDel;
      k -= 1;
    } else {
      x0 = xIns;
      pushRev(KEEP, x - x0);
      pushRev(INSERT, 1);
      x = xIns;
      k += 1;
    }
  }
  pushRev(KEEP, x); // the d = 0 run of equal lines
  return rev;
}

/** makefun-diff 1.0.0's patch of input.old into input.new. */
export function run(input) {
  if (input === null || typeof input !== 'object' || typeof input.old !== 'string' || typeof input.new !== 'string') {
    throw new TypeError('makefun-diff: the input is { old, new }, two strings');
  }
  const ta = tokenize(input.old);
  const tb = tokenize(input.new);
  const a = ta.lines;
  const b = tb.lines;
  const n = ta.count;
  const m = tb.count;
  const aBare = n > 0 && !a[n - 1].endsWith('\n');
  const bBare = m > 0 && !b[m - 1].endsWith('\n');

  // Intern every line to an integer id, so the search compares integers.
  const intern = new Map();
  let nextId = 0;
  const A = new Int32Array(n);
  for (let i = 0; i < n; i++) {
    const line = a[i];
    let id = intern.get(line);
    if (id === undefined) {
      id = nextId++;
      intern.set(line, id);
    }
    A[i] = id;
  }
  const B = new Int32Array(m);
  for (let i = 0; i < m; i++) {
    const line = b[i];
    let id = intern.get(line);
    if (id === undefined) {
      id = nextId++;
      intern.set(line, id);
    }
    B[i] = id;
  }

  // The common prefix, then the common suffix of what is left.
  let prefix = 0;
  while (prefix < n && prefix < m && A[prefix] === B[prefix]) prefix++;
  let suffix = 0;
  while (suffix < n - prefix && suffix < m - prefix && A[n - 1 - suffix] === B[m - 1 - suffix]) suffix++;

  const rev = middleRuns(A.subarray(prefix, n - suffix), B.subarray(prefix, m - suffix));

  // Change runs: stretches of deletions/insertions between kept lines, walked
  // in script order (the prefix, then the middle runs in reverse-built order
  // from last to first, then the suffix).
  let o = 0;
  let p = 0;
  let deleted = 0;
  let inserted = 0;
  const changeO = [];
  const changeP = [];
  const changeD = [];
  const changeI = [];
  let cur = -1; // index of the open change run, -1 while on kept lines
  const applyRun = (kind, count) => {
    if (kind === KEEP) {
      o += count;
      p += count;
      cur = -1;
      return;
    }
    if (cur < 0) {
      cur = changeO.length;
      changeO.push(o);
      changeP.push(p);
      changeD.push(0);
      changeI.push(0);
    }
    if (kind === DELETE) {
      changeD[cur] += count;
      o += count;
      deleted += count;
    } else {
      changeI[cur] += count;
      p += count;
      inserted += count;
    }
  };
  if (prefix > 0) applyRun(KEEP, prefix);
  for (let i = rev.length - 1; i >= 0; i--) applyRun(rev[i].kind, rev[i].count);
  if (suffix > 0) applyRun(KEEP, suffix);

  // Hunks: change runs at most 2 * CONTEXT kept lines apart share one.
  const hunkFrom = [];
  const hunkTo = []; // exclusive change index
  for (let i = 0; i < changeO.length; i++) {
    const lastH = hunkFrom.length - 1;
    if (lastH >= 0) {
      const prevIdx = hunkTo[lastH] - 1;
      if (changeO[i] - (changeO[prevIdx] + changeD[prevIdx]) <= 2 * CONTEXT) {
        hunkTo[lastH] = i + 1;
        continue;
      }
    }
    hunkFrom.push(i);
    hunkTo.push(i + 1);
  }

  const out = [`${FORMAT} old=${n} new=${m} hunks=${hunkFrom.length} deleted=${deleted} inserted=${inserted}\n`];
  for (let h = 0; h < hunkFrom.length; h++) {
    const fi = hunkFrom[h];
    const li = hunkTo[h] - 1;
    const oldStart = Math.max(0, changeO[fi] - CONTEXT);
    const newStart = changeP[fi] - (changeO[fi] - oldStart);
    const after = Math.min(CONTEXT, n - (changeO[li] + changeD[li]));
    const oldEnd = changeO[li] + changeD[li] + after;
    const newEnd = changeP[li] + changeI[li] + after;
    out.push(`@ ${oldStart + 1} ${oldEnd - oldStart} ${newStart + 1} ${newEnd - newStart}\n`);
    let at = oldStart;
    for (let ci = fi; ci <= li; ci++) {
      const co = changeO[ci];
      const cp = changeP[ci];
      for (; at < co; at++) out.push(at === n - 1 && aBare ? `=${a[at]}\n%\n` : `=${a[at]}`);
      const cd = changeD[ci];
      for (let i = 0; i < cd; i++) {
        const idx = co + i;
        out.push(idx === n - 1 && aBare ? `-${a[idx]}\n%\n` : `-${a[idx]}`);
      }
      const cins = changeI[ci];
      for (let i = 0; i < cins; i++) {
        const idx = cp + i;
        out.push(idx === m - 1 && bBare ? `+${b[idx]}\n%\n` : `+${b[idx]}`);
      }
      at = co + cd;
    }
    for (; at < oldEnd; at++) out.push(at === n - 1 && aBare ? `=${a[at]}\n%\n` : `=${a[at]}`);
  }
  return out.join('');
}
