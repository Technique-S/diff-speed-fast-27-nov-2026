// Fast, byte-identical drop-in for makefun-diff 1.0.0.
// Same rule, same tie-breaks as the reference, but the Myers frontier and the
// edit-script component chain are flat typed arrays and lines are interned to
// integers, so the hot loop allocates nothing.
const FORMAT = 'makefun-diff/1';
const CONTEXT = 3;

function tokenize(text) {
  const parts = text.split('\n');
  const lines = [];
  const last = parts.length - 1;
  for (let i = 0; i < last; i++) lines.push(parts[i] + '\n');
  if (parts[last] !== '') lines.push(parts[last]);
  return lines;
}

// Kinds: 0 = keep, 1 = delete, 2 = insert. Flat linked list of run components.
export function run(input) {
  if (input === null || typeof input !== 'object' || typeof input.old !== 'string' || typeof input.new !== 'string') {
    throw new TypeError('makefun-diff: the input is { old, new }, two strings');
  }
  const aLines = tokenize(input.old);
  const bLines = tokenize(input.new);
  const n = aLines.length;
  const m = bLines.length;

  // Intern lines to integers so the search compares ints, not strings.
  const ids = new Map();
  let nextId = 1;
  const a = new Int32Array(n);
  for (let i = 0; i < n; i++) {
    const s = aLines[i];
    let id = ids.get(s);
    if (id === undefined) { id = nextId++; ids.set(s, id); }
    a[i] = id;
  }
  const b = new Int32Array(m);
  for (let i = 0; i < m; i++) {
    const s = bLines[i];
    let id = ids.get(s);
    if (id === undefined) { id = nextId++; ids.set(s, id); }
    b[i] = id;
  }

  let prefix = 0;
  while (prefix < n && prefix < m && a[prefix] === b[prefix]) prefix++;
  let suffix = 0;
  while (suffix < n - prefix && suffix < m - prefix && a[n - 1 - suffix] === b[m - 1 - suffix]) suffix++;

  // Component chain storage (growable typed arrays).
  let cap = 1024;
  let ck = new Int32Array(cap), cc = new Int32Array(cap), cp = new Int32Array(cap);
  let cn = 0;
  function grow() {
    const k2 = new Int32Array(cap * 2), c2 = new Int32Array(cap * 2), p2 = new Int32Array(cap * 2);
    k2.set(ck); c2.set(cc); p2.set(cp);
    ck = k2; cc = c2; cp = p2; cap *= 2;
  }
  function node(kind, count, prev) {
    if (cn === cap) grow();
    ck[cn] = kind; cc[cn] = count; cp[cn] = prev;
    return cn++;
  }

  const maxEdit = (n - prefix - suffix) + (m - prefix - suffix);
  const offset = maxEdit + 1;
  const size = 2 * maxEdit + 3;
  const bpOld = new Int32Array(size);
  const bpNode = new Int32Array(size).fill(-1);

  const nA = n - prefix - suffix;
  const nB = m - prefix - suffix;

  // extractCommon positioned on diagonal diag from (oldPos, node).
  // Returns packed result via module-scope-like closure vars.
  let eOld = 0, eNode = 0, eNew = 0;
  function extract(oldPos, node, diag) {
    let newPos = oldPos - diag;
    let common = 0;
    while (newPos + 1 < nB && oldPos + 1 < nA && a[prefix + oldPos + 1] === b[prefix + newPos + 1]) {
      newPos++; oldPos++; common++;
    }
    // KEEP component only when common > 0 (matches reference).
    if (common > 0) { const prev = node === -2 ? -1 : node; node = mk(0, common, prev); }
    eOld = oldPos; eNode = node; eNew = newPos;
  }
  function mk(kind, count, prev) { return node(kind, count, prev); }

  // initial path at diagonal 0: oldPos -1, no component (-2 = defined path, empty chain)
  bpOld[offset] = -1; bpNode[offset] = -2;
  extract(-1, -2, 0);
  bpOld[offset] = eOld; bpNode[offset] = eNode;
  let finalNode = -1, finalOld = eOld, finalNew = eNew, done = false;
  if (eOld + 1 >= nA && eNew + 1 >= nB) { finalNode = eNode; done = true; }

  let addNode = -1;
  if (!done) {
    for (let d = 1; d <= maxEdit; d++) {
      for (let k = -d; k <= d; k += 2) {
        const rmIdx = offset + k - 1;
        const addIdx = offset + k + 1;
        const removeNode = bpNode[rmIdx];
        addNode = bpNode[addIdx];
        if (removeNode !== -1) bpNode[rmIdx] = -1;
        const canRemove = removeNode !== -1 && bpOld[rmIdx] + 1 < nA;
        const canAdd = addNode !== -1 && bpOld[addIdx] - k < nB;
        if (!canRemove && !canAdd) { bpNode[offset + k] = -1; continue; }
        const byDel = canRemove ? bpOld[rmIdx] + 1 : -2;
        const byIns = canAdd ? bpOld[addIdx] : -2;
        let oldPos, nd;
        const rlast = removeNode === -2 ? -1 : removeNode;
        const alast = addNode === -2 ? -1 : addNode;
        if (byDel >= byIns) {
          const rp = bpOld[rmIdx];
          oldPos = rp + 1;
          if (rlast !== -1 && ck[rlast] === 1) nd = node(1, cc[rlast] + 1, cp[rlast]);
          else nd = node(1, 1, rlast);
        } else {
          oldPos = bpOld[addIdx];
          if (alast !== -1 && ck[alast] === 2) nd = node(2, cc[alast] + 1, cp[alast]);
          else nd = node(2, 1, alast);
        }
        extract(oldPos, nd, k);
        if (eOld + 1 >= nA && eNew + 1 >= nB) { finalNode = eNode; done = true; break; }
        bpOld[offset + k] = eOld; bpNode[offset + k] = eNode;
      }
      if (done) break;
    }
  }
  if (!done) throw new Error('makefun-diff: search ended without reaching both ends');

  // Collect runs from the component chain, reverse into order.
  const rev = [];
  for (let c = finalNode; c !== -1 && c !== -2; c = cp[c]) rev.push(ck[c], cc[c]);
  const runs = [];
  if (prefix > 0) runs.push(0, prefix);
  for (let i = rev.length - 2; i >= 0; i -= 2) runs.push(rev[i], rev[i + 1]);
  if (suffix > 0) runs.push(0, suffix);

  // Build change runs.
  const changes = [];
  let o = 0, p = 0, deleted = 0, inserted = 0;
  for (let i = 0; i < runs.length; i += 2) {
    const kind = runs[i], count = runs[i + 1];
    if (kind === 0) { o += count; p += count; continue; }
    let c = changes.length ? changes[changes.length - 1] : null;
    if (c === null || c.o + c.dels !== o || c.p + c.ins !== p) {
      c = { o, p, dels: 0, ins: 0 }; changes.push(c);
    }
    if (kind === 1) { c.dels += count; o += count; deleted += count; }
    else { c.ins += count; p += count; inserted += count; }
  }
  // Hunks.
  const hunks = [];
  for (const c of changes) {
    const h = hunks.length ? hunks[hunks.length - 1] : null;
    const prev = h && h.length ? h[h.length - 1] : null;
    if (prev !== undefined && prev !== null && c.o - (prev.o + prev.dels) <= 2 * CONTEXT) h.push(c);
    else hunks.push([c]);
  }
  const out = [`${FORMAT} old=${n} new=${m} hunks=${hunks.length} deleted=${deleted} inserted=${inserted}\n`];
  for (const h of hunks) {
    const first = h[0], last = h[h.length - 1];
    const oldStart = Math.max(0, first.o - CONTEXT);
    const newStart = first.p - (first.o - oldStart);
    const after = Math.min(CONTEXT, n - (last.o + last.dels));
    const oldEnd = last.o + last.dels + after;
    const newEnd = last.p + last.ins + after;
    out.push(`@ ${oldStart + 1} ${oldEnd - oldStart} ${newStart + 1} ${newEnd - newStart}\n`);
    let at = oldStart;
    for (const c of h) {
      for (; at < c.o; at++) out.push(written('=', aLines[at]));
      for (let i = 0; i < c.dels; i++) out.push(written('-', aLines[c.o + i]));
      for (let i = 0; i < c.ins; i++) out.push(written('+', bLines[c.p + i]));
      at = c.o + c.dels;
    }
    for (; at < oldEnd; at++) out.push(written('=', aLines[at]));
  }
  return out.join('');
}

function written(op, line) {
  return line.endsWith('\n') ? op + line : op + line + '\n%\n';
}
