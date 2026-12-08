// SPDX-License-Identifier: MIT
import assert from "node:assert/strict";

// Bit 0 is the centre; each arm occupies the next four consecutive positions.
const bit = (i) => 1 << i;
const vertex = (arm, level) => bit(1 + 4 * arm + level);
const pop = (mask) => {
  let n = 0;
  while (mask) {
    mask &= mask - 1;
    n++;
  }
  return n;
};
const intersects = (a, b) => (a & b) !== 0;
const intersecting = (items) =>
  items.every((a, i) => items.slice(i + 1).every((b) => intersects(a, b)));

function spider(m) {
  const size = 1 + 4 * m;
  const all = bit(size) - 1;
  const neighbors = Array(size).fill(0);
  const connect = (a, b) => {
    neighbors[a] |= bit(b);
    neighbors[b] |= bit(a);
  };
  for (let i = 0; i < m; i++) {
    const a = 1 + 4 * i;
    connect(0, a);
    connect(a, a + 1);
    connect(a + 1, a + 2);
    connect(a + 2, a + 3);
  }
  const ranks = Array.from({ length: 1 + size }, () => []);
  const independent = (mask) =>
    neighbors.every((adj, i) => !(mask & bit(i)) || !(mask & adj));
  let minimumMaximal = size;
  function enumerate(i, mask, covered, rank) {
    if (i === size) {
      ranks[rank].push(mask);
      if (covered === all) minimumMaximal = Math.min(minimumMaximal, rank);
      return;
    }
    const here = bit(i);
    enumerate(i + 1, mask, covered, rank);
    if (!(covered & here))
      enumerate(i + 1, mask | here, covered | here | neighbors[i], rank + 1);
  }
  enumerate(0, 0, 0, 0);
  assert.equal(minimumMaximal, m + 1, "minimum maximal independent set");
  return { ranks, independent, size };
}

function endpoints(m, rooted) {
  let mask = 0;
  for (let i = 0; i < m; i++)
    mask |= vertex(i, rooted ? 1 : 0) | vertex(i, 3);
  return mask;
}

function profile(m, projected, rooted) {
  let singles = 0, doubles = 0;
  for (let i = 0; i < m; i++) {
    const p = vertex(i, rooted ? 1 : 0) | vertex(i, 3);
    const count = pop(p & projected);
    if (count === 1) singles++;
    if (count === 2) doubles++;
  }
  return { singles, doubles };
}

// Evaluate ordinary polynomial coefficients by repeated multiplication by 1+w*x.
function coefficient(empty, single, rooted, degree) {
  if (degree < 0) return 0;
  const poly = Array(degree + 1).fill(0);
  poly[0] = 1;
  for (let i = 0; i < empty + (rooted ? 0 : single); i++) {
    const w = rooted || i >= empty ? 1 : 2;
    for (let j = degree; j > 0; j--) poly[j] += w * poly[j - 1];
  }
  return poly[degree];
}

function countFibers(m, ranks) {
  let fibers = 0;
  for (const rooted of [false, true]) {
    const mask = endpoints(m, rooted);
    for (const [rank, sets] of ranks.entries()) {
      const byProjection = new Map();
      for (const set of sets) {
        if (Boolean(set & 1) !== rooted) continue;
        const proj = set & mask;
        byProjection.set(proj, 1 + (byProjection.get(proj) ?? 0));
      }
      let expectedLeafStar = 0;
      // Iterate every subset of the endpoint mask, including absent fibers.
      for (let projected = mask;; projected = (projected - 1) & mask) {
        const { singles, doubles } = profile(m, projected, rooted);
        const expected = coefficient(
          m - singles - doubles, singles, rooted, rank - Number(rooted) - doubles * 2 - singles,
        );
        assert.equal(byProjection.get(projected) ?? 0, expected,
          'fiber m=' + m + ', r=' + rank + ', rooted=' + rooted + ', projected=' + projected);
        if (projected & vertex(0, 3)) expectedLeafStar += expected;
        fibers++;
        if (projected === 0) break;
      }
      assert.equal(sets.filter((set) => Boolean(set & 1) === rooted && (set & vertex(0, 3))).length,
        expectedLeafStar, "fixed leaf star from exact fibers");
    }
  }
  return fibers;
}

// Exact maximum clique via greedy coloring branch-and-bound of the remaining vertices.
function maxClique(items) {
  const bitset = items.map((_, i) => 1n << BigInt(i));
  const index = new Map(bitset.map((b, i) => [b, i]));
  const adj = items.map((a, i) => items.reduce(
    (row, b, j) => i !== j && intersects(a, b) ? row | bitset[j] : row, 0n,
  ));
  let best = 0;
  function expand(total, mask) {
    if (mask === 0n) {
      best = Math.max(best, total);
      return;
    }
    const order = [], color = [];
    let left = mask, level = 0;
    while (left) {
      level++;
      let same = left;
      while (same) {
        const b = same & -same, i = index.get(b);
        order.push(i);
        color.push(level);
        left &= ~b;
        same &= ~(b | adj[i]);
      }
    }
    for (let k = order.length - 1; k >= 0; k--) {
      if (total + color[k] <= best) return;
      const i = order[k];
      expand(total + 1, mask & adj[i]);
      mask &= ~bitset[i];
    }
  }
  expand(0, (1n << BigInt(items.length)) - 1n);
  return best;
}

function checkTemplates() {
  let layers = 0, comparisons = 0;
  for (let m = 1; m <= 12; m++) {
    for (let k = 1; 2 * k <= m + 1; k++) {
      for (let d = 0; 2 * d <= k; d++) {
        const s = k - 2 * d, t = d + s;
        const items = [];
        for (let sign = 0; sign < 2; sign++) {
          for (let i = 0; i < m; i++) {
            let item = 0;
            if (d === 0) {
              for (let j = 0; j < k; j++) item |= bit((i + sign * m + j) % (2 * m));
            } else {
              for (let j = 0; j < t; j++) {
                const p = (i + j) % m;
                if (sign === 0 ? j < d : j >= s) item |= bit(p) | bit(m + p);
                else item |= bit(sign * m + p);
              }
            }
            assert.equal(pop(item), k);
            assert.equal(pop((item & (bit(m) - 1)) & (item >>> m)), d);
            items.push(item);
          }
        }
        if (d > 0) {
          for (let i = 0; i < m; i++) {
            for (let j = 0; j < m; j++) {
              const u = (j - i + m) % m;
              assert.equal(intersects(items[i], items[m + j]), u < d || u > m - t,
                "paired-circle mixed-start differences");
              comparisons++;
            }
          }
        }
        // Keep duplicate template indices as distinct vertices when s = 0.
        assert.ok(maxClique(items) <= k, "paired-circle local bound");
        layers++;
      }
    }
  }
  return { layers, comparisons };
}

function shift(family, rewrite) {
  const seen = new Set(family);
  const next = family.map((set) => {
    const image = rewrite(set);
    return seen.has(image) ? set : image;
  });
  return { next, changed: !next.every((set, i) => set === family[i]) };
}

function checkCompression(m, rank, independent, family) {
  const root = 1;
  const expectedLength = family.length;
  const check = (sets, length) => {
    assert.equal(sets.length, length);
    assert.equal(new Set(sets).size, length, "compression stays injective");
    assert.ok(sets.every((set) => pop(set) === rank && independent(set)));
    assert.ok(intersecting(sets), "compression preserves intersection");
  };
  const moveC = (i) => (set) => set & vertex(i, 2)
    ? (set ^ vertex(i, 2)) | vertex(i, 3) : set;
  const moveB = (i) => (set) => set & vertex(i, 1)
    ? (set ^ vertex(i, 1)) | vertex(i, 0) : set;
  const moveRoot = (i) => (set) => {
    if (!(set & root) || (set & vertex(i, 3))) return set;
    if (set & vertex(i, 2)) return (set ^ root ^ vertex(i, 2)) | vertex(i, 0) | vertex(i, 3);
    return (set ^ root) | vertex(i, 3);
  };
  const rules = Array.from({ length: m }, (_, i) => i);
  let current = family;
  function stabilize(moves, incentive, length) {
    const score = () => current.reduce((sum, set) => sum + pop(set & incentive), 0);
    for (;;) {
      let any = false;
      for (const move of moves) {
        for (const i of rules) {
          const { next, changed } = shift(current, move(i));
          if (!changed) continue;
          const previous = score();
          current = next;
          check(current, length);
          assert.ok(score() > previous && score() <= rank * length, "strict bounded potential");
          any = true;
          break;
        }
        if (any) break;
      }
      if (!any) break;
    }
  }
  const leafMask = rules.reduce((mask, i) => mask | vertex(i, 3), 0);
  stabilize([moveC, moveRoot], leafMask, expectedLength);
  const rooted = current.filter((set) => set & root);
  const projectedE = rooted.map((set) => set & endpoints(m, true));
  assert.ok(projectedE.every(Boolean) && intersecting(projectedE), "rooted projections intersect");
  current = current.filter((set) => !(set & root));
  stabilize([moveC, moveB], endpoints(m, false), current.length);
  const projectedD = current.map((set) => set & endpoints(m, false));
  assert.ok(projectedD.every(Boolean) && intersecting(projectedD), "unrooted projections intersect");
}

let state = 0x6593a40f;
function nextInt(n) {
  state ^= state << 13;
  state ^= state >>> 17;
  state ^= state << 5;
  return (state >>> 0) % n;
}

let fiberChecks = 0, exactRanks = 0, compressed = 0;
for (let m = 1; m <= 5; m++) {
  const { ranks, independent, size } = spider(m);
  fiberChecks += countFibers(m, ranks);
  for (let r = 1; 2 * r <= m + 1; r++) {
    const sets = ranks[r];
    const leafStar = sets.filter((set) => set & vertex(0, 3)).length;
    for (let v = 0; v < size; v++) {
      const star = sets.filter((set) => set & bit(v));
      assert.ok(star.length <= leafStar, "leaf dominates every vertex star");
      if (r >= 2) {
        checkCompression(m, r, independent, star);
        compressed++;
      }
    }
    if (m <= 4 || r <= 2) {
      assert.equal(maxClique(sets), leafStar, "exact independent-set intersection maximum");
      exactRanks++;
    }
    if (r >= 2) {
      for (let repetition = 0; repetition < 12; repetition++) {
        const shuffled = [...sets];
        for (let j = shuffled.length - 1; j > 0; j--) {
          const i = nextInt(j + 1);
          [shuffled[i], shuffled[j]] = [shuffled[j], shuffled[i]];
        }
        const family = [];
        for (const set of shuffled) {
          if (family.every((other) => intersects(set, other))) family.push(set);
        }
        assert.ok(family.length <= leafStar, "sample greedy intersecting family");
        checkCompression(m, r, independent, family);
        compressed++;
      }
    }
  }
}
const { layers, comparisons } = checkTemplates();

const outside = [
  5445, 4778, 5290, 2858, 4906, 5418, 2890, 4938, 5450, 4786, 5298, 2866, 4914, 5426,
  2898, 4946, 5458, 4788, 2868, 4916, 5428, 4948, 5460, 5449, 5457, 5397, 4437,
];
const control = spider(3);
const controlStar = control.ranks[6].filter((set) => set & vertex(0, 3)).length;
assert.equal(new Set(outside).size, outside.length);
assert.ok(outside.every((set) => pop(set) === 6 && control.independent(set)));
assert.ok(intersecting(outside));
assert.equal(controlStar, 25);
assert.equal(outside.length, 27);
assert.ok(outside.length > controlStar);
console.log('Graph enumeration: 5 minimum maximal ranks, ' + fiberChecks + ' exact fibers, '
  + exactRanks + ' exact clique maxima, ' + compressed + ' compression controls.');
console.log('Paired circle: ' + layers + ' exact indexed-template clique checks, '
  + comparisons + ' mixed-start comparisons.');
console.log('Outside-range counterexample verified: m=3, r=6; 27 intersecting sets vs leaf star 25.');

