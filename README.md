# The Hamiltonicity threshold of G(n, p) in Lean 4

Author and maintainer: **Juan Pablo Traverso Gianini**. Licence: Apache-2.0 (see `LICENSE`).

A Lean 4 / Mathlib formalization of the sharp Hamiltonicity threshold of the binomial random graph,
due to J. Komlós and E. Szemerédi, *Limit distribution for the existence of Hamiltonian cycles in
a random graph*, Discrete Math. 43 (1983) 55–63
([doi:10.1016/0012-365X(83)90021-3](https://doi.org/10.1016/0012-365X(83)90021-3)), and
independently to B. Bollobás (1984).

| Lean (namespace `KomlosSzemerediThreshold`) | Statement (ω(n) → ∞) |
|---|---|
| `isHamiltonian_of_log_add_loglog_add` | `G(n, (log n + log log n + ω(n))/n)` is Hamiltonian with probability tending to `1` (edge probability clipped above at `1`). |
| `not_isHamiltonian_of_log_add_loglog_sub` | `G(n, (log n + log log n − ω(n))/n)` is Hamiltonian with probability tending to `0` (edge probability clipped below at `0`). |
| `isHamiltonian_binomialRandom`, `not_isHamiltonian_binomialRandom` | The same two statements for Mathlib's `SimpleGraph.binomialRandom (Fin n) p`, with the edge probability projected to `[0, 1]`. |

## Model

`G(n, p)` is the finite product probability space of the registered entry
[Hamiltonicity and connectivity thresholds of the random graph G(n, p)](https://palomar-registry.org/entry.html?id=PALOMAR-2026-10-28-000021&version=1):
one independent `Bernoulli(p)` coin for each unordered pair of distinct vertices of `Fin n`. The
definitions in `KomlosChallenge.lean` are copied verbatim from that entry. The library proves that
this model gives every property the same probability as Mathlib's `binomialRandom`
(`RandomGraphLib.gnpProb_eq_binomialRandom`), which yields the last two statements.

## The proof

Both sides are proved in
[`jtraverso/random-graph-lib`](https://github.com/jtraverso/random-graph-lib) @ `86e5575`
(`RandomGraphLib/KomlosSzemeredi/`), pinned as a dependency.

- **Lower side** (`Lower.lean`): a vertex of degree one lies on no Hamiltonian cycle; the second
  moment method on ordered pairs `(v, w)` with `w` the only neighbour of `v`.
- **Upper side**: Krivelevich's booster argument
  ([arXiv:1507.00205](https://arxiv.org/abs/1507.00205)), with these changes.
  - **Sparse expander** (`Sample.lean`, `Expand.lean`): every vertex keeps `min(deg v, D)` of its
    neighbours, `D = ⌊log n / 1000⌋`; an independent auxiliary sample `G ∩ G(n, 1/4000)` makes all
    sets of size at least `n^{1 − 1/96000}` expand. If `G` has minimum degree two, its small
    vertices (degree below `D`) are pairwise at distance at least five and on no cycle of length
    three or four, and its small vertex sets are sparse, this subgraph is a connected
    `(n/4, 2)`-expander with at most `e(A) + nD` edges.
  - **Probabilities** (`Small.lean`, `Far.lean`, `Dense.lean`): binomial tails and independence of
    events on disjoint sets of pairs (the lemma `MoserTardos.pProb_forall_of_disjoint` of the
    registered entry [`jtraverso/moser-tardos`](https://github.com/jtraverso/moser-tardos), copied
    unchanged in `Indep.lean`).
  - **Union bound** (`SparseUnion.lean`): if `G` is not Hamiltonian but contains such a sparse
    expander, adding at most `n` edges of `G` gives a sparse expander all of whose
    `≥ (n/4 + 1)²/2` boosters are absent from `G`; summing over sparse expanders gives
    `κ^{-M} e^{κ p N} (1 − p)^{n²/32} → 0`.
  - **Asymptotics** (`Bound.lean`, `Estimates.lean`, `Upper.lean`): every error term is bounded by
    an explicit function of `log n` and `ω` that tends to `0`; `ω` is first replaced by
    `min(ω, log log n)`, using monotonicity of Hamiltonicity.

The library reuses its rotations (Pósa's lemma), booster counting and booster closure from the
registered entry above.

## Files

- [`KomlosChallenge.lean`](KomlosChallenge.lean): the definitions and the four statements; it
  imports only Mathlib.
- [`KomlosSolution.lean`](KomlosSolution.lean): the same definitions and the proofs from the library.
- [`comparator.json`](comparator.json), [`formalization.yaml`](formalization.yaml),
  [`MATHLIB_DEFINITIONS.md`](MATHLIB_DEFINITIONS.md).

## Not included

The limit distribution `P(Hamiltonian) → exp(−exp(−c))` when `ω(n) → c`, the hitting time
version and the random graph process.

## Checks

Lean `v4.35.0-rc3`, Mathlib `c55e6e786f49471c72fbddbec5415808896aec1e`:

```
lake exe cache get
lake build
```

No `sorry`; `#print axioms` gives only `propext`, `Classical.choice` and `Quot.sound` for the four
theorems; the elaborated statements and definitions of `KomlosChallenge.lean` and
`KomlosSolution.lean` are identical (`pp.all`).

The Lean development is AI-written under the author's direction (see `formalization.yaml`).
