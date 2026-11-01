/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import Mathlib

/-!
# The Hamiltonicity threshold of `G(n, p)` (Komlós–Szemerédi)

Statements in the namespace `KomlosSzemerediThreshold`. J. Komlós and E. Szemerédi, *Limit
distribution for the existence of Hamiltonian cycles in a random graph*, Discrete Math. 43 (1983)
55–63: for `ω(n) → ∞`,

* `isHamiltonian_of_log_add_loglog_add`: `G(n, (log n + log log n + ω(n))/n)` is Hamiltonian with
  probability tending to `1`;
* `not_isHamiltonian_of_log_add_loglog_sub`: `G(n, (log n + log log n - ω(n))/n)` is Hamiltonian
  with probability tending to `0`;
* `isHamiltonian_binomialRandom`, `not_isHamiltonian_binomialRandom`: the same two statements for
  Mathlib's binomial random graph `SimpleGraph.binomialRandom (Fin n) p`.

`G(n, p)` is modelled, as in the registered entry *Hamiltonicity and connectivity thresholds of
the random graph G(n, p)* (PALOMAR-2026-10-28-000021), as a finite product probability space with
one independent `Bernoulli(p)` coin for each unordered pair of distinct vertices of `Fin n`; the
definitions below are copied verbatim from that entry. Edge probabilities outside `[0, 1]` are
clipped. The Mathlib definitions used are reproduced in `MATHLIB_DEFINITIONS.md`.
-/

@[expose] public section

namespace KomlosSzemerediThreshold

section ProductProbability

variable {ι α : Type*} [Fintype ι] [DecidableEq ι] [Fintype α]

/-- The product weight of an outcome. -/
def pw (P : ι → α → ℝ) (ω : ι → α) : ℝ := ∏ i, P i (ω i)

/-- Expectation in the product space. -/
def pE (P : ι → α → ℝ) (f : (ι → α) → ℝ) : ℝ := ∑ ω, pw P ω * f ω

open Classical in
/-- Probability of an event in the product space. -/
noncomputable def pProb (P : ι → α → ℝ) (S : (ι → α) → Prop) : ℝ :=
  pE P (fun ω => if S ω then 1 else 0)

end ProductProbability

/-- The potential edges of a graph on `Fin n`. -/
abbrev Pairs (n : ℕ) := {e : Sym2 (Fin n) // ¬ e.IsDiag}

/-- Independent `Bernoulli(p)` coins, one per pair. -/
noncomputable def coin (p : ℝ) (n : ℕ) : Pairs n → Bool → ℝ := fun _ b => if b then p else 1 - p

/-- The graph whose edges are the pairs whose coin came up `true`. -/
def graphOf {n : ℕ} (ω : Pairs n → Bool) : SimpleGraph (Fin n) :=
  SimpleGraph.fromEdgeSet {e | ∃ h : ¬ e.IsDiag, ω ⟨e, h⟩ = true}

/-- `P(G(n, p) has property Q)`. -/
noncomputable def gnpProb (n : ℕ) (p : ℝ) (Q : SimpleGraph (Fin n) → Prop) : ℝ :=
  pProb (coin p n) (fun ω => Q (graphOf ω))

/-- **Komlós–Szemerédi (1983), upper side.** If `ω(n) → ∞`, then
`G(n, (log n + log log n + ω(n)) / n)` (edge probability clipped above at `1`) is Hamiltonian
with probability tending to `1`. -/
theorem isHamiltonian_of_log_add_loglog_add (ω : ℕ → ℝ)
    (hω : Filter.Tendsto ω Filter.atTop Filter.atTop) :
    Filter.Tendsto (fun n : ℕ => gnpProb n (min 1 ((Real.log n + Real.log (Real.log n) + ω n) / n))
      (fun G => G.IsHamiltonian)) Filter.atTop (nhds 1) := by
  sorry

/-- **Komlós–Szemerédi (1983), lower side.** If `ω(n) → ∞`, then
`G(n, (log n + log log n - ω(n)) / n)` (edge probability clipped below at `0`) is Hamiltonian
with probability tending to `0`. -/
theorem not_isHamiltonian_of_log_add_loglog_sub (ω : ℕ → ℝ)
    (hω : Filter.Tendsto ω Filter.atTop Filter.atTop) :
    Filter.Tendsto (fun n : ℕ => gnpProb n (max 0 ((Real.log n + Real.log (Real.log n) - ω n) / n))
      (fun G => G.IsHamiltonian)) Filter.atTop (nhds 0) := by
  sorry

/-- **Upper side, for Mathlib's `binomialRandom`.** The edge probability is projected to
`[0, 1]`. -/
theorem isHamiltonian_binomialRandom (ω : ℕ → ℝ)
    (hω : Filter.Tendsto ω Filter.atTop Filter.atTop) :
    Filter.Tendsto (fun n : ℕ => (SimpleGraph.binomialRandom (Fin n)
      (Set.projIcc 0 1 zero_le_one ((Real.log n + Real.log (Real.log n) + ω n) / n))).real
        {G | G.IsHamiltonian}) Filter.atTop (nhds 1) := by
  sorry

/-- **Lower side, for Mathlib's `binomialRandom`.** The edge probability is projected to
`[0, 1]`. -/
theorem not_isHamiltonian_binomialRandom (ω : ℕ → ℝ)
    (hω : Filter.Tendsto ω Filter.atTop Filter.atTop) :
    Filter.Tendsto (fun n : ℕ => (SimpleGraph.binomialRandom (Fin n)
      (Set.projIcc 0 1 zero_le_one ((Real.log n + Real.log (Real.log n) - ω n) / n))).real
        {G | G.IsHamiltonian}) Filter.atTop (nhds 0) := by
  sorry

end KomlosSzemerediThreshold
