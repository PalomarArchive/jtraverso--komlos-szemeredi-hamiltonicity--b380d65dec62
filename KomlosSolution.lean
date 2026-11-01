/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import Mathlib
public import RandomGraphLib.KomlosSzemeredi.Upper
public import RandomGraphLib.KomlosSzemeredi.Lower
public import RandomGraphLib.Mathlib

/-!
# Proofs of the statements in `KomlosChallenge.lean`

The definitions are copied verbatim from `KomlosChallenge.lean`. The product-model statements are
the theorems `RandomGraphLib.isHamiltonian_of_log_add_loglog_add` and
`RandomGraphLib.not_isHamiltonian_of_log_add_loglog_sub` of `jtraverso/random-graph-lib`, whose
definitions (namespace `Pseudorandom.RandomGraphs`) are literally the same; the
`binomialRandom` statements follow from `RandomGraphLib.gnpProb_eq_binomialRandom`.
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
      (fun G => G.IsHamiltonian)) Filter.atTop (nhds 1) :=
  RandomGraphLib.isHamiltonian_of_log_add_loglog_add ω hω

/-- **Komlós–Szemerédi (1983), lower side.** If `ω(n) → ∞`, then
`G(n, (log n + log log n - ω(n)) / n)` (edge probability clipped below at `0`) is Hamiltonian
with probability tending to `0`. -/
theorem not_isHamiltonian_of_log_add_loglog_sub (ω : ℕ → ℝ)
    (hω : Filter.Tendsto ω Filter.atTop Filter.atTop) :
    Filter.Tendsto (fun n : ℕ => gnpProb n (max 0 ((Real.log n + Real.log (Real.log n) - ω n) / n))
      (fun G => G.IsHamiltonian)) Filter.atTop (nhds 0) :=
  RandomGraphLib.not_isHamiltonian_of_log_add_loglog_sub ω hω

/-- `1 ≤ log n` for `n ≥ 3`. -/
theorem one_le_log_of_three_le {n : ℕ} (hn : 3 ≤ n) : 1 ≤ Real.log n := by
  rw [Real.le_log_iff_exp_le (by positivity)]
  have h3 : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have := Real.exp_one_lt_d9
  linarith

/-- **Upper side, for Mathlib's `binomialRandom`.** The edge probability is projected to
`[0, 1]`. -/
theorem isHamiltonian_binomialRandom (ω : ℕ → ℝ)
    (hω : Filter.Tendsto ω Filter.atTop Filter.atTop) :
    Filter.Tendsto (fun n : ℕ => (SimpleGraph.binomialRandom (Fin n)
      (Set.projIcc 0 1 zero_le_one ((Real.log n + Real.log (Real.log n) + ω n) / n))).real
        {G | G.IsHamiltonian}) Filter.atTop (nhds 1) := by
  refine (isHamiltonian_of_log_add_loglog_add ω hω).congr' ?_
  filter_upwards [hω.eventually_ge_atTop 0, Filter.eventually_ge_atTop 3] with n hω0 hn
  have hL := one_le_log_of_three_le hn
  have hLL : 0 ≤ Real.log (Real.log n) := Real.log_nonneg hL
  have hx0 : 0 ≤ (Real.log n + Real.log (Real.log n) + ω n) / n := by positivity
  have hp : Set.projIcc 0 1 zero_le_one ((Real.log n + Real.log (Real.log n) + ω n) / n) =
      ⟨min 1 ((Real.log n + Real.log (Real.log n) + ω n) / n), le_min zero_le_one hx0,
        min_le_left _ _⟩ :=
    Subtype.ext (by rw [Set.coe_projIcc, max_eq_right (le_min zero_le_one hx0)])
  rw [hp]
  exact RandomGraphLib.gnpProb_eq_binomialRandom (le_min zero_le_one hx0) (min_le_left _ _) _

/-- **Lower side, for Mathlib's `binomialRandom`.** The edge probability is projected to
`[0, 1]`. -/
theorem not_isHamiltonian_binomialRandom (ω : ℕ → ℝ)
    (hω : Filter.Tendsto ω Filter.atTop Filter.atTop) :
    Filter.Tendsto (fun n : ℕ => (SimpleGraph.binomialRandom (Fin n)
      (Set.projIcc 0 1 zero_le_one ((Real.log n + Real.log (Real.log n) - ω n) / n))).real
        {G | G.IsHamiltonian}) Filter.atTop (nhds 0) := by
  refine (not_isHamiltonian_of_log_add_loglog_sub ω hω).congr' ?_
  have hLn : Filter.Tendsto (fun n : ℕ => Real.log n / n) Filter.atTop (nhds 0) := by
    have h := (Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero).comp
      tendsto_natCast_atTop_atTop
    simpa [Function.comp_def] using h
  filter_upwards [hω.eventually_ge_atTop 0, Filter.eventually_ge_atTop 3,
    hLn.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))] with n hω0 hn hsmall
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hL := one_le_log_of_three_le hn
  have hLL : Real.log (Real.log n) ≤ Real.log n := by
    have := Real.log_le_sub_one_of_pos (by linarith : (0 : ℝ) < Real.log n)
    linarith
  have hx1 : (Real.log n + Real.log (Real.log n) - ω n) / n ≤ 1 := by
    rw [div_lt_iff₀ hn0] at hsmall
    rw [div_le_one hn0]
    linarith
  have hp : Set.projIcc 0 1 zero_le_one ((Real.log n + Real.log (Real.log n) - ω n) / n) =
      ⟨max 0 ((Real.log n + Real.log (Real.log n) - ω n) / n), le_max_left _ _,
        max_le zero_le_one hx1⟩ :=
    Subtype.ext (by rw [Set.coe_projIcc, min_eq_right hx1])
  rw [hp]
  exact RandomGraphLib.gnpProb_eq_binomialRandom (le_max_left _ _) (max_le zero_le_one hx1) _

end KomlosSzemerediThreshold
