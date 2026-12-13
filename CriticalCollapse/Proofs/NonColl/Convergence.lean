module

public import Mathlib

@[expose] public section

namespace CriticalCollapse.NonColl

open Set

/-- Graph node P:main-noncollapsing-proposition#convergence-on-c-in
(BNASM-CLOSE §6.4), analytic restriction helper: within-domain iterated
radial derivatives agree upon restricting a C2 function from a larger
closed radial interval to the common positive-length radial interval. -/
theorem mainNoncollapsing_convergenceOnCIn_derivativeRestrict
    {f : ℝ → ℝ} {rIn R ρ : ℝ} (hrIn : 0 < rIn) (hR : rIn ≤ R)
    (hf : ContDiffOn ℝ 2 f (Icc 0 R)) {i : ℕ} (hi : i ≤ 2) (hρ : ρ ∈ Icc 0 rIn) :
    iteratedDerivWithin i f (Icc 0 rIn) ρ = iteratedDerivWithin i f (Icc 0 R) ρ := by
  unfold iteratedDerivWithin
  rw [iteratedFDerivWithin_subset (Icc_subset_Icc le_rfl hR)
    (uniqueDiffOn_Icc hrIn) (uniqueDiffOn_Icc (hrIn.trans_le hR))
    (hf.of_le (by exact_mod_cast hi)) hρ]

/-- Graph node P:main-noncollapsing-proposition#convergence-on-c-in
(BNASM-CLOSE §6.4), analytic helper: equal-radius C2 bounds on the full
epsilon image and background image restrict to the same [0,r_in],
including both endpoints with the required within-domain derivatives.
This helper does not assert the full BN-05e or BN-10 predecessor. -/
theorem mainNoncollapsing_convergenceOnCIn_restrict
    {f g : ℝ → ℝ} {rIn Rf Rg C ε : ℝ} (hrIn : 0 < rIn)
    (hRf : rIn ≤ Rf) (hRg : rIn ≤ Rg)
    (hf : ContDiffOn ℝ 2 f (Icc 0 Rf)) (hg : ContDiffOn ℝ 2 g (Icc 0 Rg))
    (hbound : ∀ i ≤ 2, ∀ ρ ∈ Icc 0 rIn,
      |iteratedDerivWithin i f (Icc 0 Rf) ρ -
        iteratedDerivWithin i g (Icc 0 Rg) ρ| ≤ C * ε) :
    ∀ i ≤ 2, ∀ ρ ∈ Icc 0 rIn,
      |iteratedDerivWithin i f (Icc 0 rIn) ρ -
        iteratedDerivWithin i g (Icc 0 rIn) ρ| ≤ C * ε := by
  intro i hi ρ hρ
  rw [mainNoncollapsing_convergenceOnCIn_derivativeRestrict hrIn hRf hf hi hρ,
    mainNoncollapsing_convergenceOnCIn_derivativeRestrict hrIn hRg hg hi hρ]
  exact hbound i hi ρ hρ

/-- Graph node P:main-noncollapsing-proposition#in-particular-family
(BNASM-CLOSE §6.4), analytic helper: O(epsilon) C2 closeness produces
arbitrarily small perturbations, with a strictly positive admissible
epsilon chosen after each requested tolerance. -/
theorem mainNoncollapsing_arbitrarilySmallC2
    {d : ℝ → ℝ → ℝ} {d0 : ℝ → ℝ} {rIn εfam C : ℝ}
    (hεfam : 0 < εfam) (hC : 0 < C)
    (hbound : ∀ ε ∈ Ioo (0 : ℝ) εfam, ∀ i ≤ 2, ∀ ρ ∈ Icc 0 rIn,
      |iteratedDerivWithin i (d (-ε)) (Icc 0 rIn) ρ -
        iteratedDerivWithin i d0 (Icc 0 rIn) ρ| ≤ C * ε) :
    ∀ δ > 0, ∃ ε ∈ Ioo (0 : ℝ) εfam, ∀ i ≤ 2, ∀ ρ ∈ Icc 0 rIn,
      |iteratedDerivWithin i (d (-ε)) (Icc 0 rIn) ρ -
        iteratedDerivWithin i d0 (Icc 0 rIn) ρ| < δ := by
  intro δ hδ
  let ε := min εfam (δ / C) / 2
  have hmin : 0 < min εfam (δ / C) := lt_min hεfam (div_pos hδ hC)
  have hε : 0 < ε := half_pos hmin
  have hεlt : ε < εfam := by
    dsimp [ε]
    linarith [min_le_left εfam (δ / C)]
  have hδC : ε < δ / C := by
    dsimp [ε]
    linarith [min_le_right εfam (δ / C)]
  have hCε : C * ε < δ := by
    have h := (lt_div_iff₀ hC).1 hδC
    linarith
  exact ⟨ε, ⟨hε, hεlt⟩, fun i hi ρ hρ => (hbound ε ⟨hε, hεlt⟩ i hi ρ hρ).trans_lt hCε⟩

end CriticalCollapse.NonColl
