module

public import CriticalCollapse.Proofs.CondP_region_i_epsilon_proposition.Geometry
public import CriticalCollapse.Proofs.GT03.ConstraintPropagation
public import CriticalCollapse.Proofs.RrChainB.DeltaEnergy

@[expose] public section

namespace CriticalCollapse.Cond

open Set DoubleNull

/-- On the frozen epsilon region the bootstrap energy is the displayed energy
with separate derivative domains, once the background contains the region. -/
theorem frozenDifferenceEnergy_eq
    {c Λ uIn ε : ℝ} (hε : 0 < ε) {E : Set (ℝ × ℝ)} {φ φε : ℝ × ℝ → ℝ}
    (hDE : regionIEpsSet c Λ uIn ε ⊆ E)
    (hD : UniqueDiffOn ℝ (regionIEpsSet c Λ uIn ε))
    (hφ : DifferentiableOn ℝ φ E)
    (hφε : DifferentiableOn ℝ φε (regionIEpsSet c Λ uIn ε))
    {p : ℝ × ℝ} (hp : p ∈ regionIEpsSet c Λ uIn ε) :
    let D := regionIEpsSet c Λ uIn ε
    RrChainB.deltaEnergy D (RiEps.scalarDifference φ φε ε) (uEpsVal ε) p =
      (∫ v in p.1..p.2,
        (partialV D φε (p.1, v) - (1 - ε) * partialV E φ (p.1, v)) ^ 2) +
      (∫ u in p.1..min p.2 (uEpsVal ε),
        (partialU D φε (u, p.2) - (1 - ε) * partialU E φ (u, p.2)) ^ 2) := by
  intro D
  have hV (q : ℝ × ℝ) (hq : q ∈ D) :
      partialV D (RiEps.scalarDifference φ φε ε) q =
        partialV D φε q - (1 - ε) * partialV E φ q := by
    have df := hφ q (hDE hq)
    have dfD := df.mono hDE
    unfold RiEps.scalarDifference
    rw [partialV_sub (hD q hq) (hφε q hq) (dfD.const_mul _),
      GT03.partialV_const_mul _ (hD q hq) dfD]
    simp only [partialV, fderivWithin_subset hDE (hD q hq) df, D]
  have hU (q : ℝ × ℝ) (hq : q ∈ D) :
      partialU D (RiEps.scalarDifference φ φε ε) q =
        partialU D φε q - (1 - ε) * partialU E φ q := by
    have df := hφ q (hDE hq)
    have dfD := df.mono hDE
    unfold RiEps.scalarDifference
    rw [partialU_sub (hD q hq) (hφε q hq) (dfD.const_mul _),
      GT03.partialU_const_mul _ (hD q hq) dfD]
    simp only [partialU, fderivWithin_subset hDE (hD q hq) df, D]
  have hpneg : p.1 < 0 := hp.2.1.trans_lt (Elem.uEps_neg hε)
  unfold RrChainB.deltaEnergy
  congr 1
  · apply intervalIntegral.integral_congr_Ioo_of_le hp.2.2.1
    intro v hv
    exact congrArg (fun x : ℝ => x^2)
      (hV (p.1, v) ⟨hp.1, hp.2.1, hv.1.le, hv.2.le.trans hp.2.2.2⟩)
  · apply intervalIntegral.integral_congr_Ioo_of_le (le_min hp.2.2.1 hp.2.1)
    intro u hu
    have huE := hu.2.le.trans (min_le_right _ _)
    have huneg : u < 0 := huE.trans_lt (Elem.uEps_neg hε)
    have hcurve : vCurve ((1 - ε) * c) Λ p.1 ≤ vCurve ((1 - ε) * c) Λ u := by
      unfold vCurve
      have habs : |u| ≤ |p.1| := by
        rw [abs_of_neg huneg, abs_of_neg hpneg]
        exact neg_le_neg hu.1.le
      have hexp : 0 ≤ 1 + alphaC ((1 - ε) * c) / ((1 - ε) * c) ^ 2 := by
        unfold alphaC
        positivity
      exact neg_le_neg (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (abs_nonneg u) habs hexp) (by positivity))
    exact congrArg (fun x : ℝ => x^2)
      (hU (u, p.2) ⟨hp.1.trans hu.1.le, huE, hu.2.le.trans (min_le_left _ _),
        hp.2.2.2.trans hcurve⟩)

/-- The frozen background premise supplies the domain and regularity for the
energy conversion. -/
theorem frozenDifferenceEnergy_of_background
    {n : ℕ} {c Λ uIn V₀ Cbg ε : ℝ} (hΛ : Λ < 0) (hε : 0 < ε)
    {Ω2 r φ Ω2V rV φV Ω2ε rε φε : ℝ × ℝ → ℝ}
    (hBg : IsSection3to5Background n c Λ uIn V₀ Cbg Ω2 r φ Ω2V rV φV)
    (hSol : IsDoubleNullSolution 3 Λ (regionIEpsSet c Λ uIn ε) Ω2ε rε φε)
    {p : ℝ × ℝ} (hp : p ∈ regionIEpsSet c Λ uIn ε) :
    let D := regionIEpsSet c Λ uIn ε
    let D_bg := regionI c Λ uIn ∪ regionII c Λ uIn
    RrChainB.deltaEnergy D (RiEps.scalarDifference φ φε ε) (uEpsVal ε) p =
      (∫ v in p.1..p.2,
        (partialV D φε (p.1, v) - (1 - ε) * partialV D_bg φ (p.1, v)) ^ 2) +
      (∫ u in p.1..min p.2 (uEpsVal ε),
        (partialU D φε (u, p.2) - (1 - ε) * partialU D_bg φ (u, p.2)) ^ 2) := by
  intro D D_bg
  have hBgSol : IsDoubleNullSolution 3 Λ D_bg Ω2 r φ := hBg.1 3 (by norm_num)
  exact frozenDifferenceEnergy_eq hε (frozenRegionIEps_subset_background hΛ hε) hSol.2.1
    (hBgSol.2.2.2.2.1.differentiableOn (by norm_num))
    (hSol.2.2.2.2.1.differentiableOn (by norm_num)) hp

end CriticalCollapse.Cond
