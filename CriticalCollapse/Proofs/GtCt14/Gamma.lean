module

public import CriticalCollapse.Proofs.GtCt14.FixedPoint
public import CriticalCollapse.Proofs.SideS3.S0Main

/-!
# GT-CT-14, step 3 for the radius and the lapse

"D at Γ: ∂_ρ²D = H and ∂_ρ³D = H_ρ (D1). So r_ρρ = H_r|_Γ = 0, r_ρρρ = ∂_ρH_r|_Γ = 2|Λ|, and
ω_ρρ = H_ω|_Γ" (L.351–352). With the inputs `r = 0, r_ρ = 1, ω = 0, φ_ρ = 0` on `Γ`, the radius
component of `Φ(X)` has the centre jet `(0, 1, 0, 2|Λ|)` and the lapse component the centre jet
`(0, 0, φ_t² + 2|Λ|)`.
-/

@[expose] public section

namespace CriticalCollapse.GtCt14

open Set Abel Loc4 Loc4b SideS3 SmallSet2.Unique

/-- (step 3, radius and lapse components). -/
theorem gtCt14Map_gamma_radius_lapse {Λ t₀ δ : ℝ} {F : ℝ → ℝ} (hδ : 0 < δ) {X : Triple}
    (hr : ContDiffOn ℝ 3 X.1 (deltaJ t₀ δ)) (hω : ContDiffOn ℝ 2 X.2.1 (deltaJ t₀ δ))
    (hφ : ContDiffOn ℝ 2 X.2.2 (deltaJ t₀ δ)) {t : ℝ} (ht : ((0 : ℝ), t) ∈ deltaJ t₀ δ)
    (hr0 : X.1 (0, t) = 0) (hr1 : partialU (deltaJ t₀ δ) X.1 (0, t) = 1)
    (hω0 : X.2.1 (0, t) = 0) (hφ1 : partialU (deltaJ t₀ δ) X.2.2 (0, t) = 0) :
    let D := deltaJ t₀ δ
    let Y := gtCt14Map Λ t₀ δ F X
    Y.1 (0, t) = 0 ∧ partialU D Y.1 (0, t) = 1 ∧ partialU D (partialU D Y.1) (0, t) = 0 ∧
    partialU D (partialU D (partialU D Y.1)) (0, t) = 2 * |Λ| ∧
    Y.2.1 (0, t) = 0 ∧ partialU D Y.2.1 (0, t) = 0 ∧
    partialU D (partialU D Y.2.1) (0, t) = partialV D X.2.2 (0, t) ^ 2 + 2 * |Λ| := by
  intro D Y
  have hu : UniqueDiffOn ℝ D := uniqueDiffOn_deltaJ t₀ hδ
  set Hr := radiusSource Λ X with hHrdef
  set Hw := lapseSource Λ t₀ δ X with hHwdef
  have hr2 : ContDiffOn ℝ 2 X.1 D := hr.of_le (by norm_num)
  have hw1 : ContDiffOn ℝ 1 X.2.1 D := hω.of_le (by norm_num)
  have hfU : ContDiffOn ℝ 1 (partialU D X.2.2) D := contDiffOn_dirD hu hφ
  have hfV : ContDiffOn ℝ 1 (partialV D X.2.2) D := contDiffOn_dirD hu hφ
  have hHr : ContDiffOn ℝ 2 Hr D := (contDiffOn_const.mul hω.exp).mul hr2
  have hHw : ContDiffOn ℝ 1 Hw D :=
    ((hfV.pow 2).sub (hfU.pow 2)).add (contDiffOn_const.mul hw1.exp)
  obtain ⟨dRc, -, dR00, -, dRg0⟩ := gtCtD1_kge1 t₀ hδ 1 (by exact_mod_cast hHr)
  obtain ⟨-, -, dW00, -, dWg0⟩ := gtCtD1_kge1 t₀ hδ 0 (by exact_mod_cast hHw)
  have d3 : partialU D (partialU D (partialU D (sideD Hr))) (0, t) = partialU D Hr (0, t) :=
    gtCtD1_gammaThird t₀ hδ 0 (by exact_mod_cast hHr) ht
  have dR0 : sideD Hr (0, t) = 0 ∧ partialU D (sideD Hr) (0, t) = 0 := dR00 t ht
  have dW0 : sideD Hw (0, t) = 0 ∧ partialU D (sideD Hw) (0, t) = 0 := dW00 t ht
  have dRg : partialU D (partialU D (sideD Hr)) (0, t) = Hr (0, t) := dRg0 t ht
  have dWg : partialU D (partialU D (sideD Hw)) (0, t) = Hw (0, t) := dWg0 t ht
  have dRc2 : ContDiffOn ℝ 2 (sideD Hr) D := by
    have h : ContDiffOn ℝ 3 (sideD Hr) D := by exact_mod_cast dRc
    exact h.of_le (by norm_num)
  have hfst : DifferentiableOn ℝ (fun q : ℝ × ℝ => q.1) D := differentiable_fst.differentiableOn
  have hU : EqOn (partialU D Y.1) (fun q => 1 + partialU D (sideD Hr) q) D := by
    intro q hq
    change partialU D (fun q => q.1 + sideD Hr q) q = _
    rw [partialU_add hu hfst (dRc2.differentiableOn two_ne_zero) hq]
    simp only [partialU_fst hu hq]
  have hUU : EqOn (partialU D (partialU D Y.1)) (partialU D (partialU D (sideD Hr))) D := by
    intro q hq
    rw [Calc.partialU_congr hU hq, partialU_const_add]
  -- the radial derivative of `H_r` on the centre
  have hdHr : partialU D Hr (0, t) = 2 * |Λ| := by
    have hdω := ((hω.differentiableOn two_ne_zero) _ ht).hasFDerivWithinAt
    have hdr := ((hr.differentiableOn (by norm_num)) _ ht).hasFDerivWithinAt
    have hprod : HasFDerivWithinAt (fun p => 2 * |Λ| * Real.exp (X.2.1 p) * X.1 p) _ D (0, t) :=
      ((hdω.exp).const_mul (2 * |Λ|)).mul hdr
    have he := hprod.fderivWithin (hu _ ht)
    change fderivWithin ℝ (fun p => 2 * |Λ| * Real.exp (X.2.1 p) * X.1 p) D (0, t) (1, 0) = _
    have e1 : (fderivWithin ℝ X.1 (deltaJ t₀ δ) (0, t)) (1, 0) = 1 := hr1
    rw [he]
    simp [hr0, hω0]
    rw [e1]
    ring
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · change (0 : ℝ) + sideD Hr (0, t) = 0
    rw [dR0.1]; ring
  · rw [hU ht]; change 1 + partialU D (sideD Hr) (0, t) = 1
    rw [dR0.2]; ring
  · rw [hUU ht]
    rw [dRg]
    change 2 * |Λ| * Real.exp (X.2.1 (0, t)) * X.1 (0, t) = 0
    rw [hr0]; ring
  · rw [Calc.partialU_congr hUU ht]
    rw [d3, hdHr]
  · exact dW0.1
  · exact dW0.2
  · change partialU D (partialU D (sideD Hw)) (0, t) = _
    rw [dWg]
    change partialV D X.2.2 (0, t) ^ 2 - partialU D X.2.2 (0, t) ^ 2 +
      2 * |Λ| * Real.exp (X.2.1 (0, t)) = _
    rw [hφ1, hω0, Real.exp_zero]
    ring

/-- The radial average `R = loc4R r` equals `∂_ρ r` on the centre. -/
theorem loc4R_centre {t₀ δ t : ℝ} (r : ℝ × ℝ → ℝ) :
    loc4R t₀ δ r (0, t) = partialU (deltaJ t₀ δ) r (0, t) := by
  simp only [loc4R, mul_zero, intervalIntegral.integral_const, sub_zero, one_smul]

/-- (step 3, scalar component): with `r_ρ = 1` and `φ_ρ = 0` on
`Γ`, the source `N` vanishes on `Γ` (`R ≡ 1` there, so `R_t = 0`), and the scalar component of
`Φ(X)` has centre jet `(F, 0, ∂_ρ²A[F])`; in particular its centre jet does not depend on `X`. -/
theorem gtCt14Map_gamma_scalar {Λ t₀ δ : ℝ} {F : ℝ → ℝ} (hδ : 0 < δ)
    (hF : ContDiffOn ℝ 2 F (Icc t₀ (t₀ + δ))) {X : Triple}
    (hr : ContDiffOn ℝ 3 X.1 (deltaJ t₀ δ)) (hφ : ContDiffOn ℝ 2 X.2.2 (deltaJ t₀ δ))
    (hRpos : ∀ p ∈ deltaJ t₀ δ, 0 < loc4R t₀ δ X.1 p)
    (hr1 : ∀ t', ((0 : ℝ), t') ∈ deltaJ t₀ δ → partialU (deltaJ t₀ δ) X.1 (0, t') = 1)
    {t : ℝ} (ht : ((0 : ℝ), t) ∈ deltaJ t₀ δ)
    (hφ1 : partialU (deltaJ t₀ δ) X.2.2 (0, t) = 0) :
    let D := deltaJ t₀ δ
    let Y := gtCt14Map Λ t₀ δ F X
    scalarSource t₀ δ X (0, t) = 0 ∧
    Y.2.2 (0, t) = F t ∧ partialU D Y.2.2 (0, t) = 0 ∧
    partialU D (partialU D Y.2.2) (0, t) = partialU D (partialU D (centreA F)) (0, t) := by
  intro D Y
  have hu : UniqueDiffOn ℝ D := uniqueDiffOn_deltaJ t₀ hδ
  set N := scalarSource t₀ δ X with hNdef
  have hfU : ContDiffOn ℝ 1 (partialU D X.2.2) D := contDiffOn_dirD hu hφ
  have hfV : ContDiffOn ℝ 1 (partialV D X.2.2) D := contDiffOn_dirD hu hφ
  have hR : ContDiffOn ℝ 2 (loc4R t₀ δ X.1) D := (loc4Prod_R t₀ hδ 2 hr).1
  have hR1 : ContDiffOn ℝ 1 (loc4R t₀ δ X.1) D := hR.of_le (by norm_num)
  have hRU : ContDiffOn ℝ 1 (partialU D (loc4R t₀ δ X.1)) D := contDiffOn_dirD hu hR
  have hRV : ContDiffOn ℝ 1 (partialV D (loc4R t₀ δ X.1)) D := contDiffOn_dirD hu hR
  have hN : ContDiffOn ℝ 1 N D :=
    (hR1.inv (fun p hp => (hRpos p hp).ne')).mul
      (((hRU.neg).mul hfU).add (hRV.mul hfV))
  -- `R ≡ 1` on the centre, hence `R_t = 0` there, hence `N = 0` there
  have hRc : ∀ t', ((0 : ℝ), t') ∈ D → loc4R t₀ δ X.1 (0, t') = 1 := fun t' ht' =>
    (loc4R_centre X.1).trans (hr1 t' ht')
  have hRt : partialV D (loc4R t₀ δ X.1) (0, t) = 0 :=
    gtCt14Uniqueness_centreConstant hδ hR1 hRc ht
  have hN0 : N (0, t) = 0 := by
    change (loc4R t₀ δ X.1 (0, t))⁻¹ *
      (-partialU D (loc4R t₀ δ X.1) (0, t) * partialU D X.2.2 (0, t) +
        partialV D (loc4R t₀ δ X.1) (0, t) * partialV D X.2.2 (0, t)) = 0
    rw [hφ1, hRt]
    ring
  obtain ⟨sC, -, s00⟩ := gtCtS0_epd_positiveWidth hδ hN
  obtain ⟨aC, a00, -⟩ := centreA_props hδ hF
  have s0 : sideS N (0, t) = 0 ∧ partialU D (sideS N) (0, t) = 0 ∧
      partialU D (partialU D (sideS N)) (0, t) = (1 / 2) * N (0, t) := s00 t ht
  have a0 : centreA F (0, t) = F t ∧ partialU D (centreA F) (0, t) = 0 := a00 t ht
  have sCD : ContDiffOn ℝ 2 (sideS N) D := sC
  have hAd : DifferentiableOn ℝ (centreA F) D := aC.differentiableOn two_ne_zero
  have hSd : DifferentiableOn ℝ (sideS N) D := sCD.differentiableOn two_ne_zero
  have hU : EqOn (partialU D Y.2.2)
      (fun q => partialU D (centreA F) q + partialU D (sideS N) q) D :=
    fun q hq => partialU_add hu hAd hSd hq
  have hAU1 : DifferentiableOn ℝ (partialU D (centreA F)) D :=
    (contDiffOn_dirD hu aC : ContDiffOn ℝ 1 _ D).differentiableOn one_ne_zero
  have hSU1 : DifferentiableOn ℝ (partialU D (sideS N)) D :=
    (contDiffOn_dirD hu sCD : ContDiffOn ℝ 1 _ D).differentiableOn one_ne_zero
  refine ⟨hN0, ?_, ?_, ?_⟩
  · change centreA F (0, t) + sideS N (0, t) = F t
    rw [a0.1, s0.1]; ring
  · rw [hU ht]
    change partialU D (centreA F) (0, t) + partialU D (sideS N) (0, t) = 0
    rw [a0.2, s0.2.1]; ring
  · rw [Calc.partialU_congr hU ht, partialU_add hu hAU1 hSU1 ht]
    change partialU D (partialU D (centreA F)) (0, t) +
      partialU D (partialU D (sideS N)) (0, t) = _
    rw [s0.2.2, hN0]; ring

end CriticalCollapse.GtCt14
