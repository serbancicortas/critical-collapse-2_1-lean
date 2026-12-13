module

public import CriticalCollapse.Proofs.B0ChainA.H1Ansatz
public import CriticalCollapse.Proofs.B0ChainA.ChartDerivative

@[expose] public section

set_option autoImplicit false

namespace CriticalCollapse.B0ChainA

open Set B0 Elem

/-- Graph node B0-HYP51#h1-threshold (BRANCH-ZERO L.140,L.284): the
physical IN41 source clauses supply the regularity and zero curve error used
by the finite-prefix energy proof. Curve radius positivity and its nonzero
v derivative follow from the quantitative source lower bounds and matching,
so no raw trace regularity is assumed. This is a source-clause helper. -/
theorem h1_source_error_inputs {n : ℕ} (hn : 4 ≤ n) {Λ uIn C : ℝ}
    (hΛ : Λ < 0) (huIn : uIn < 0) (hC : 0 < C)
    (hP1 : b0K n Λ*|uIn|^(b0c n^2+1) < 1)
    {ΩI rI φI ΩII rII φII ΩV rV φV : ℝ × ℝ → ℝ}
    (hsI : IsDoubleNullSolution 3 Λ (B0.regionI n Λ uIn) ΩI rI φI)
    (hsII : IsDoubleNullSolution 3 Λ (B0.regionII n Λ uIn) ΩII rII φII)
    (hsV : IsDoubleNullSolution 3 Λ (toUV n '' B0.regionII n Λ uIn) ΩV rV φV)
    (hchart : ∀ p ∈ B0.regionII n Λ uIn,
      rV (toUV n p) = rII p ∧ φV (toUV n p) = φII p)
    (hmatch : ∀ u ∈ Ico uIn 0,
      rI (u,b0vC n Λ u) = rII (u,b0vC n Λ u) ∧
      partialV (B0.regionI n Λ uIn) rI (u,b0vC n Λ u) =
        partialV (B0.regionII n Λ uIn) rII (u,b0vC n Λ u))
    (hlower : ∀ p ∈ toUV n '' B0.regionII n Λ uIn,
      C⁻¹*|p.1| ≤ rV p ∧ C⁻¹*(|p.1|^(b0c n^2+2)+|p.2|^(2*(n : ℝ)-1)) ≤
        partialV (toUV n '' B0.regionII n Λ uIn) rV p)
    (haEq :
      let RI := B0.regionI n Λ uIn
      let θC : ℝ → ℝ := fun v => Real.sqrt (rI (uCurve (b0c n) Λ v,v))*
        partialV RI φI (uCurve (b0c n) Λ v,v)/partialV RI rI (uCurve (b0c n) Λ v,v)
      let φC : ℝ → ℝ := fun u => φI (u,b0vC n Λ u)
      EqOn (phiA (b0c n) Λ θC φC) φII (B0.curveC n Λ uIn)) :
    let RI := B0.regionI n Λ uIn
    let θC : ℝ → ℝ := fun v => Real.sqrt (rI (uCurve (b0c n) Λ v,v))*
      partialV RI φI (uCurve (b0c n) Λ v,v)/partialV RI rI (uCurve (b0c n) Λ v,v)
    let φC : ℝ → ℝ := fun u => φI (u,b0vC n Λ u)
    let φa := phiA (b0c n) Λ θC φC
    let ψ : ℝ × ℝ → ℝ := fun p => φV p-φa (p.1,-|p.2|^(2*n))
    ContDiffOn ℝ 1 ψ (toUV n '' B0.regionII n Λ uIn) ∧ ψ (uIn,b0VC n Λ uIn) = 0 := by
  dsimp only at haEq ⊢
  have hcV := hyp51_radius_chart hn hsII.2.1
    (hsV.2.2.2.1.of_le (by norm_num)) (fun p hp => (hchart p hp).1)
  have hCurve : ∀ u ∈ Ico uIn 0,
      0 < rI (u,b0vC n Λ u) ∧
      partialV (B0.regionI n Λ uIn) rI (u,b0vC n Λ u) ≠ 0 := by
    intro u hu
    have hp : (u,b0vC n Λ u) ∈ B0.regionII n Λ uIn :=
      ⟨hu.1,hu.2,le_rfl,b0vC_neg n hΛ hu.2⟩
    have hpV := mem_image_of_mem (toUV n) hp
    have hlo := hlower _ hpV
    have hpos : 0 < C⁻¹*|u| := mul_pos (inv_pos.mpr hC) (abs_pos.mpr hu.2.ne)
    have hRpos : 0 < rV (toUV n (u,b0vC n Λ u)) := hpos.trans_le hlo.1
    have hVpos : 0 < partialV (toUV n '' B0.regionII n Λ uIn) rV (toUV n (u,b0vC n Λ u)) := by
      apply lt_of_lt_of_le _ hlo.2
      apply mul_pos (inv_pos.mpr hC)
      exact add_pos_of_pos_of_nonneg (Real.rpow_pos_of_pos (abs_pos.mpr hu.2.ne) _)
        (Real.rpow_nonneg (abs_nonneg _) _)
    refine ⟨?_,?_⟩
    · rw [(hmatch u hu).1,← (hchart _ hp).1]
      exact hRpos
    · rw [(hmatch u hu).2]
      intro hz
      have hh := hcV _ hp
      rw [hz,mul_zero] at hh
      exact (ne_of_gt hVpos) hh
  have ha := h1_ansatz_regular hn hΛ huIn hP1 hsI hCurve
  have hF := hyp51_frozen_chart hn Λ uIn
  constructor
  · rw [hF.1]
    apply h1_error_regular hn
    · rw [← hF.1]
      exact hsV.2.2.2.2.1.of_le (by norm_num)
    · rw [← hyp51_frozen_region hn]
      exact ha
  · have hp : (uIn,b0vC n Λ uIn) ∈ B0.regionII n Λ uIn :=
      ⟨le_rfl,huIn,le_rfl,b0vC_neg n hΛ huIn⟩
    have hInv : -|b0VC n Λ uIn|^(2*n) = b0vC n Λ uIn := by
      rw [hF.2 uIn]
      rw [SmallB151.negPow_coordV (by omega : 1 ≤ n)
        (by rw [← hyp51_frozen_curve hn]; exact (b0vC_neg n hΛ huIn).le)]
      exact (hyp51_frozen_curve hn Λ uIn).symm
    rw [hInv,haEq ⟨le_rfl,huIn,rfl⟩]
    exact sub_eq_zero.mpr (hchart _ hp).2

end CriticalCollapse.B0ChainA
