module

public import CriticalCollapse.Proofs.NonColl.RealBootstrapFunctionals
public import CriticalCollapse.Proofs.NonColl.RealContinuationBounds
public import CriticalCollapse.Proofs.NonColl.RealBootstrapInitial

@[expose] public section

namespace CriticalCollapse.NonColl

open Set MeasureTheory Riixi300 RiiX2 RiiOwnerA

/-- Graph node RII-BC (RII-MAIN-GAPS §6.3 BS1): the four actual
normalized functionals are initially at most one half on C. The energy
intervals collapse independently of their ambient carrier, and the outgoing
derivative truncation is discharged from the source initial A4 estimate. -/
theorem l94Audit_realInitialFunctionals {c Λ : ℝ}
    (hc : 3 / 4 ≤ c ^ 2) (hc1 : c ^ 2 < 1) (hΛ : Λ < 0) (A : ℝ) (hA : 0 < A) :
    ∃ U > 0, ∀ uIn ∈ Ico (-U) 0, ∀ D Q : Set (ℝ × ℝ),
      ∀ Ω r φ φa : ℝ × ℝ → ℝ,
      HasCurveCData c Λ uIn D A Ω r φ →
      (∀ p ∈ curveC c Λ uIn, 0 < Ω p) →
      ∀ p ∈ curveC c Λ uIn, ∀ i,
        realBootstrapQII c Λ D Q Ω r φ φa i p ≤ 1 / 2 := by
  obtain ⟨UI,hUI,CI,hCI,HI⟩ := l94Audit_realBootstrapInitial hc hc1 hΛ A hA
  obtain ⟨UT,hUT,HT⟩ := l94Audit_realTruncationInactive hc hc1 hΛ
  refine ⟨min UI UT,lt_min hUI hUT,?_⟩
  intro uIn huIn D Q Ω r φ φa hData hpos p hp i
  have huI : uIn ∈ Ico (-UI) 0 := ⟨by linarith [huIn.1,min_le_left UI UT],huIn.2⟩
  have huT : uIn ∈ Ico (-UT) 0 := ⟨by linarith [huIn.1,min_le_right UI UT],huIn.2⟩
  have H := HI uIn huI D Ω r φ hData hpos p hp
  have hpc := Riid288.mem_curveC_iff_vCurve.mp hp
  have hc0 : 0 < c ^ 2 := by linarith
  have hcne := (sq_pos_iff.mp hc0)
  have hpR : p ∈ regionII c Λ uIn := ⟨hpc.1.1,hpc.1.2,hpc.2.ge,by
    rw [hpc.2]
    exact xi_vCurve_neg_of_neg hcne hΛ hpc.1.2⟩
  have h4 : |partialV D r p - dvRA c Λ p| ≤ |p.1| ^ ((2-alphaC c)/2) *
      (1+|p.1| ^ (c^2+2) * |p.2| ^ (-c^2)) :=
    H.2.2.2.2.trans (by
      have hw : 0 ≤ |p.1| ^ ((2-alphaC c)/2) *
          (1+|p.1| ^ (c^2+2) * |p.2| ^ (-c^2)) := by positivity
      nlinarith)
  have hmax := (HT uIn huT p hpR (partialV D r p) h4).2
  have hx : 0 < |p.1| := abs_pos.mpr hpc.1.2.ne
  have hT : 0 < 1+|p.1| ^ (c^2+2) * |p.2| ^ (-c^2) := by positivity
  have hG : 0 < |p.2| ^ (c^2) * |p.1| ^ (-c^2) + |p.1| ^ (2:ℕ) := by positivity
  let m := 1 / (2 * (1 - c ^ 2))
  have hm : 0 < m := by dsimp [m]; positivity
  let χ := l94Audit_realChartDiffeomorphism hm 1
  have hend : uCurve c Λ (inverseVChart m (l94VChart m p.2)) = p.1 := by
    rw [χ.leftInvOn hpR.2.2.2,hpc.2,Riid288.uCurve_vCurve hc0 hΛ hpc.1.2]
  fin_cases i
  · change |p.1| ^ (-l94Delta1 (1 - c ^ 2)) * ((_)+(_)) ≤ _
    dsimp only
    rw [hend,hpc.2,intervalIntegral.integral_same,intervalIntegral.integral_same]
    norm_num
  · change |p.1| ^ (-l94Delta2 (1 - c ^ 2)) * _ ≤ _
    dsimp only
    rw [hend,intervalIntegral.integral_same]
    norm_num
  · have HK := (normalized_source_bound_iff hx (inv_pos.mpr hG)).2 (by simpa only [Real.rpow_two] using H.2.2.2.1)
    change |p.1| ^ (-(2-alphaC c)/2) *
      (|p.2| ^ (c^2) * |p.1| ^ (-c^2) + |p.1| ^ (2:ℕ)) *
      |Ω p / max (partialV D r p) (1/8) - gammaA c Λ p| ≤ _
    simpa only [neg_div,inv_inv,Real.rpow_two,hmax] using HK
  · have HK := (normalized_source_bound_iff hx hT).2 H.2.2.2.2
    change |p.1| ^ (-(2-alphaC c)/2) *
      (1+|p.1| ^ (c^2+2) * |p.2| ^ (-c^2))⁻¹ * |partialV D r p - dvRA c Λ p| ≤ _
    simpa only [neg_div] using HK

end CriticalCollapse.NonColl
