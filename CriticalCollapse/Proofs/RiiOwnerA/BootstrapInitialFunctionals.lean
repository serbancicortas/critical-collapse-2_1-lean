module

public import CriticalCollapse.Proofs.RiiOwnerA.BootstrapSublevels
public import CriticalCollapse.Proofs.Rii295.BootstrapInitial

@[expose] public section

namespace CriticalCollapse.RiiOwnerA

open Set MeasureTheory Riixi300 Riia291

/-- Graph node RII-BC (RII-MAIN-GAPS §6.3 BS1): the four actual
normalized functionals are initially at most one half on C. The energy
intervals collapse independently of their ambient carrier, and the outgoing
derivative truncation is discharged from the source initial A4 estimate. -/
theorem bootstrapQII_initial_of_curveData (n : ℕ) (hn : 4 ≤ n) (Λ : ℝ) (hΛ : Λ < 0)
    (A : ℝ) (hA : 0 < A) :
    ∃ U > 0, ∀ c : ℝ, c ^ 2 = (2 * (n : ℝ) - 1) / (2 * n) →
      ∀ uIn ∈ Ico (-U) 0, ∀ D Q : Set (ℝ × ℝ),
      ∀ Ω r φ φa : ℝ × ℝ → ℝ,
      HasCurveCData c Λ uIn D A Ω r φ →
      (∀ p ∈ curveC c Λ uIn, 0 < Ω p) →
      ∀ p ∈ curveC c Λ uIn, ∀ i,
        bootstrapQII n c Λ D Q Ω r φ φa i p ≤ 1 / 2 := by
  obtain ⟨UI,hUI,CI,hCI,HI⟩ := Rii295.bootstrapSetupAndInitialII_of_curveData n hn Λ hΛ A hA
  obtain ⟨UT,hUT,HT⟩ := riiBc_truncation_inactive n hn Λ hΛ
  refine ⟨min UI UT,lt_min hUI hUT,?_⟩
  intro c hc uIn huIn D Q Ω r φ φa hData hpos p hp i
  have huI : uIn ∈ Ico (-UI) 0 := ⟨by linarith [huIn.1,min_le_left UI UT],huIn.2⟩
  have huT : uIn ∈ Ico (-UT) 0 := ⟨by linarith [huIn.1,min_le_right UI UT],huIn.2⟩
  have H := HI c hc uIn huI D Ω r φ hData hpos p hp
  have hpc := Riid288.mem_curveC_iff_vCurve.mp hp
  have hcne := (Phia285.canonicalParameter_bounds hn hc).2.2
  have hpR : p ∈ regionII c Λ uIn := ⟨hpc.1.1,hpc.1.2,hpc.2.ge,by
    rw [hpc.2]
    exact xi_vCurve_neg_of_neg hcne hΛ hpc.1.2⟩
  have h4 : |partialV D r p - dvRA c Λ p| ≤ |p.1| ^ ((2-alphaC c)/2) *
      (1+|p.1| ^ (c^2+2) * |p.2| ^ (-c^2)) :=
    H.2.2.2.2.trans (by
      have hw : 0 ≤ |p.1| ^ ((2-alphaC c)/2) *
          (1+|p.1| ^ (c^2+2) * |p.2| ^ (-c^2)) := by positivity
      nlinarith)
  have hmax := (HT c hc uIn huT p hpR (partialV D r p) h4).2
  have hx : 0 < |p.1| := abs_pos.mpr hpc.1.2.ne
  have hT : 0 < 1+|p.1| ^ (c^2+2) * |p.2| ^ (-c^2) := by positivity
  have hG : 0 < |p.2| ^ (c^2) * |p.1| ^ (-c^2) + |p.1| ^ (2:ℕ) := by positivity
  have hend : uCurve c Λ (-|coordV n p.2| ^ (2*n)) = p.1 := by
    rw [hpc.2]
    exact Rii295.uCurve_coordV_vCurve (by omega : 1 ≤ n) hcne hΛ hpc.1.2
  fin_cases i
  · change |p.1| ^ (-delta1 n) * ((_)+(_)) ≤ _
    change |p.1| ^ (-delta1 n) *
      ((∫ W in coordV n (vCurve c Λ p.1)..coordV n p.2,
        partialV Q (fun q => φ (Eiib299.chartW n q) - φa (Eiib299.chartW n q)) (p.1,W) ^ 2) +
        regionIntegral n c Λ p.1 (coordV n p.2)
          (fun q => |q.1|⁻¹ * partialV Q (fun z => φ (Eiib299.chartW n z) - φa (Eiib299.chartW n z)) q ^ 2)) ≤ _
    unfold regionIntegral
    rw [hend,hpc.2,intervalIntegral.integral_same,intervalIntegral.integral_same]
    simp only [add_zero,mul_zero]
    norm_num
  · change |p.1| ^ (-delta2 n) * _ ≤ _
    rw [hend,intervalIntegral.integral_same,mul_zero]
    norm_num
  · have HK := (normalized_source_bound_iff hx (inv_pos.mpr hG)).2 H.2.2.2.1
    change |p.1| ^ (-(2-alphaC c)/2) *
      (|p.2| ^ (c^2) * |p.1| ^ (-c^2) + |p.1| ^ (2:ℕ)) *
      |Ω p / max (partialV D r p) (1/8) - gammaA c Λ p| ≤ _
    simpa only [neg_div,inv_inv,hmax] using HK
  · have HK := (normalized_source_bound_iff hx hT).2 H.2.2.2.2
    change |p.1| ^ (-(2-alphaC c)/2) *
      (1+|p.1| ^ (c^2+2) * |p.2| ^ (-c^2))⁻¹ * |partialV D r p - dvRA c Λ p| ≤ _
    simpa only [neg_div] using HK

end CriticalCollapse.RiiOwnerA
