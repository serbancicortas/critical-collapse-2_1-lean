module

public import CriticalCollapse.Proofs.RiiOwnerA.ContinuationCenterData
public import CriticalCollapse.Proofs.RiiOwnerA.BootstrapCarrier

@[expose] public section

namespace CriticalCollapse.RiiOwnerA

open Set DoubleNull MeasureTheory Riixi300

/-- Graph node RII-BC (RII-MAIN-GAPS §6.4): solutions agreeing on RI
define the same frozen approximate scalar throughout Region II. Every trace
argument sampled by the defining integral lies on the actual matching curve;
no equality of the fields outside RI is required. -/
theorem riiBc_phiA_congr {c Λ uIn : ℝ} (hc : c ≠ 0) (hΛ : Λ < 0) (huIn : uIn < 0)
    {r φ r' φ' : ℝ × ℝ → ℝ}
    (hC : curveC c Λ uIn ⊆ regionI c Λ uIn)
    (her : EqOn r r' (regionI c Λ uIn)) (heφ : EqOn φ φ' (regionI c Λ uIn)) :
    let RI := regionI c Λ uIn
    let θC : ℝ → ℝ := fun v => Real.sqrt (r (uCurve c Λ v,v)) *
      partialV RI φ (uCurve c Λ v,v) / partialV RI r (uCurve c Λ v,v)
    let θC' : ℝ → ℝ := fun v => Real.sqrt (r' (uCurve c Λ v,v)) *
      partialV RI φ' (uCurve c Λ v,v) / partialV RI r' (uCurve c Λ v,v)
    let φC : ℝ → ℝ := fun u => φ (u,vCurve c Λ u)
    let φC' : ℝ → ℝ := fun u => φ' (u,vCurve c Λ u)
    EqOn (phiA c Λ θC φC) (phiA c Λ θC' φC') (regionII c Λ uIn) := by
  intro RI θC θC' φC φC'
  have hcpos : 0 < c^2 := sq_pos_of_ne_zero hc
  have hθ : EqOn θC θC' (Ico (vCurve c Λ uIn) 0) := by
    intro v hv
    have hpC : (uCurve c Λ v,v) ∈ curveC c Λ uIn :=
      (Riid288.mem_curveC_iff_uCurve hcpos hΛ huIn).2 ⟨hv,rfl⟩
    have hpRI := hC hpC
    dsimp only [θC,θC']
    rw [her hpRI,partialV_congr heφ hpRI,partialV_congr her hpRI]
  have hφC : EqOn φC φC' (Ico uIn 0) := by
    intro u hu
    exact heφ (hC ((Riid288.mem_curveC_iff_vCurve (p := (u,vCurve c Λ u))).2 ⟨hu,rfl⟩))
  intro p hp
  have hpC : (p.1,vCurve c Λ p.1) ∈ curveC c Λ uIn :=
    Riid288.mem_curveC_iff_vCurve.mpr ⟨⟨hp.1,hp.2.1⟩,rfl⟩
  have hvc := ((Riid288.mem_curveC_iff_uCurve hcpos hΛ huIn).1 hpC).1
  unfold phiA
  rw [hφC ⟨hp.1,hp.2.1⟩]
  congr 1
  apply intervalIntegral.integral_congr
  intro v hv
  have hle : vCurve c Λ p.1 ≤ p.2 := hp.2.2.1
  rw [uIcc_of_le hle] at hv
  have hvI : v ∈ Ico (vCurve c Λ uIn) 0 := ⟨hvc.1.trans hv.1,hv.2.trans_lt hp.2.2.2⟩
  dsimp only [thetaA]
  rw [hθ hvI]

end CriticalCollapse.RiiOwnerA
