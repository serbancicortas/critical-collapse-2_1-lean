module

public import CriticalCollapse.Proofs.RrChainB.CurveScalarClosed
public import CriticalCollapse.Proofs.Calc.PartialCalc

@[expose] public section
namespace CriticalCollapse.RrChainB
open Set DoubleNull Riixi300

/-- Graph node RR-64-A (B2–B3), RR-64A-CLOSE §2.2. Two fields
agreeing on the closed physical Region I yield the same approximate
scalar throughout the closed first strip and the same outgoing and
incoming within-strip derivatives at the curve. -/
theorem rr64A_approximateScalarAgreement {c Λ a b : ℝ}
    {D : Set (ℝ × ℝ)} {r r' φ φ' : ℝ × ℝ → ℝ}
    (hc : c ≠ 0) (hΛ : Λ < 0) (hab : a ≤ b) (hb : b < 0)
    (hCurve : ∀ u ∈ Icc a b, (u,vCurve c Λ u) ∈ D)
    (hr : EqOn r r' D) (hφ : EqOn φ φ' D) :
    let S : Set (ℝ × ℝ) := {p | p.1 ∈ Icc a b ∧ p.2 ∈ Icc (vCurve c Λ p.1) (vCurve c Λ b)}
    let θ := fun v => Real.sqrt (r (uCurve c Λ v,v))*partialV D φ (uCurve c Λ v,v) /
      partialV D r (uCurve c Λ v,v)
    let θ' := fun v => Real.sqrt (r' (uCurve c Λ v,v))*partialV D φ' (uCurve c Λ v,v) /
      partialV D r' (uCurve c Λ v,v)
    let F := phiA c Λ θ (fun u => φ (u,vCurve c Λ u))
    let F' := phiA c Λ θ' (fun u => φ' (u,vCurve c Λ u))
    EqOn F F' S ∧ EqOn (partialU S F) (partialU S F') S ∧
      EqOn (partialV S F) (partialV S F') S := by
  intro S θ θ' F F'
  have ha := hab.trans_lt hb
  have hbV := xi_vCurve_neg_of_neg hc hΛ hb
  have hTheta : EqOn θ θ' (Icc (vCurve c Λ a) (vCurve c Λ b)) := by
    intro v hv
    have hv0 := hv.2.trans_lt hbV
    have hlow := (xi_vCurve_le_iff_le_uCurve hc hΛ ha hv0).1 hv.1
    have hhigh : uCurve c Λ v ≤ b := le_of_not_gt fun h =>
      (not_lt_of_ge hv.2) ((xi_vCurve_lt_iff_lt_uCurve hc hΛ hb hv0).2 h)
    have hp := hCurve (uCurve c Λ v) ⟨hlow,hhigh⟩
    rw [Riid288.vCurve_uCurve (sq_pos_of_ne_zero hc) hΛ hv0] at hp
    simp only [θ,θ',hr hp,partialV_congr hφ hp,partialV_congr hr hp]
  have hEq : EqOn F F' S := by
    intro p hp
    have hu0 := hp.1.2.trans_lt hb
    have hv0 := hp.2.2.trans_lt hbV
    have haV : vCurve c Λ a ≤ vCurve c Λ p.1 :=
      (xi_vCurve_le_iff_le_uCurve hc hΛ ha (xi_vCurve_neg_of_neg hc hΛ hu0)).2
        (by rw [Riid288.uCurve_vCurve (sq_pos_of_ne_zero hc) hΛ hu0]; exact hp.1.1)
    dsimp only [F,F',phiA]
    rw [hφ (hCurve p.1 hp.1)]
    congr 1
    apply intervalIntegral.integral_congr
    intro t ht
    rw [uIcc_of_le hp.2.1] at ht
    simp only [thetaA,hTheta ⟨haV.trans ht.1,ht.2.trans hp.2.2⟩]
  exact ⟨hEq,fun _ hp => partialU_congr hEq hp,fun _ hp => partialV_congr hEq hp⟩

end CriticalCollapse.RrChainB
