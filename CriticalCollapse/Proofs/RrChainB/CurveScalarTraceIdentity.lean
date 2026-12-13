module

public import CriticalCollapse.Proofs.Rii283.BoundaryControl
public import CriticalCollapse.Proofs.Rii283.CurveCalculus
public import CriticalCollapse.Proofs.Rii283.ScalarRegularity

@[expose] public section
namespace CriticalCollapse.RrChainB
open Set

/-- RR-64-A (B2). The approximate field has the prescribed scalar value
and the exact outgoing ODE trace on the closed part of the matching curve.
Both sides use derivatives on their own domains. Only the values of the
extended traces on the closed curve enter the identities. -/
theorem rr64A_curveScalarTraceIdentity {c L a b : ℝ} {D : Set (ℝ × ℝ)}
    {r φ : ℝ × ℝ → ℝ} {θE φE : ℝ → ℝ}
    (hc : c ≠ 0) (hc1 : c^2 < 1) (hL : L < 0) (hab : a < b) (hb : b < 0)
    (hφ : DifferentiableOn ℝ φ D)
    (hm : MapsTo (fun u => (u,vCurve c L u)) (Icc a b) D)
    (hθE : ContDiffOn ℝ 1 θE (Ico (vCurve c L a) 0))
    (hφE : ContDiffOn ℝ 1 φE (Ico a 0))
    (hθ : ∀ u ∈ Icc a b, θE (vCurve c L u) =
      Real.sqrt (r (u,vCurve c L u)) * partialV D φ (u,vCurve c L u) /
        partialV D r (u,vCurve c L u))
    (htr : ∀ u ∈ Icc a b, φE u = φ (u,vCurve c L u)) :
    let R := regionII c L a
    let F := phiA c L θE φE
    ∀ u ∈ Icc a b,
      let p := (u,vCurve c L u)
      let k := Riid288.curveK c L * (c^2+2) * |u|^(c^2+1)
      F p = φ p ∧
      partialV R F p = (Real.sqrt (r p)*partialV D φ p/partialV D r p) *
        dvRA c L p / Real.sqrt (|u|/2) ∧
      partialU D φ p-partialU R F p = -k*(partialV D φ p-partialV R F p) := by
  intro R F
  have hMap : MapsTo (fun u => (u,vCurve c L u)) (Icc a b) R := by
    intro u hu
    have hu0 := hu.2.trans_lt hb
    refine ⟨hu.1,hu0,le_rfl,?_⟩
    change vCurve c L u < 0
    rw [Riid288.vCurve_eq (sq_pos_of_ne_zero hc)]
    exact neg_neg_of_pos (mul_pos (Riid288.curveK_pos c hL)
      (Real.rpow_pos_of_pos (abs_pos.mpr hu0.ne) _))
  have hExact : ContDiffOn ℝ 1 F R ∧ (∀ p ∈ R,
      partialV R F p = thetaA c L θE p * dvRA c L p / Real.sqrt (-p.1/2)) := by
    have hθ' : ContDiffOn ℝ 1 θE (Ico (vCurve |c| L a) 0) := by
      rwa [Rii283.vCurve_abs_parameter]
    obtain ⟨hF,hD⟩ := Rii295.phiA_contDiffOn_and_partialV_arbitraryC (abs_pos.mpr hc)
      (by simpa only [sq_abs] using hc1) hL (hab.trans hb) θE φE hθ' hφE
    dsimp only [Rii295.dvPhiA] at hD
    rw [Rii283.regionII_abs_parameter,Rii283.phiA_abs_parameter] at hF hD
    refine ⟨hF,fun p hp => ?_⟩
    have hs : thetaA |c| L θE p = thetaA c L θE p := by
      simp only [thetaA,gammaA,uCurve,zC,alphaC,sq_abs]
    have hr : dvRA |c| L p = dvRA c L p := by
      simp only [dvRA,sq_abs]
    simpa only [hs,hr] using hD p hp
  have hTrace : EqOn (fun u => φ (u,vCurve c L u)) (fun u => F (u,vCurve c L u))
      (Icc a b) := by
    intro u hu
    simp only [F,phiA,intervalIntegral.integral_same,add_zero,htr u hu]
  intro u hu p k
  have hu0 := hu.2.trans_lt hb
  have hθa : thetaA c L θE p = θE (vCurve c L u) := by
    simp only [p,thetaA,Riid288.uCurve_vCurve (sq_pos_of_ne_zero hc) hL hu0,
      intervalIntegral.integral_same,Real.exp_zero,mul_one]
  have hv := hExact.2 p (hMap hu)
  rw [hθa,hθ u hu,← abs_of_neg hu0] at hv
  have hspeed : HasDerivWithinAt (vCurve c L) k (Icc a b) u :=
    (Rii283.vCurve_hasDerivAt hc hu0).hasDerivWithinAt
  have hi := Rii283.scalarApproxOnCurveC_incoming_identity hφ
    (hExact.1.differentiableOn (by norm_num)) hm hMap hu
    (uniqueDiffOn_Icc hab u hu) hspeed hTrace
  change partialU R F p = partialU D φ p + k*(partialV D φ p-partialV R F p) at hi
  exact ⟨(hTrace hu).symm,hv,by linarith only [hi]⟩

end CriticalCollapse.RrChainB
