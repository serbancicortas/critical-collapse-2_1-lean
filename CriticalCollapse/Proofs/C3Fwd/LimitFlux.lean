module

public import CriticalCollapse.Proofs.C3Fwd.LimitJets
public import CriticalCollapse.Proofs.Cm232.Calculus

@[expose] public section
namespace CriticalCollapse.C3Fwd
open Set Filter Topology

/-- Graph node P53G-CONV, constraint passage to the limit (P52-GAPS L268–270):
the directional derivative of the Raychaudhuri flux is a continuous
expression in the log-lapse and the first two radius jets. -/
theorem p53gConv_flux_derivative
    {D : Set (ℝ × ℝ)} (hD : UniqueDiffOn ℝ D)
    {l r : ℝ × ℝ → ℝ} (hl : ContDiffOn ℝ 2 l D) (hr : ContDiffOn ℝ 2 r D)
    {p : ℝ × ℝ} (hp : p ∈ D) (e : ℝ × ℝ) :
    fderivWithin ℝ (fun x => (Real.exp (l x))⁻¹*fderivWithin ℝ r D x e) D p e =
      (Real.exp (l p))⁻¹*(
        fderivWithin ℝ (fun x => fderivWithin ℝ r D x e) D p e-
        fderivWithin ℝ l D p e*fderivWithin ℝ r D p e) := by
  have hl1 : DifferentiableWithinAt ℝ l D p := hl.differentiableOn (by norm_num) p hp
  have hr1 : ContDiffOn ℝ 1 (fderivWithin ℝ r D) D := hr.fderivWithin hD (by norm_num)
  have hdr : DifferentiableWithinAt ℝ (fun x => fderivWithin ℝ r D x e) D p :=
    (hr1.differentiableOn one_ne_zero p hp).clm_apply (differentiableWithinAt_const (c := e))
  have hneg := hl1.hasFDerivWithinAt.neg.exp
  have hder := (hneg.mul hdr.hasFDerivWithinAt).fderivWithin (hD p hp)
  have hfun : (fun x => (Real.exp (l x))⁻¹*fderivWithin ℝ r D x e) =
      fun x => Real.exp (-l x)*fderivWithin ℝ r D x e := by
    funext x
    rw [Real.exp_neg]
  simp only [Pi.mul_def,Pi.neg_apply] at hder
  rw [hfun,hder]
  simp only [ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,smul_eq_mul,
    ContinuousLinearMap.neg_apply,Real.exp_neg]
  ring

end CriticalCollapse.C3Fwd
