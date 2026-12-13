module

public import CriticalCollapse.Proofs.BnChainA.ExteriorSeamTrace
public import CriticalCollapse.Proofs.RrChainD.GSourceChart

set_option autoImplicit false

@[expose] public section
namespace CriticalCollapse.BnChainA

open Set DoubleNull GammaCe NCData Rrx294 RrChainD

/-- The full P66 integral and the attained STRIP2-G integral agree on the
closed negative cone. Their inverse labels agree throughout the negative
strip, including at zero. The radius slope in the full P66 integral is
computed on the whole original cone. -/
theorem bnasm_attained_strip_integral_identification
    {n : ℕ} {t eps Λ v V V0 : ℝ} (hV : V < 0) (hV0 : 0 < V0)
    {D : NonCollapsingInteriorData t eps Λ}
    (E : NonCollapsingExteriorData D v V V0) :
    let I := Icc V V0
    let Ileft := Icc V 0
    let γ := fun x => E.OmegaSq (t,x) / derivWithin (fun y => E.radius (t,y)) I x
    let W := fun x => ∫ z in (0 : ℝ)..x, (2*|t|^(Elem.b0c n^2)/γ z)^(eps*(2-eps))
    let w := tildeV eps (Elem.b0c n^2) |t|
      (fun x => E.OmegaSq (t,x)/partialV E.domain E.radius (t,x))
    W V < 0 ∧ W 0 = 0 ∧ 0 < W V0 ∧
    IsIncrDiffeoOn 4 W (Function.invFunOn W I) I (Icc (W V) (W V0)) ∧
    IsIncrDiffeoOn 4 w (Function.invFunOn w Ileft) Ileft (Icc (W V) 0) ∧
    EqOn w W Ileft ∧
    EqOn (Function.invFunOn w Ileft) (Function.invFunOn W I) (Icc (W V) 0) := by
  intro I Ileft γ W w
  have hw := strip2G_actualChartC4 (a := Elem.b0c n^2) E hV hV0.le
  have heq : EqOn W w Ileft :=
    bnasm_p66_coordinate_eq_strip (n := n) (ε := eps) hV hV0
      (E.solution.2.2.2.1.differentiableOn (by norm_num)) E.cone
  have hLow : w V = W V := (heq ⟨le_rfl,hV.le⟩).symm
  obtain ⟨hLeft,hZero,hTop,hW⟩ :=
    bnasm_p66_full_integral_chart (n := n) (ε := eps) D.ha hV hV0
      E.solution.2.1 E.cone E.solution.2.2.1 E.solution.2.2.2.1
      (fun x hx => E.solution.2.2.2.2.2.1 _ (E.cone x hx)) E.dRadius_pos
  change IsIncrDiffeoOn 4 w (Function.invFunOn w Ileft) Ileft (Icc (w V) 0) at hw
  rw [hLow] at hw
  refine ⟨hLeft,hZero,hTop,hW,hw,heq.symm,?_⟩
  exact bnasm_p66_restrict_inverse (H := id) hW hw
    (Icc_subset_Icc le_rfl hV0.le) heq.symm

end CriticalCollapse.BnChainA
