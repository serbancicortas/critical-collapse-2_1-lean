module

public import CriticalCollapse.Proofs.RrChainC.DTLapse
public import CriticalCollapse.Proofs.RrChainC.DTChart

@[expose] public section
namespace CriticalCollapse.RrChainD
open Set GammaCe RrChainB RrChainC Rrx294

/-- Actual outgoing datum supporting STRIP2-J (STRIP2-CLOSE section 5.2):
the third logarithmic lapse jet follows from the exact L.2690 cancellation
and the source Jacobian. All derivatives are within the closed outgoing
interval. The Raychaudhuri quotient is retained, without an isolated
uniform bound or an assumed transformed third derivative. -/
theorem strip2J_actualThirdLapseDatum {uEnd eps Λ vC VC V0 V a : ℝ}
    {D : NonCollapsingInteriorData uEnd eps Λ}
    (E : NonCollapsingExteriorData D vC VC V0) (hV : V ∈ Icc VC V0) :
    let S := Icc VC V0
    let H := coneLogJacobian E a
    let L := fun x => Real.log (E.OmegaSq (uEnd,x))
    let LE := fun x => Real.log (E.OmegaEpsSq (uEnd,x)/
      (2*|uEnd|^a/(E.OmegaSq (uEnd,x)/partialV E.domain E.radius (uEnd,x)))^(eps*(2-eps)))
    let kappa := eps*(2-eps)
    hatDerivative H S (hatDerivative H S (hatDerivative H S LE)) V =
      Real.exp (-3*H V)*(
        derivWithin (derivWithin (derivWithin L S) S) S V+
        kappa*(3*coneRayQuotient E V*derivWithin (derivWithin L S) S V+
          derivWithin (coneRayQuotient E) S V*derivWithin L S V)+
        2*kappa^2*(coneRayQuotient E V)^2*derivWithin L S V) := by
  let S := Icc VC V0
  let H := coneLogJacobian E a
  let L := fun x => Real.log (E.OmegaSq (uEnd,x))
  let LE := fun x => Real.log (E.OmegaEpsSq (uEnd,x)/
    (2*|uEnd|^a/(E.OmegaSq (uEnd,x)/partialV E.domain E.radius (uEnd,x)))^(eps*(2-eps)))
  have hT : 0 < |uEnd| := abs_pos.mpr D.ha.ne
  have heq : EqOn LE
      (fun x => Real.log (|uEnd|^(-a*eps*(2-eps)))+L x) S := by
    intro x hx
    dsimp [LE,L]
    rw [rrP_actualLapseNormalization E hx hT,
      Real.log_mul (Real.rpow_pos_of_pos hT _).ne'
        (E.solution.2.2.2.2.2.1 _ (E.cone x hx)).ne']
  have hfirst : EqOn (hatDerivative H S LE) (hatDerivative H S L) S := by
    intro x hx
    change Real.exp (-H x)*derivWithin LE S x = Real.exp (-H x)*derivWithin L S x
    rw [derivWithin_congr heq (heq hx),derivWithin_const_add]
  have hsecond : EqOn (hatDerivative H S (hatDerivative H S LE))
      (hatDerivative H S (hatDerivative H S L)) S := by
    intro x hx
    change Real.exp (-H x)*derivWithin (hatDerivative H S LE) S x =
      Real.exp (-H x)*derivWithin (hatDerivative H S L) S x
    rw [derivWithin_congr hfirst (hfirst hx)]
  have hthird : EqOn (hatDerivative H S (hatDerivative H S (hatDerivative H S LE)))
      (hatDerivative H S (hatDerivative H S (hatDerivative H S L))) S := by
    intro x hx
    change Real.exp (-H x)*derivWithin (hatDerivative H S (hatDerivative H S LE)) S x =
      Real.exp (-H x)*derivWithin (hatDerivative H S (hatDerivative H S L)) S x
    rw [derivWithin_congr hsecond (hsecond hx)]
  have hmap : ContDiffOn ℝ 3 (fun x : ℝ => (uEnd,x)) S := by fun_prop
  have hL : ContDiffOn ℝ 3 L S :=
    (E.solution.2.2.1.comp hmap E.cone).log
      (fun x hx => (E.solution.2.2.2.2.2.1 _ (E.cone x hx)).ne')
  obtain ⟨hH,hjets⟩ := strip2Dt_actualLogJacobianJets (a := a) E
  have hS := uniqueDiffOn_Icc E.hVCV0
  have hH2 : derivWithin (derivWithin H S) S V =
      -eps*(2-eps)*derivWithin (coneRayQuotient E) S V := by
    have hHeq : EqOn (derivWithin H S)
        (fun x => -eps*(2-eps)*coneRayQuotient E x) S :=
      fun x hx => (hjets x hx).1
    rw [derivWithin_congr hHeq (hHeq hV)]
    rw [derivWithin_const_mul _ (strip2Dt_actualRayQuotientDerivative E hV).differentiableWithinAt]
  dsimp only
  rw [hthird hV,rrF1ChDef_third hS hH hL hV,(hjets V hV).1,hH2]
  ring

/-- STRIP2-J outgoing datum (STRIP2-CLOSE section 5.2): expansion of
the actual third lapse jet into exactly the background third jet and
the five checked scalar/radius/lapse products. The inverse-radius
derivative and its square are retained on the closed source interval. -/
theorem strip2J_actualThirdLapseProducts {uEnd eps Λ vC VC V0 V a : ℝ}
    {D : NonCollapsingInteriorData uEnd eps Λ}
    (E : NonCollapsingExteriorData D vC VC V0) (hV : V ∈ Icc VC V0) :
    let S := Icc VC V0
    let H := coneLogJacobian E a
    let L := fun x => Real.log (E.OmegaSq (uEnd,x))
    let LE := fun x => Real.log (E.OmegaEpsSq (uEnd,x)/
      (2*|uEnd|^a/(E.OmegaSq (uEnd,x)/partialV E.domain E.radius (uEnd,x)))^(eps*(2-eps)))
    let kappa := eps*(2-eps)
    let r := E.radius (uEnd,V)
    let rv := partialV E.domain E.radius (uEnd,V)
    let r2 := partialV E.domain (partialV E.domain E.radius) (uEnd,V)
    let p := partialV E.domain E.phi (uEnd,V)
    let p2 := partialV E.domain (partialV E.domain E.phi) (uEnd,V)
    let l1 := derivWithin L S V
    let l2 := derivWithin (derivWithin L S) S V
    let l3 := derivWithin (derivWithin (derivWithin L S) S) S V
    hatDerivative H S (hatDerivative H S (hatDerivative H S LE)) V =
      Real.exp (-3*H V)*(l3+kappa*(p^2*l1+2*r*p*p2*l1/rv-
        r*p^2*r2*l1/rv^2+3*r*p^2*l2/rv)+2*kappa^2*r^2*p^4*l1/rv^2) := by
  have HQ := (strip2Dt_actualRayQuotientDerivative E hV).derivWithin
    (uniqueDiffOn_Icc E.hVCV0 V hV)
  have H := strip2J_actualThirdLapseDatum (a := a) E hV
  dsimp only at H ⊢
  rw [H,HQ]
  unfold coneRayQuotient
  congr 1
  field_simp [(E.dRadius_pos V hV).ne']
  ring

end CriticalCollapse.RrChainD
