module

public import CriticalCollapse.Proofs.RrChainC.DTTrace

@[expose] public section
namespace CriticalCollapse.RrChainC
open Set GammaCe DoubleNull RrChainB

/-- Graph node STRIP2-DT (STRIP2-CLOSE §3.2): the exact radius and scalar
data jets in the actual renormalized chart, through order three. All six
identities follow from the prescribed data and actual log Jacobian; no
chart jet or matching derivative is assumed. Derivatives of the cone traces
are within the full closed source interval. -/
theorem strip2Dt_actualRadiusScalarJets {uEnd eps Λ vC VC V0 a V : ℝ}
    {D : NonCollapsingInteriorData uEnd eps Λ} (E : NonCollapsingExteriorData D vC VC V0)
    (hV : V ∈ Icc VC V0) :
    let S := Icc VC V0
    let H := coneLogJacobian E a
    let R := fun x => E.radius (uEnd,x)
    let P := fun x => E.phi (uEnd,x)
    let RE := fun x => E.radiusEps (uEnd,x)
    let PE := fun x => E.phiEps (uEnd,x)
    let rv := derivWithin R S V
    let r2 := derivWithin (derivWithin R S) S V
    let r3 := derivWithin (derivWithin (derivWithin R S) S) S V
    let p := derivWithin P S V
    let p2 := derivWithin (derivWithin P S) S V
    let p3 := derivWithin (derivWithin (derivWithin P S) S) S V
    let kappa := eps*(2-eps)
    hatDerivative H S RE V = Real.exp (-H V)*rv ∧
    hatDerivative H S (hatDerivative H S RE) V =
      Real.exp (-2*H V)*(r2+kappa*R V*p^2) ∧
    hatDerivative H S (hatDerivative H S (hatDerivative H S RE)) V =
      Real.exp (-3*H V)*(r3+kappa*(rv*p^2+2*R V*p*p2+2*R V*p^2*r2/rv)+
        2*kappa^2*(R V)^2*p^4/rv) ∧
    hatDerivative H S PE V = (1-eps)*Real.exp (-H V)*p ∧
    hatDerivative H S (hatDerivative H S PE) V =
      (1-eps)*Real.exp (-2*H V)*(p2+kappa*R V*p^3/rv) ∧
    hatDerivative H S (hatDerivative H S (hatDerivative H S PE)) V =
      (1-eps)*Real.exp (-3*H V)*(p3+
        kappa*(p^3+5*R V*p^2*p2/rv-R V*p^3*r2/rv^2)+2*kappa^2*(R V)^2*p^5/rv^2) := by
  let S := Icc VC V0
  let H := coneLogJacobian E a
  let R := fun x => E.radius (uEnd,x)
  let P := fun x => E.phi (uEnd,x)
  have hS : UniqueDiffOn ℝ S := uniqueDiffOn_Icc E.hVCV0
  have hmap : ContDiffOn ℝ 3 (fun x : ℝ => (uEnd,x)) S := by fun_prop
  have hR : ContDiffOn ℝ 3 R S :=
    (E.solution.2.2.2.1.of_le (by norm_num)).comp hmap E.cone
  have hP : ContDiffOn ℝ 3 P S := E.solution.2.2.2.2.1.comp hmap E.cone
  obtain ⟨hH,hHjets⟩ := strip2Dt_actualLogJacobianJets (a := a) E
  have hH1 : derivWithin H S V = -(eps*(2-eps))*coneRayQuotient E V := by
    convert (hHjets V hV).1 using 1; ring
  let L1 := (partialV E.domain E.radius (uEnd,V)*(partialV E.domain E.phi (uEnd,V))^2+
      2*E.radius (uEnd,V)*partialV E.domain E.phi (uEnd,V)*
        partialV E.domain (partialV E.domain E.phi) (uEnd,V)-
      coneRayQuotient E V*partialV E.domain (partialV E.domain E.radius) (uEnd,V))/
        partialV E.domain E.radius (uEnd,V)
  have hH2 : derivWithin (derivWithin H S) S V = -(eps*(2-eps))*L1 := by
    convert (hHjets V hV).2 using 1; ring
  obtain ⟨R1,R2,R3⟩ := strip2Dt_traceJets E.hVCV0 E.solution.2.1
    (E.solution.2.2.2.1.of_le (by norm_num)) E.cone
  obtain ⟨P1,P2,P3⟩ := strip2Dt_traceJets E.hVCV0 E.solution.2.1 E.solution.2.2.2.2.1 E.cone
  have hrv : derivWithin R S V ≠ 0 := by
    rw [R1 hV]
    exact (E.dRadius_pos V hV).ne'
  have hL : coneRayQuotient E V = R V*(derivWithin P S V)^2/derivWithin R S V := by
    rw [P1 hV,R1 hV]
    rfl
  have hL1 : L1 = (derivWithin R S V*(derivWithin P S V)^2+
      2*R V*derivWithin P S V*derivWithin (derivWithin P S) S V-
      coneRayQuotient E V*derivWithin (derivWithin R S) S V)/derivWithin R S V := by
    rw [R1 hV,P1 hV,P2 hV,R2 hV]
  have Q := strip2Dt_quotientIdentities (kappa := eps*(2-eps))
    (rvvv := derivWithin (derivWithin (derivWithin R S) S) S V)
    (pvv := derivWithin (derivWithin (derivWithin P S) S) S V) hrv hL hL1
  obtain ⟨HR2,HR3⟩ := strip2Dt_jetConversion hS hH hR hV hH1 hH2
  obtain ⟨HP2,HP3⟩ := strip2Dt_jetConversion hS hH hP hV hH1 hH2
  rw [Q.1] at HR2
  rw [Q.2.1] at HR3
  rw [Q.2.2.1] at HP2
  rw [Q.2.2.2] at HP3
  have D1 := strip2Dt_actualDataJets (a := a) E 1
  have D2 := strip2Dt_actualDataJets (a := a) E 2
  have D3 := strip2Dt_actualDataJets (a := a) E 3
  dsimp only
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · change hatDerivative H S (fun x => E.radiusEps (uEnd,x)) V = _
    rw [show hatDerivative H S (fun x => E.radiusEps (uEnd,x)) V = hatDerivative H S R V from D1.1 hV]
    rfl
  · exact (D2.1 hV).trans HR2
  · exact (D3.1 hV).trans HR3
  · change hatDerivative H S (fun x => E.phiEps (uEnd,x)) V = _
    rw [show hatDerivative H S (fun x => E.phiEps (uEnd,x)) V = (1-eps)*hatDerivative H S P V from D1.2 hV]
    unfold hatDerivative
    ring
  · calc
      _ = (1-eps)*hatDerivative H S (hatDerivative H S P) V := D2.2 hV
      _ = _ := by rw [HP2]; ring
  · calc
      _ = (1-eps)*hatDerivative H S (hatDerivative H S (hatDerivative H S P)) V := D3.2 hV
      _ = _ := by rw [HP3]; ring

end CriticalCollapse.RrChainC
