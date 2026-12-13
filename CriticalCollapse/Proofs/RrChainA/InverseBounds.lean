module

public import CriticalCollapse.Proofs.RrChainA.InverseJets

@[expose] public section
namespace CriticalCollapse.RrChainA
open Set GammaCe Rrx294

/-- Graph node RR-P, P7 (P63-65-RERUNS L161–170): a common positive
lower bound for the actual forward Jacobian gives both source inverse-jet
bounds, with the distinct epsilon and epsilon-squared factors. Monotonicity
of the actual log-gamma trace is derived from the source Raychaudhuri
equation and nonnegative radius. The explicit analytic lower-bound/radius
premises must still be instantiated from the complete C0/geometry exports. -/
theorem rrP_actualInverseJetBounds {eps c Λ vC VC V0 kappa : ℝ}
    (D : NonCollapsingInteriorData (Elem.uEps eps) eps Λ)
    (E : NonCollapsingExteriorData D vC VC V0)
    (heps : 0 < eps) (heps1 : eps ≤ 1) (hVC : VC < 0) (hV0 : 0 ≤ V0)
    (hk : 0 < kappa)
    (hr : ∀ V ∈ Icc VC 0, 0 ≤ E.radius (Elem.uEps eps,V))
    (hbound : ∀ V ∈ Icc VC 0,
      kappa ≤ derivWithin (tildeV eps (c^2) |Elem.uEps eps|
        (fun V => E.OmegaSq (Elem.uEps eps,V)/
          partialV E.domain E.radius (Elem.uEps eps,V))) (Icc VC 0) V) :
    let T := |Elem.uEps eps|
    let g := fun V => E.OmegaSq (Elem.uEps eps,V)/
      partialV E.domain E.radius (Elem.uEps eps,V)
    let w := tildeV eps (c^2) T g
    let inv := inverseV w VC
    let I := Icc (w VC) 0
    let ell := fun x => Real.log (g (inv x))
    ∀ x ∈ I,
      0 < derivWithin inv I x ∧ derivWithin inv I x ≤ kappa⁻¹ ∧
      0 ≤ derivWithin ell I x ∧
      |derivWithin (derivWithin inv I) I x| ≤
        2*kappa⁻¹*eps*derivWithin ell I x ∧
      |derivWithin (derivWithin (derivWithin inv I) I) I x| ≤
        2*kappa⁻¹*(eps*|derivWithin (derivWithin ell I) I x| +
          2*eps^2*(derivWithin ell I x)^2) := by
  intro T g w inv I ell
  have H := rrP_actualInverseCoordinate (c := c) D E heps hVC hV0
  have HN := rrP_actualCoordinateNormalization (c := c) D E heps hVC hV0
  have HJ := rrP_actualInverseJets (c := c) D E heps hVC hV0
  have hmap : MapsTo inv I (Icc VC 0) := H.2.2.2.1
  intro x hx
  have hV := hmap hx
  have hinv := H.2.2.2.2.2.2.2 x hx
  have hT : 0 < T := abs_pos.mpr (Elem.uEps_neg heps).ne
  have hbase : 0 < 2*T^(c^2)/g (inv x) := by
    apply div_pos (mul_pos (by norm_num) (Real.rpow_pos_of_pos hT _))
    exact div_pos (E.solution.2.2.2.2.2.1 _ (E.cone _ ⟨hV.1,hV.2.trans hV0⟩))
      (E.dRadius_pos _ ⟨hV.1,hV.2.trans hV0⟩)
  have hupper : derivWithin inv I x ≤ kappa⁻¹ := by
    rw [hinv.2.1,Real.rpow_neg hbase.le]
    apply (inv_le_inv₀ (Real.rpow_pos_of_pos hbase _) hk).2
    rw [← (HN (inv x) hV).2.1]
    exact hbound _ hV
  have hlog := (solution_logGamma_derivative E.solution E.cone E.dRadius_pos
    ⟨hV.1,hV.2.trans hV0⟩).mono (Icc_subset_Icc le_rfl hV0)
  have hell := hlog.comp x hinv.1 hmap
  have hellEq : derivWithin ell I x =
      (E.radius (Elem.uEps eps,inv x)*
        (partialV E.domain E.phi (Elem.uEps eps,inv x))^2/
          partialV E.domain E.radius (Elem.uEps eps,inv x))*
        ((2*T^(c^2)/g (inv x))^(-(eps*(2-eps)))) :=
    hell.derivWithin (uniqueDiffOn_Icc H.2.1 x hx)
  have hellNonneg : 0 ≤ derivWithin ell I x := by
    rw [hellEq]
    exact mul_nonneg (div_nonneg (mul_nonneg (hr _ hV) (sq_nonneg _))
      (E.dRadius_pos _ ⟨hV.1,hV.2.trans hV0⟩).le) (Real.rpow_nonneg hbase.le _)
  obtain ⟨hsecond,hthird⟩ := rrP_inverseJacobian_bounds heps.le heps1
    hinv.2.2.le hupper hellNonneg (ell2 := derivWithin (derivWithin ell I) I x)
  rw [← (HJ x hx).1] at hsecond
  rw [← (HJ x hx).2] at hthird
  exact ⟨hinv.2.2,hupper,hellNonneg,hsecond,hthird⟩

end CriticalCollapse.RrChainA
