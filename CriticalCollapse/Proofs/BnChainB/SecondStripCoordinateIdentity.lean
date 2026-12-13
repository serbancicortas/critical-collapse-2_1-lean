module

public import CriticalCollapse.Proofs.RrChainC.DTActual
public import CriticalCollapse.Proofs.RrChainC.Coordinate
public import CriticalCollapse.Proofs.BnChainA.CommonCoordinate

@[expose] public section
namespace CriticalCollapse.BnChainB

open Set B0 B0x287 Elem GammaCe Rrx294 RrChainC

/-- Graph node BNCD-H5 (LAST6-CLOSE §3.2, items 1 and 6).
The exterior datum on the prescribed background gives exactly the
outgoing integral used in the common-coordinate transfer. Its inverse
lapse factor is reciprocal to the positive closed-interval Jacobian. -/
theorem bncdH5_prescribed_second_strip_coordinate
    {n : ℕ} {Λ uIn ε vC VC V0 : ℝ}
    {Ω r : ℝ × ℝ → ℝ}
    {D : NonCollapsingInteriorData (uEps ε) ε Λ}
    (E : NonCollapsingExteriorData D vC VC V0)
    (hDomain : E.domain = b0P n uIn V0)
    (hLapse : E.OmegaSq = Ω) (hRadius : E.radius = r)
    (hVC : VC < 0) (hV0 : 0 ≤ V0) :
    let a := b0c n ^ (2 : ℕ)
    let g := fun V =>
      (2*|uEps ε|^a/(Ω (uEps ε,V)/partialV (b0P n uIn V0) r (uEps ε,V)))^(ε*(2-ε))
    let F := fun V => ∫ z in (0 : ℝ)..V, g z
    let w := tildeV ε a |uEps ε|
      (fun V => E.OmegaSq (uEps ε,V)/partialV E.domain E.radius (uEps ε,V))
    w = F ∧
    ∀ V ∈ Icc VC 0, 0 < derivWithin F (Icc VC 0) V ∧
      Real.exp (-coneLogJacobian E a V) = (derivWithin F (Icc VC 0) V)⁻¹ := by
  intro a g F w
  have hJacobian (V : ℝ) :
      g V = (2*|uEps ε|^a/
        (E.OmegaSq (uEps ε,V)/partialV E.domain E.radius (uEps ε,V)))^(ε*(2-ε)) := by
    simp only [g,hDomain,hLapse,hRadius]
  have hCoord : w = F := by
    funext V
    unfold w F tildeV
    exact congrArg (fun f : ℝ → ℝ => ∫ z in (0 : ℝ)..V, f z)
      (funext fun z => (hJacobian z).symm)
  refine ⟨hCoord,?_⟩
  intro V hV
  have hV' : V ∈ Icc VC V0 := ⟨hV.1,hV.2.trans hV0⟩
  have hDeriv := (renormalizedCoordinate (a := a) E hVC.le hV0 hV').2.2.2.2
  change HasDerivWithinAt w _ (Icc VC V0) V at hDeriv
  rw [hCoord,← hJacobian V] at hDeriv
  have hDeriv' := (hDeriv.mono (Icc_subset_Icc_right hV0)).derivWithin
    (uniqueDiffOn_Icc hVC V hV)
  have hPos : 0 < g V := by
    rw [hJacobian]
    apply Real.rpow_pos_of_pos
    exact div_pos (mul_pos (by norm_num) (Real.rpow_pos_of_pos (abs_pos.mpr D.ha.ne) _))
      (div_pos (E.solution.2.2.2.2.2.1 _ (E.cone V hV')) (E.dRadius_pos V hV'))
  rw [hDeriv']
  refine ⟨hPos,?_⟩
  change Real.exp (-Real.log _) = (g V)⁻¹
  rw [← hJacobian V,Real.exp_neg,Real.exp_log hPos]

end CriticalCollapse.BnChainB
