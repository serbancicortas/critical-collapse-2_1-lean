module

public import CriticalCollapse.Proofs.RrChainA.CoordinateActual
public import Mathlib.Analysis.Calculus.Deriv.Inverse
public import Mathlib.Topology.Order.MonotoneContinuity

@[expose] public section
namespace CriticalCollapse.RrChainA
open Set Filter
open scoped Topology

/-- Source P63-65-RERUNS L161: the inverse `V(tilde V)` of the integral
coordinate on its closed negative source interval. Values outside the
image interval are irrelevant to within-domain derivatives. -/
noncomputable def inverseV (w : ℝ → ℝ) (VC : ℝ) : ℝ → ℝ :=
  Function.invFunOn w (Icc VC 0)

/-- Graph node RR-P, P7 (P63-65-RERUNS L161–170): a positive
within-interval Jacobian makes the source chart invertible on its entire
closed interval; its inverse is continuous, including both endpoints. -/
theorem rrP_closedChartInverse {w F : ℝ → ℝ} {VC : ℝ}
    (hVC : VC < 0) (hw0 : w 0 = 0)
    (hw : ∀ V ∈ Icc VC 0, HasDerivWithinAt w (F V) (Icc VC 0) V)
    (hF : ∀ V ∈ Icc VC 0, 0 < F V) :
    StrictMonoOn w (Icc VC 0) ∧ w VC < 0 ∧
    w '' Icc VC 0 = Icc (w VC) 0 ∧
    MapsTo (inverseV w VC) (Icc (w VC) 0) (Icc VC 0) ∧
    (∀ V ∈ Icc VC 0, inverseV w VC (w V) = V) ∧
    (∀ x ∈ Icc (w VC) 0, w (inverseV w VC x) = x) ∧
    ContinuousOn (inverseV w VC) (Icc (w VC) 0) := by
  have hc : ContinuousOn w (Icc VC 0) := fun V hV => (hw V hV).continuousWithinAt
  have hm : StrictMonoOn w (Icc VC 0) :=
    strictMonoOn_of_hasDerivWithinAt_pos (convex_Icc VC 0) hc
      (fun V hV => (hw V (interior_subset hV)).mono interior_subset)
      (fun V hV => hF V (interior_subset hV))
  have hi : w '' Icc VC 0 = Icc (w VC) 0 := by
    simpa only [hw0] using hc.image_Icc_of_monotoneOn hVC.le hm.monotoneOn
  have hs : SurjOn w (Icc VC 0) (Icc (w VC) 0) := by
    rw [← hi]
    exact surjOn_image w _
  have hleft : ∀ V ∈ Icc VC 0, inverseV w VC (w V) = V :=
    hm.injOn.leftInvOn_invFunOn
  have hright : ∀ x ∈ Icc (w VC) 0, w (inverseV w VC x) = x :=
    hs.rightInvOn_invFunOn
  let e : Icc VC 0 ≃o Icc (w VC) 0 :=
    (hm.orderIso w (Icc VC 0)).trans (Set.orderIsoOfEq _ _ hi)
  have he (x : Icc (w VC) 0) : (e.symm x : ℝ) = inverseV w VC x := by
    apply hm.injOn (e.symm x).property (hs.mapsTo_invFunOn x.property)
    exact (congrArg Subtype.val (e.apply_symm_apply x)).trans (hright x x.property).symm
  refine ⟨hm,?_,hi,hs.mapsTo_invFunOn,hleft,hright,?_⟩
  · simpa only [hw0] using hm ⟨le_rfl,hVC.le⟩ ⟨hVC.le,le_rfl⟩ hVC
  · apply continuousOn_iff_continuous_domRestrict.mpr
    exact (continuous_subtype_val.comp e.symm.continuous).congr he

/-- Graph node RR-P, P7 (P63-65-RERUNS L161–170): reciprocal
Jacobian calculus within the closed image interval. This retains the source
and image filters at endpoints instead of replacing them by ambient ones. -/
theorem rrP_inverseWithinDerivative {w inv : ℝ → ℝ} {S T : Set ℝ} {x d : ℝ}
    (hx : x ∈ T) (hi : ContinuousWithinAt inv T x)
    (hmap : MapsTo inv T S) (hleft : ∀ y ∈ T, w (inv y) = y)
    (hw : HasDerivWithinAt w d S (inv x)) (hd : d ≠ 0) :
    HasDerivWithinAt inv d⁻¹ T x := by
  have ht : Tendsto inv (𝓝[T] x) (𝓝[S] (inv x)) :=
    hi.tendsto_nhdsWithin hmap
  have he : w ∘ inv =ᶠ[𝓝[T] x] id :=
    eventually_mem_nhdsWithin.mono hleft
  convert (hw.hasFDerivWithinAt.of_comp_of_leftInverse ht
    (hasFDerivWithinAt_id x T) he (f'symm := .toSpanSingleton ℝ d⁻¹)
    (fun y => by simp [hd]) hx).hasDerivWithinAt using 1
  simp

/-- Graph node RR-P, P7 (P63-65-RERUNS L161–170): the literal
actual-data integral chart has a continuous inverse, and its positive
within-image derivative is exactly `G(V(x))^(-epsilon(2-epsilon))`. -/
theorem rrP_actualInverseCoordinate {eps c Λ vC VC V0 : ℝ}
    (D : GammaCe.NonCollapsingInteriorData (Elem.uEps eps) eps Λ)
    (E : GammaCe.NonCollapsingExteriorData D vC VC V0)
    (heps : 0 < eps) (hVC : VC < 0) (hV0 : 0 ≤ V0) :
    let T := |Elem.uEps eps|
    let g := fun V => E.OmegaSq (Elem.uEps eps,V) /
      partialV E.domain E.radius (Elem.uEps eps,V)
    let w := Rrx294.tildeV eps (c^2) T g
    let inv := inverseV w VC
    StrictMonoOn w (Icc VC 0) ∧ w VC < 0 ∧
    w '' Icc VC 0 = Icc (w VC) 0 ∧
    MapsTo inv (Icc (w VC) 0) (Icc VC 0) ∧
    (∀ V ∈ Icc VC 0, inv (w V) = V) ∧
    (∀ x ∈ Icc (w VC) 0, w (inv x) = x) ∧
    ContinuousOn inv (Icc (w VC) 0) ∧
    ∀ x ∈ Icc (w VC) 0,
      HasDerivWithinAt inv ((2*T^(c^2)/g (inv x))^(-(eps*(2-eps))))
        (Icc (w VC) 0) x ∧
      derivWithin inv (Icc (w VC) 0) x =
        (2*T^(c^2)/g (inv x))^(-(eps*(2-eps))) ∧
      0 < derivWithin inv (Icc (w VC) 0) x := by
  intro T g w inv
  have hN := rrP_actualCoordinateNormalization (c := c) D E heps hVC hV0
  have hT : 0 < T := abs_pos.mpr (Elem.uEps_neg heps).ne
  have hw0 : w 0 = 0 := by simp [w,Rrx294.tildeV]
  have hbp (V : ℝ) (hV : V ∈ Icc VC 0) :
      0 < 2*T^(c^2)/g V := by
    apply div_pos (mul_pos (by norm_num) (Real.rpow_pos_of_pos hT _))
    exact div_pos (E.solution.2.2.2.2.2.1 _ (E.cone V ⟨hV.1,hV.2.trans hV0⟩))
      (E.dRadius_pos V ⟨hV.1,hV.2.trans hV0⟩)
  have hInv := rrP_closedChartInverse hVC hw0
    (fun V hV => (hN V hV).1)
    (fun V hV => Real.rpow_pos_of_pos (hbp V hV) _)
  refine ⟨hInv.1,hInv.2.1,hInv.2.2.1,hInv.2.2.2.1,
    hInv.2.2.2.2.1,hInv.2.2.2.2.2.1,hInv.2.2.2.2.2.2,?_⟩
  intro x hx
  have hix := hInv.2.2.2.1 hx
  have hder := rrP_inverseWithinDerivative hx (hInv.2.2.2.2.2.2 x hx)
    hInv.2.2.2.1 hInv.2.2.2.2.2.1 (hN (inv x) hix).1
    (Real.rpow_pos_of_pos (hbp (inv x) hix) _).ne'
  rw [← Real.rpow_neg (hbp (inv x) hix).le] at hder
  have heq := hder.derivWithin (uniqueDiffOn_Icc hInv.2.1 x hx)
  refine ⟨hder,heq,?_⟩
  rw [heq]
  exact Real.rpow_pos_of_pos (hbp (inv x) hix) _

end CriticalCollapse.RrChainA
