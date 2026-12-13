module

public import CriticalCollapse.Proofs.RrChainD.GChartSolution
public import CriticalCollapse.Proofs.RrChainD.GChartJets
public import CriticalCollapse.Proofs.RrChainD.GTraceJets

@[expose] public section
namespace CriticalCollapse.RrChainD
open Set GammaCe RrChainB RrChainC Rrx294 DoubleNull

/-- Graph nodes STRIP2-G and STRIP2-J, closed-edge chart identification
(source L.2686, L.2697--2719): value matching in an increasing source
chart gives all available frozen outgoing jets. Only source values and
classical regularity enter; derivative matching is proved. -/
theorem strip2G_chartEdgeJets {n k : ℕ} {H w fi f : ℝ → ℝ}
    {F : ℝ × ℝ → ℝ} {D : Set (ℝ × ℝ)} {u a b c d : ℝ}
    (hn : 1 ≤ n) (hcd : c < d)
    (hd : IsIncrDiffeoOn n w fi (Icc a b) (Icc c d))
    (hJac : ∀ x ∈ Icc a b, derivWithin w (Icc a b) x = Real.exp (H x))
    (hD : UniqueDiffOn ℝ D) (hf : ContDiffOn ℝ n f (Icc a b))
    (hF : ContDiffOn ℝ n F D) (hcone : ∀ y ∈ Icc c d, (u,y) ∈ D)
    (hdata : ∀ x ∈ Icc a b, F (u,w x) = f x) (hk : k ≤ n) :
    ∀ x ∈ Icc a b, ((partialV D)^[k] F) (u,w x) =
      ((hatDerivative H (Icc a b))^[k] f) x := by
  have heq : EqOn (fun y => F (u,y)) (f ∘ fi) (Icc c d) := by
    intro y hy
    simpa only [hd.rightInvOn hy,Function.comp_apply] using hdata (fi y) (hd.mapsTo_inv hy)
  intro x hx
  calc
    _ = iteratedDerivWithin k (fun y => F (u,y)) (Icc c d) (w x) :=
      (strip2G_traceJets hcd hD hF hcone hk _ (hd.mapsTo hx)).symm
    _ = iteratedDerivWithin k (f ∘ fi) (Icc c d) (w x) :=
      iteratedDerivWithin_congr (n := k) heq (hd.mapsTo hx)
    _ = _ := strip2G_chartJets hn hd hJac hf hk x hx

/-- Graph nodes STRIP2-G and STRIP2-J, actual outgoing scalar and
radius jets (source L.2686, L.2703--2717): the actual transformed exterior
fields have exactly the prescribed outgoing weighted jets through orders
three and four, on the complete negative closed cone. Coverage is the
remaining source existence obligation; no transformed derivative is input. -/
theorem strip2G_actualRadiusScalarEdgeJets {uIn uEnd eps Λ vC VC V0 a : ℝ}
    {D : NonCollapsingInteriorData uEnd eps Λ}
    (E : NonCollapsingExteriorData D vC VC V0)
    (hu : uIn < uEnd) (hVC : VC < 0) (hV0 : 0 ≤ V0)
    (hcover : strip2 uIn uEnd VC ⊆ E.domainEps) :
    let w := tildeV eps a |uEnd|
      (fun x => E.OmegaSq (uEnd,x)/partialV E.domain E.radius (uEnd,x))
    let fi := Function.invFunOn w (Icc VC 0)
    let Dw := strip2 uIn uEnd (w VC)
    let rw := fun p : ℝ × ℝ => E.radiusEps (p.1,fi p.2)
    let φw := fun p : ℝ × ℝ => E.phiEps (p.1,fi p.2)
    (∀ k : ℕ, k ≤ 4 → ∀ V ∈ Icc VC 0,
      ((partialV Dw)^[k] rw) (uEnd,w V) =
        ((hatDerivative (coneLogJacobian E a) (Icc VC 0))^[k]
          (fun x => E.radiusEps (uEnd,x))) V) ∧
    (∀ k : ℕ, k ≤ 3 → ∀ V ∈ Icc VC 0,
      ((partialV Dw)^[k] φw) (uEnd,w V) =
        ((hatDerivative (coneLogJacobian E a) (Icc VC 0))^[k]
          (fun x => E.phiEps (uEnd,x))) V) := by
  intro w fi Dw rw φw
  have hd : IsIncrDiffeoOn 4 w fi (Icc VC 0) (Icc (w VC) 0) :=
    strip2G_actualChartC4 (a := a) E hVC hV0
  have hd3 : IsIncrDiffeoOn 3 w fi (Icc VC 0) (Icc (w VC) 0) :=
    { hd with contDiffOn := hd.contDiffOn.of_le (by norm_num)
              contDiffOn_inv := hd.contDiffOn_inv.of_le (by norm_num) }
  have hw0 : w 0 = 0 := by simp [w,tildeV]
  have hwC : w VC < 0 := by
    have h := hd.strictMonoOn ⟨le_rfl,hVC.le⟩ ⟨hVC.le,le_rfl⟩ hVC
    rwa [hw0] at h
  have hH := (strip2G_actualLogJacobianC3 (a := a) E).continuousOn.mono
    (Icc_subset_Icc le_rfl hV0)
  have heq := strip2G_actualChart_eq_integral (a := a) E hV0
  have hJ (x : ℝ) (hx : x ∈ Icc VC 0) :
      derivWithin w (Icc VC 0) x = Real.exp (coneLogJacobian E a x) := by
    rw [derivWithin_congr heq (heq hx)]
    exact (rrF1ChDef_hasDerivWithinAt hH hx).derivWithin (uniqueDiffOn_Icc hVC x hx)
  have hsol := strip2G_actualChartSolution (a := a) E hu hVC hV0 hcover
  have hmap : ContDiffOn ℝ 4 (fun x : ℝ => (uEnd,x)) (Icc VC 0) := by fun_prop
  have hc : ∀ x ∈ Icc VC 0, (uEnd,x) ∈ E.domainEps :=
    fun x hx => E.coneEps x ⟨hx.1,hx.2.trans hV0⟩
  have hr : ContDiffOn ℝ 4 (fun x => E.radiusEps (uEnd,x)) (Icc VC 0) :=
    E.solutionEps.2.2.2.1.comp hmap hc
  have hp : ContDiffOn ℝ 3 (fun x => E.phiEps (uEnd,x)) (Icc VC 0) :=
    E.solutionEps.2.2.2.2.1.comp (hmap.of_le (by norm_num)) hc
  have hcone : ∀ y ∈ Icc (w VC) 0, (uEnd,y) ∈ Dw :=
    fun y hy => ⟨hu.le,le_rfl,hy⟩
  constructor
  · intro k hk
    apply strip2G_chartEdgeJets (by norm_num) hwC hd hJ
      hsol.1.2.1 hr hsol.2.2.2 hcone ?_ hk
    intro x hx
    change E.radiusEps (uEnd,fi (w x)) = _
    rw [hd.leftInvOn hx]
  · intro k hk
    apply strip2G_chartEdgeJets (by norm_num) hwC hd3 hJ
      hsol.1.2.1 hp hsol.2.1 hcone ?_ hk
    intro x hx
    change E.phiEps (uEnd,fi (w x)) = _
    rw [hd.leftInvOn hx]

end CriticalCollapse.RrChainD
