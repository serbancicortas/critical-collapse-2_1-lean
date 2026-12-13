module

public import CriticalCollapse.Proofs.RrChainE.RaySourceUniform
public import CriticalCollapse.Proofs.RrChainC.Coordinate
public import CriticalCollapse.Proofs.B0ChainA.TraceLimits

@[expose] public section
namespace CriticalCollapse.RrChainE
open Set Filter Topology GammaCe Rrx294 B0 Elem

/-- Graph node RM61-omega (EXTE-CLOSE §6.1, source L.1690):
the full continuous-extension and leading-asymptotic predecessor gives
the same leading coefficient on the zero edge. The estimate is assumed
only in the actual near-cone region, and the endpoint estimate is proved. -/
theorem rm61omega_asymptoticAtEdge {n : ℕ} (hn : 1 ≤ n)
    {Λ uIn c alpha A u : ℝ} (hΛ : Λ < 0) (hu : u ∈ Ico uIn 0)
    {f : ℝ × ℝ → ℝ}
    (hDuPhi : ContinuousOn f (toUV n '' B0.regionII n Λ uIn ∪ coneC0minus uIn) ∧
      ∀ p ∈ toUV n '' B0.regionII n Λ uIn,
        abs (f p-c/|p.1|) ≤ A*|p.1|^(1-alpha)) :
    abs (f (u,0)-c/|u|) ≤ A*|u|^(1-alpha) := by
  have hnonzero : ∀ p ∈ toUV n '' B0.regionII n Λ uIn ∪ coneC0minus uIn,
      |p.1| ≠ 0 := by
    intro p hp
    apply abs_ne_zero.mpr
    rcases hp with ⟨q,hq,rfl⟩ | hp
    · exact hq.2.1.ne
    · exact hp.2.1.ne
  have hf : ContinuousOn (fun p => f p-c/|p.1|)
      (toUV n '' B0.regionII n Λ uIn ∪ coneC0minus uIn) :=
    hDuPhi.1.sub (continuousOn_const.div continuous_fst.abs.continuousOn hnonzero)
  apply B0ChainA.hyp51_bound_at_cone hn hΛ hu hf
    (e := fun _ => 0) tendsto_const_nhds
  intro V hV
  simpa only [add_zero] using hDuPhi.2 (u,V)
    ((B0.reg41_region_iff hn hΛ).2 ⟨hu.1,hu.2,hV.1.le,hV.2⟩)

/-- Graph node RM61-omega (EXTE-CLOSE §6.1, Corner value): the
literal inverse integral chart fixes zero, and the actual prescribed data
give the exact normalized radius and lapse at the corner. No separate
corner matching or lapse-normalization premise is required. -/
theorem rm61omega_actualChartCorner {uEnd eps Λ vC VC a : ℝ}
    {D : NonCollapsingInteriorData uEnd eps Λ}
    (E : NonCollapsingExteriorData D vC VC 0) :
    let F := tildeV eps a |uEnd|
      (fun y => E.OmegaSq (uEnd,y)/partialV E.domain E.radius (uEnd,y))
    let V := Function.invFunOn F (Icc VC 0)
    V 0 = 0 ∧
    E.radiusEps (uEnd,V 0) = E.radius (uEnd,0) ∧
    E.OmegaEpsSq (uEnd,V 0) /
      (2*|uEnd|^a/(E.OmegaSq (uEnd,V 0)/
        partialV E.domain E.radius (uEnd,V 0)))^(eps*(2-eps)) =
      |uEnd|^(-eps*a*(2-eps))*E.OmegaSq (uEnd,0) := by
  intro F V
  have hz : (0 : ℝ) ∈ Icc VC 0 := ⟨E.hVCV0.le,le_rfl⟩
  have hm := RrChainC.renormalizedCoordinate_strictMono (a := a) E E.hVCV0.le le_rfl
  have hV0 : V 0 = 0 := by
    have h := hm.1.injOn.leftInvOn_invFunOn hz
    rw [hm.2] at h
    exact h
  refine ⟨hV0,?_,?_⟩
  · rw [hV0]
    exact E.radius_data 0 hz
  · rw [hV0,rrP_actualLapseNormalization E hz (abs_pos.mpr D.ha.ne)]
    congr 2
    ring

end CriticalCollapse.RrChainE
