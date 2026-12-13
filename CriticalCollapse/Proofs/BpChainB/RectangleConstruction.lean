module

public import CriticalCollapse.Proofs.BpChainB.BarGeometry
public import CriticalCollapse.Proofs.BpChainB.FieldCalculus

@[expose] public section
namespace CriticalCollapse.BpChainB
open Set Filter Topology Model2 Bpx292

/-- BP-PERT-LOC step 1,: continuity preserves
strict positivity on a positive-height rectangle over the entire compact
incoming edge in the relatively open solution strip. -/
theorem strip_positive_function_rectangle {a b v1 : ℝ} {D : Set (ℝ × ℝ)}
    {f : ℝ × ℝ → ℝ} (hb : b ∈ Ico a 0) (hv1 : 0 < v1)
    (hrel : ∃ U : Set (ℝ × ℝ), IsOpen U ∧ D = U ∩ (Ico a 0 ×ˢ Icc 0 v1))
    (hc : ContinuousOn f D)
    (hline : ∀ u ∈ Icc a b, (u,(0 : ℝ)) ∈ D ∧ 0 < f (u,0)) :
    ∃ sigma ∈ Ioc 0 v1, ∀ q ∈ Icc a b ×ˢ Icc 0 sigma, q ∈ D ∧ 0 < f q := by
  obtain ⟨U,hU,hDU⟩ := hrel
  obtain ⟨V,hV,heq⟩ := continuousOn_iff'.mp hc (Ioi 0) isOpen_Ioi
  let G := f ⁻¹' Ioi 0 ∩ D
  have hG : G = (V ∩ U) ∩ (Ico a 0 ×ˢ Icc 0 v1) := by
    rw [show G = f ⁻¹' Ioi 0 ∩ D from rfl,heq,hDU,inter_assoc]
  obtain ⟨sigma,hs,hK⟩ := strip_positive_rectangle hb hv1 ⟨V∩U,hV.inter hU,hG⟩
    (fun u hu => ⟨(hline u hu).2,(hline u hu).1⟩)
  exact ⟨sigma,hs,fun q hq => ⟨(hK hq).2,(hK hq).1⟩⟩

/-- BP-PERT-LOC step 2,: two increasing
source bar domains with the same background gauge have exactly the
same full background exterior strip. This is a domain equality only. -/
theorem background_bar_domain {Λ R vStar : ℝ} (hΛ : Λ < 0)
    (hvStar : vStar ∈ Ioo 0 (2*R)) {datum : ℝ → ℝ}
    {D0 : Set (ℝ × ℝ)} {O0 r0 phi0 : ℝ × ℝ → ℝ}
    (hd0 : IsDevelopment 3 Λ R datum D0 O0 r0 phi0)
    (hD0 : D0 = {p ∈ domainOfDependence R | p.1 < vStar}) :
    barD r0 vStar D0 = Ico (-vStar) 0 ×ˢ Icc 0 (2*R-vStar) := by
  obtain ⟨hf,-⟩ := bpGauge_diffeomorphism hΛ hvStar.1 hvStar.2 hd0 hD0
  apply Subset.antisymm
  · rintro q ⟨p,⟨hp,hpv⟩,rfl⟩
    have hpT := hd0.2.1 hp
    have hpu := (hD0 ▸ hp).2
    exact ⟨hf.mapsTo ⟨hpT.1,hpu⟩,sub_nonneg.mpr hpv,sub_le_sub_right hpT.2.2 _⟩
  · intro q hq
    have hi := hf.mapsTo_inv hq.1
    refine ⟨(incomingInverse r0 vStar q.1,q.2+vStar),⟨?_,?_⟩,?_⟩
    · rw [hD0]
      exact ⟨⟨hi.1,by linarith only [hi.2,hq.2.1],by linarith only [hq.2.2]⟩,hi.2⟩
    · change vStar ≤ q.2+vStar; linarith only [hq.2.1]
    · exact Prod.ext (hf.rightInvOn hq.1) (by dsimp [barMap]; ring)

end CriticalCollapse.BpChainB
