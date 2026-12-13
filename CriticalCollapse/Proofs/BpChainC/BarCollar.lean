module

public import CriticalCollapse.Proofs.BpChainC.BarDomain
public import CriticalCollapse.Proofs.BpChainC.CriterionApplication
public import CriticalCollapse.Proofs.BpChainC.BootstrapCompactness

@[expose] public section
namespace CriticalCollapse.BpChainC
open Set Filter Topology Bpx292

/-- BP-PERT#openness-closedness-existence,:
compactness of the actual top edge and relative openness of the original
development extend a contained bar rectangle to a larger height. -/
theorem bar_box_height_extension {Λ R vStar uTop w : ℝ} (hΛ : Λ < 0)
    (hvStar : vStar ∈ Ioo 0 (2*R)) {φ₀ datum : ℝ → ℝ}
    {D₀ D : Set (ℝ × ℝ)} {Ω0 r0 φ0Dev O r phi : ℝ × ℝ → ℝ}
    (hm0 : IsMaximalDevelopment 3 Λ R φ₀ D₀ Ω0 r0 φ0Dev)
    (hD₀Dom : D₀ = {q ∈ domainOfDependence R | q.1 < vStar})
    (hd : IsDevelopment 3 Λ R datum D O r phi)
    (hDu : ∀ q ∈ D, q.1 < vStar) (huTop : uTop ∈ Ico (-vStar) 0)
    (hw : 0 ≤ w) (hwTop : w < 2*R-vStar)
    (hbox : Icc (-vStar) uTop ×ˢ Icc 0 w ⊆ barD r0 vStar D) :
    ∃ w' ∈ Ioc w (2*R-vStar), Icc (-vStar) uTop ×ˢ Icc 0 w' ⊆ barD r0 vStar D := by
  obtain ⟨hf,-⟩ := bpGauge_diffeomorphism hΛ hvStar.1 hvStar.2 hm0.1 hD₀Dom
  obtain ⟨U,hU,hDU⟩ := hd.2.2.1
  let I := Icc (-vStar) uTop
  have hI : I ⊆ Ico (-vStar) 0 := fun u hu => ⟨hu.1,hu.2.trans_lt huTop.2⟩
  let Fi : C(I,ℝ) := ⟨fun u => incomingInverse r0 vStar u,
    (hf.contDiffOn_inv.continuousOn.mono hI).domRestrict⟩
  obtain ⟨F,hF⟩ := Fi.exists_restrict_eq isCompact_Icc.isClosed
  have hFeq : ∀ u ∈ I, F u = incomingInverse r0 vStar u := by
    intro u hu
    exact congrArg (fun H : C(I,ℝ) => H ⟨u,hu⟩) hF
  let G := {q : ℝ × ℝ | (F q.1,q.2+vStar) ∈ U}
  have hG : IsOpen G := hU.preimage (by fun_prop : Continuous (fun q : ℝ × ℝ => (F q.1,q.2+vStar)))
  have hedge : Icc (-vStar) uTop ×ˢ {w} ⊆ G := by
    rintro ⟨u,t⟩ ⟨hu,ht⟩
    have ht' : t=w := ht
    subst t
    have hp := (barPoint_mem hΛ hvStar hm0 hD₀Dom hDu hd.2.1 (hbox ⟨hu,hw,le_rfl⟩)).1
    change (F u,w+vStar) ∈ U
    rw [hFeq u hu]
    rw [hDU] at hp
    exact hp.1
  obtain ⟨v,hv,hband⟩ := bpPert_compact_top_extension hG hedge
  let w' := min v ((w+(2*R-vStar))/2)
  have hw' : w < w' := lt_min hv (by linarith)
  have hcap : w' ≤ 2*R-vStar := (min_le_right _ _).trans (by linarith)
  refine ⟨w',⟨hw',hcap⟩,?_⟩
  intro q hq
  by_cases hqw : q.2 ≤ w
  · exact hbox ⟨hq.1,hq.2.1,hqw⟩
  · have hqG := hband ⟨hq.1,(not_le.mp hqw).le,hq.2.2.trans (min_le_left _ _)⟩
    change (F q.1,q.2+vStar) ∈ U at hqG
    rw [hFeq q.1 hq.1] at hqG
    have hqu := hf.mapsTo_inv (hI hq.1)
    have hqT : (incomingInverse r0 vStar q.1,q.2+vStar) ∈ domainOfDependence R :=
      ⟨hqu.1,by linarith [hqu.2,hq.2.1],by linarith [hq.2.2.trans hcap]⟩
    refine ⟨(incomingInverse r0 vStar q.1,q.2+vStar),⟨?_,by dsimp; linarith [hq.2.1]⟩,?_⟩
    · rw [hDU]
      exact ⟨hqG,hqT⟩
    · simp only [barMap,hf.rightInvOn (hI hq.1),add_sub_cancel_right,Prod.mk.eta]

/-- BP-PERT#openness-closedness-existence, L.643-649: continuity of
the actual outgoing derivative preserves regularity in a common higher box.
The input carrier is the actual C3 solution in the bar gauge. -/
theorem bar_regular_box_height_extension {Λ R vStar uTop w : ℝ} (hΛ : Λ < 0)
    (hvStar : vStar ∈ Ioo 0 (2*R)) {φ₀ datum : ℝ → ℝ}
    {D₀ D : Set (ℝ × ℝ)} {Ω0 r0 φ0Dev O r phi : ℝ × ℝ → ℝ}
    (hm0 : IsMaximalDevelopment 3 Λ R φ₀ D₀ Ω0 r0 φ0Dev)
    (hD₀Dom : D₀ = {q ∈ domainOfDependence R | q.1 < vStar})
    (hd : IsDevelopment 3 Λ R datum D O r phi)
    (hDu : ∀ q ∈ D, q.1 < vStar) (huTop : uTop ∈ Ico (-vStar) 0)
    (hw : 0 ≤ w) (hwTop : w < 2*R-vStar)
    (hs : IsDoubleNullSolution 3 Λ (barD r0 vStar D) (barO r0 vStar O)
      (barPull r0 vStar r) (barPull r0 vStar phi))
    (hbox : Icc (-vStar) uTop ×ˢ Icc 0 w ⊆ barD r0 vStar D)
    (hreg : ∀ q ∈ Icc (-vStar) uTop ×ˢ Icc 0 w,
      0 < partialV (barD r0 vStar D) (barPull r0 vStar r) q) :
    ∃ w' ∈ Ioc w (2*R-vStar),
      Icc (-vStar) uTop ×ˢ Icc 0 w' ⊆ barD r0 vStar D ∧
      ∀ q ∈ Icc (-vStar) uTop ×ˢ Icc 0 w',
        0 < partialV (barD r0 vStar D) (barPull r0 vStar r) q := by
  obtain ⟨wBig,hwBig,hbig⟩ := bar_box_height_extension hΛ hvStar hm0 hD₀Dom hd hDu huTop hw hwTop hbox
  let S := Icc (-vStar) uTop ×ˢ Icc 0 wBig
  let dv := partialV (barD r0 vStar D) (barPull r0 vStar r)
  have hc : ContinuousOn dv S := (DoubleNull.contDiffOn_partialV (n := 0)
    (hs.2.2.2.1.of_le (by norm_num)) hs.2.1).continuousOn.mono hbig
  let Fi : C(S,ℝ) := ⟨fun q => dv q,hc.domRestrict⟩
  obtain ⟨F,hF⟩ := Fi.exists_restrict_eq (isCompact_Icc.prod isCompact_Icc).isClosed
  have hFeq : EqOn F dv S := by
    intro q hq
    exact congrArg (fun H : C(S,ℝ) => H ⟨q,hq⟩) hF
  let G := {q : ℝ × ℝ | 0 < F q}
  have hG : IsOpen G := isOpen_lt continuous_const F.continuous
  have hedge : Icc (-vStar) uTop ×ˢ {w} ⊆ G := by
    rintro ⟨u,t⟩ ⟨hu,ht⟩
    have ht' : t=w := ht
    subst t
    change 0 < F (u,w)
    rw [hFeq ⟨hu,hw,hwBig.1.le⟩]
    exact hreg (u,w) ⟨hu,hw,le_rfl⟩
  obtain ⟨v,hv,hband⟩ := bpPert_compact_top_extension hG hedge
  let w' := min v wBig
  have hw' : w < w' := lt_min hv hwBig.1
  have hcap : w' ≤ wBig := min_le_right _ _
  refine ⟨w',⟨hw',hcap.trans hwBig.2⟩,?_,?_⟩
  · exact fun q hq => hbig ⟨hq.1,hq.2.1,hq.2.2.trans hcap⟩
  · intro q hq
    by_cases hqw : q.2 ≤ w
    · exact hreg q ⟨hq.1,hq.2.1,hqw⟩
    · have hh := hband ⟨hq.1,(not_le.mp hqw).le,hq.2.2.trans (min_le_left _ _)⟩
      change 0 < F q at hh
      rwa [hFeq ⟨hq.1,hq.2.1,hq.2.2.trans hcap⟩] at hh

end CriticalCollapse.BpChainC
