module

public import CriticalCollapse.Proofs.Bpx292.GaugeCovariance
public import CriticalCollapse.Proofs.BpChainA.BsSolution

@[expose] public section
namespace CriticalCollapse.BpChainB
open Set Filter Topology Bpx292

/-- BP-PERT-LOC,: the actual bar domain
is relatively open in the full exterior strip, including its initial edges. -/
theorem bar_domain_relatively_open {Λ R vStar : ℝ} (hΛ : Λ < 0)
    (hvStar : vStar ∈ Ioo 0 (2*R)) {datum data : ℝ → ℝ}
    {D0 D : Set (ℝ × ℝ)} {O0 r0 phi0 O r phi : ℝ × ℝ → ℝ}
    (hd0 : IsDevelopment 3 Λ R datum D0 O0 r0 phi0)
    (hD0 : D0 = {p ∈ domainOfDependence R | p.1 < vStar})
    (hd : IsDevelopment 3 Λ R data D O r phi)
    (hu : ∀ p ∈ D, p.1 < vStar) :
    ∃ U : Set (ℝ × ℝ), IsOpen U ∧
      barD r0 vStar D = U ∩ (Ico (-vStar) 0 ×ˢ Icc 0 (2*R-vStar)) := by
  obtain ⟨hf,-⟩ := bpGauge_diffeomorphism hΛ hvStar.1 hvStar.2 hd0 hD0
  let S := Ico (-vStar) 0 ×ˢ Icc 0 (2*R-vStar)
  let inv := fun q : ℝ × ℝ => (incomingInverse r0 vStar q.1,q.2+vStar)
  have hc : ContinuousOn inv S :=
    (hf.contDiffOn_inv.continuousOn.comp continuousOn_fst (fun _ h => h.1)).prodMk
      (continuousOn_snd.add continuousOn_const)
  obtain ⟨V,hV,hDV⟩ := hd.2.2.1
  obtain ⟨U,hU,hpre⟩ := continuousOn_iff'.mp hc V hV
  refine ⟨U,hU,?_⟩
  have hset : barD r0 vStar D = inv ⁻¹' V ∩ S := by
    apply Subset.antisymm
    · rintro q ⟨p,⟨hp,hpv⟩,rfl⟩
      have hpT := hd.2.1 hp
      have hpI : p.1 ∈ Ico 0 vStar := ⟨hpT.1,hu p hp⟩
      have hinv : inv (barMap r0 vStar p) = p := by
        dsimp only [inv,barMap]
        rw [hf.leftInvOn hpI,sub_add_cancel]
      refine ⟨?_,hf.mapsTo hpI,?_,?_⟩
      · change inv (barMap r0 vStar p) ∈ V
        rw [hinv]
        exact (hDV ▸ hp : p ∈ V ∩ domainOfDependence R).1
      · change 0 ≤ p.2-vStar
        exact sub_nonneg.mpr hpv
      · change p.2-vStar ≤ 2*R-vStar
        exact sub_le_sub_right hpT.2.2 _
    · intro q hq
      have hi := hf.mapsTo_inv hq.2.1
      have hT : inv q ∈ domainOfDependence R := by
        exact ⟨hi.1,by dsimp [inv]; linarith only [hi.2,hq.2.2.1],
          by dsimp [inv]; linarith only [hq.2.2.2]⟩
      refine ⟨inv q,⟨?_,?_⟩,?_⟩
      · rw [hDV]
        exact ⟨hq.1,hT⟩
      · change vStar ≤ q.2+vStar
        linarith only [hq.2.2.1]
      · exact Prod.ext (hf.rightInvOn hq.2.1) (by dsimp [inv,barMap]; ring)
  exact hset.trans hpre

/-- BP-PERT-LOC#exact-representations,:
commuting within-domain mixed derivatives is legitimate at every point of
the actual bar domain, including both closed initial cones. -/
theorem bar_domain_mem_closure_interior {Λ R vStar : ℝ} (hΛ : Λ < 0)
    (hvStar : vStar ∈ Ioo 0 (2*R)) {datum data : ℝ → ℝ}
    {D0 D : Set (ℝ × ℝ)} {O0 r0 phi0 O r phi : ℝ × ℝ → ℝ}
    (hd0 : IsDevelopment 3 Λ R datum D0 O0 r0 phi0)
    (hD0 : D0 = {p ∈ domainOfDependence R | p.1 < vStar})
    (hd : IsDevelopment 3 Λ R data D O r phi)
    (hu : ∀ p ∈ D, p.1 < vStar) :
    barD r0 vStar D ⊆ closure (interior (barD r0 vStar D)) := by
  obtain ⟨U,hU,hbar⟩ := bar_domain_relatively_open hΛ hvStar hd0 hD0 hd hu
  intro q hq
  rw [hbar] at hq ⊢
  have hdense := BpChainA.strip_mem_closure_interior (neg_lt_zero.mpr hvStar.1)
    (by linarith only [hvStar.2] : 0 < 2*R-vStar) hq.2
  have hh := hU.inter_closure ⟨hq.1,hdense⟩
  apply closure_mono _ hh
  exact interior_maximal (inter_subset_inter_right _ interior_subset)
    (hU.inter isOpen_interior)

/-- BP-PERT-LOC step 1,: a relatively open
strip containing a compact incoming segment contains a positive-height
closed rectangle over that entire segment, even when its two u endpoints coincide. -/
theorem strip_positive_rectangle {a b v1 : ℝ} {D : Set (ℝ × ℝ)}
    (hb : b ∈ Ico a 0) (hv1 : 0 < v1)
    (hrel : ∃ U : Set (ℝ × ℝ), IsOpen U ∧ D = U ∩ (Ico a 0 ×ˢ Icc 0 v1))
    (hline : ∀ u ∈ Icc a b, (u,(0 : ℝ)) ∈ D) :
    ∃ sigma ∈ Ioc 0 v1, Icc a b ×ˢ Icc 0 sigma ⊆ D := by
  obtain ⟨U,hU,hDU⟩ := hrel
  have hsub : Icc a b ×ˢ ({0} : Set ℝ) ⊆ U := by
    rintro ⟨u,v⟩ ⟨hu,hv⟩
    obtain rfl := mem_singleton_iff.mp hv
    exact (hDU ▸ hline u hu).1
  obtain ⟨V,W,-,hW,hV,h0,hVW⟩ := generalized_tube_lemma isCompact_Icc
    (isCompact_singleton (x := (0 : ℝ))) hU hsub
  have hn : W ∈ 𝓝 (0 : ℝ) := hW.mem_nhds (h0 (mem_singleton 0))
  obtain ⟨eps,heps,he⟩ := Metric.mem_nhds_iff.mp hn
  let sigma := min v1 (eps/2)
  have hs : 0 < sigma := lt_min hv1 (by linarith)
  refine ⟨sigma,⟨hs,min_le_left _ _⟩,?_⟩
  intro q hq
  rw [hDU]
  refine ⟨hVW ⟨hV hq.1,he ?_⟩,⟨hq.1.1,hq.1.2.trans_lt hb.2⟩,
    hq.2.1,hq.2.2.trans (min_le_left _ _)⟩
  rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_of_nonneg hq.2.1]
  exact hq.2.2.trans_lt ((min_le_right v1 (eps/2)).trans_lt (by linarith))

end CriticalCollapse.BpChainB
