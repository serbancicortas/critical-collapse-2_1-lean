module

public import CriticalCollapse.Proofs.Spn249.Owner
public import CriticalCollapse.Model.HasSpacelikeOnlySingularity

@[expose] public section
namespace CriticalCollapse.Bpx292
open Set Filter Topology Geom Sst246

/-- Graph node SPB-POS#u-e-lt-v-star, geometric
assembly: an empty central boundary excludes the degenerate full-width slice
interval. BP-ROOT#apply-B0E supplies precisely the displayed empty-boundary
premise in the positive branch. -/
theorem spbPos_uELt_of_inputs {Λ rIn vStar : ℝ} {φd : ℝ → ℝ}
    {D : Set (ℝ × ℝ)} {Ω2 r φ : ℝ × ℝ → ℝ}
    (hm : IsMaximalDevelopment 3 Λ rIn φd D Ω2 r φ) (hΛ : Λ < 0)
    (hb : centerEndpoint D = {(vStar, vStar)}) (hvr : vStar < 2 * rIn)
    (BP_ROOT_apply_B0E : centralSingularBoundary D = ∅)
    {uE : ℝ} (huE : 0 < uE ∧ uE ≤ vStar ∧
      {u | u ∈ Ico 0 vStar ∧ (u, 2 * rIn) ∈ D} = Ico 0 uE) :
    uE < vStar := by
  have hv := Spr247.tStar_pos hm.1 hb
  obtain ⟨hslice, uE', huE', -, -, htop, -⟩ := spbStruct hm hΛ hb hv hvr
  obtain ⟨uE0, -, huniq⟩ := hslice.2.1
  have he : uE' = uE := (huniq uE' huE').trans (huniq uE huE).symm
  subst uE'
  obtain ⟨β₀, hlim, -, -, -, hiff⟩ := hslice.2.2.2.2
  have hβ₀ : β₀ = vStar := hiff.mp BP_ROOT_apply_B0E
  rw [hβ₀] at hlim
  apply lt_of_le_of_ne huE.2.1
  intro he
  have htoplim : Tendsto (sliceBeta rIn D) (𝓝[<] vStar) (𝓝 (2 * rIn)) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [Ioo_mem_nhdsLT hv] with u hu
    exact (htop u hu.1.le (by rw [he]; exact hu.2.le) hu.2).symm
  have := tendsto_nhds_unique hlim htoplim
  linarith

/-- Graph nodes SPB-POS (S1-S4, Exhaustion) and SPB-PRED (P1-P5),
 and L.241-252: the landed structure,
achronality and radius-limit theorems discharge the frozen predicate as soon
as the centre endpoint and empty central boundary have been supplied.
The conclusion is the frozen predicate itself, with no local result carrier. -/
theorem spbPred_geometric_of_inputs {Λ rIn vStar : ℝ} {φd : ℝ → ℝ}
    {D : Set (ℝ × ℝ)} {Ω2 r φ : ℝ × ℝ → ℝ}
    (hm : IsMaximalDevelopment 3 Λ rIn φd D Ω2 r φ) (hΛ : Λ < 0)
    (hb : centerEndpoint D = {(vStar, vStar)}) (hvr : vStar < 2 * rIn)
    (BP_ROOT_apply_B0E : centralSingularBoundary D = ∅) :
    HasSpacelikeOnlySingularity rIn D r ∧
      closure D \ D = closure (singularBoundary rIn D) := by
  have hv := Spr247.tStar_pos hm.1 hb
  obtain ⟨hslice, uE, huE, hcont, -, htop, -, ⟨β₀, hlim, hbd⟩,
    hB, hIT, -, -, -, -⟩ := spbStruct hm hΛ hb hv hvr
  have hlt := spbPos_uELt_of_inputs hm hΛ hb hvr BP_ROOT_apply_B0E huE
  obtain ⟨β₀', hlim', -, -, -, hiff⟩ := hslice.2.2.2.2
  have hβ₀' : β₀' = vStar := hiff.mp BP_ROOT_apply_B0E
  have hβ₀ : β₀ = vStar := (tendsto_nhds_unique hlim hlim').trans hβ₀'
  rw [hβ₀] at hlim hbd
  have hbd' : closure D \ D = {(vStar, vStar)} ∪
      {q | uE ≤ q.1 ∧ q.1 < vStar ∧ q.2 = sliceBeta rIn D q.1} := by
    simpa using hbd
  have hBmem : ∀ u ∈ Ioo uE vStar,
      (u, sliceBeta rIn D u) ∈ singularBoundary rIn D := by
    intro u hu
    rw [hB]
    exact ⟨hu.1, hu.2, rfl⟩
  have hbcl : (vStar, vStar) ∈ closure (singularBoundary rIn D) := by
    apply mem_closure_of_tendsto (f := fun u : ℝ => (u, sliceBeta rIn D u))
      (b := 𝓝[<] vStar) ((tendsto_id.mono_left nhdsWithin_le_nhds).prodMk_nhds hlim)
    filter_upwards [Ioo_mem_nhdsLT hlt] with u hu
    exact hBmem u hu
  have hedgecl : (uE, sliceBeta rIn D uE) ∈ closure (singularBoundary rIn D) := by
    have hid : Tendsto (fun u : ℝ => u) (𝓝[>] uE) (𝓝[Ico 0 vStar] uE) := by
      apply tendsto_nhdsWithin_iff.mpr
      refine ⟨tendsto_id.mono_left nhdsWithin_le_nhds, ?_⟩
      filter_upwards [Ioo_mem_nhdsGT hlt] with u hu
      exact ⟨huE.1.le.trans hu.1.le, hu.2⟩
    have hβ := (hcont uE ⟨huE.1.le, hlt⟩).tendsto.comp hid
    apply mem_closure_of_tendsto (f := fun u : ℝ => (u, sliceBeta rIn D u))
      (b := 𝓝[>] uE) ((tendsto_id.mono_left nhdsWithin_le_nhds).prodMk_nhds hβ)
    filter_upwards [Ioo_mem_nhdsGT hlt] with u hu
    exact hBmem u hu
  have hexhaust : closure D \ D ⊆ closure (singularBoundary rIn D) := by
    intro q hq
    rw [hbd'] at hq
    rcases hq with hq | hq
    · exact (show q = (vStar, vStar) from hq) ▸ hbcl
    · rcases hq.1.lt_or_eq with hu | hu
      · exact subset_closure (hB ▸ (show uE < q.1 ∧ q.1 < vStar ∧
          q.2 = sliceBeta rIn D q.1 from ⟨hu, hq.2⟩))
      · have he : q = (uE, sliceBeta rIn D uE) :=
          Prod.ext hu.symm (by simpa [hu] using hq.2.2)
        exact he ▸ hedgecl
  have hclosed : IsClosed (closure D \ D) := by
    obtain ⟨U, hU, hDU⟩ := hm.1.2.2.1
    have hclT : closure D ⊆ domainOfDependence rIn :=
      closure_minimal hm.1.2.1 (isClosed_domainOfDependence rIn)
    have he : closure D \ D = closure D ∩ Uᶜ := by
      ext q
      constructor
      · rintro ⟨hq, hnot⟩
        exact ⟨hq, fun hu => hnot (hDU ▸ (show q ∈ U ∩ domainOfDependence rIn from ⟨hu, hclT hq⟩))⟩
      · rintro ⟨hq, hnot⟩
        exact ⟨hq, fun hd => hnot ((hDU ▸ hd : q ∈ U ∩ domainOfDependence rIn).1)⟩
    rw [he]
    exact isClosed_closure.inter hU.isClosed_compl
  have heq : closure D \ D = closure (singularBoundary rIn D) :=
    subset_antisymm hexhaust (closure_minimal (fun q hq => hq.1) hclosed)
  have hne : (singularBoundary rIn D).Nonempty :=
    ⟨((uE + vStar) / 2, sliceBeta rIn D ((uE + vStar) / 2)),
      hBmem _ ⟨by linarith, by linarith⟩⟩
  refine ⟨⟨BP_ROOT_apply_B0E, hne, (Spr247.spbAch hm hΛ hb hvr).1, ?_, hexhaust⟩, heq⟩
  intro q hq
  apply Spn249.spbR0_tendsto hm hΛ hb hvr q
  rw [hbd'] at hq
  rcases hq with hq | hq
  · exact Or.inr (hb ▸ hq)
  · apply Or.inl
    rcases hq.1.lt_or_eq with hu | hu
    · exact Or.inl (hB ▸ (show uE < q.1 ∧ q.1 < vStar ∧
        q.2 = sliceBeta rIn D q.1 from ⟨hu, hq.2⟩))
    · apply Or.inr
      rw [hIT]
      refine ⟨hq, ?_⟩
      have hfs := hm.1.2.1
      have hqbd : q ∈ closure D \ D := hbd'.symm ▸ Or.inr hq
      have hqT : q ∈ domainOfDependence rIn :=
        closure_minimal hfs (isClosed_domainOfDependence rIn) hqbd.1
      exact ⟨hqT, by rw [hq.2.2, ← hu]; exact htop uE huE.1.le le_rfl hlt⟩

end CriticalCollapse.Bpx292
