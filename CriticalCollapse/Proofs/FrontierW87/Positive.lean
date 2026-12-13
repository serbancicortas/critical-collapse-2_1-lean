module

public import CriticalCollapse.Proofs.FrontierW84.Reduction
public import CriticalCollapse.Proofs.BpChainC.ClosedBoundary
public import CriticalCollapse.Proofs.BpChainC.ClosedInstability
public import CriticalCollapse.Proofs.Geom.Slice
public import CriticalCollapse.Proofs.Sst246.Struct
public import CriticalCollapse.Proofs.FrontierBP.SpacelikeEndpoint
public import CriticalCollapse.Proofs.Spr247.Graph
public import CriticalCollapse.Proofs.Spr247.Ach
public import CriticalCollapse.Proofs.Spn249.Owner
public import CriticalCollapse.Proofs.Tn234.TrappedNbhd

@[expose] public section
namespace CriticalCollapse.FrontierW87
open Set Filter Topology B0 B0x287 B0ChainB Bpx292 Elem FrontierBP Geom
set_option autoImplicit false

/-- Graph node SPB-POS: every positive
member of the fixed B0 family has a nonempty strictly achronal singular
arc. The arc and its two endpoints exhaust the boundary. The radius tends
to zero throughout that boundary, with trapping near the off-centre
points and accumulation of trapped points at the centre. -/
theorem spbPos {n : ℕ} (hn : 4 ≤ n) {Λ : ℝ} (hΛ : Λ < 0)
    {κ C C_I uIn V0 : ℝ} (huIn : uIn < 0) {Ωb rb φb : ℝ × ℝ → ℝ}
    (hbg : IsB0Background n Λ κ C C_I uIn V0 Ωb rb φb)
    {Vflat : ℝ} (hVflat : Vflat ∈ Ioc 0 V0) :
    let rIn := gaugeF uIn rb Vflat / 2
    let vStar := gaugeF uIn rb 0
    let φ₀ := initialScalar n uIn V0 rb φb
    ∀ lam : ℝ, 0 < lam →
    ∀ (D : Set (ℝ × ℝ)) (Ω r φ : ℝ × ℝ → ℝ),
      IsMaximalDevelopment 3 Λ rIn (phiLam φ₀ vStar lam) D Ω r φ →
      centralSingularBoundary D = ∅ ∧
      ∃ uE ∈ Ioo 0 vStar,
        ((singularBoundary rIn D).Nonempty ∧
          singularBoundary rIn D = {q | uE < q.1 ∧ q.1 < vStar ∧ q.2 = sliceBeta rIn D q.1}) ∧
        (∀ q ∈ singularBoundary rIn D, ∀ q' ∈ singularBoundary rIn D, q ≠ q' →
          (q.1 - q'.1) * (q.2 - q'.2) < 0) ∧
        (∀ q ∈ closure D \ D, Tendsto r (𝓝[D] q) (𝓝 0)) ∧
        (∃ f : ℝ → ℝ,
          singularBoundary rIn D = {q | vStar < q.2 ∧ q.2 < 2 * rIn ∧ q.1 = f q.2} ∧
          ContinuousOn f (Ioc vStar (2 * rIn)) ∧ StrictAntiOn f (Ioc vStar (2 * rIn)) ∧
          BijOn f (Ioc vStar (2 * rIn)) (Ico uE vStar) ∧
          f (2 * rIn) = uE ∧ Tendsto f (𝓝[>] vStar) (𝓝 vStar)) ∧
        (((closure D \ D) ∩ {q | q ∈ domainOfDependence rIn ∧ q.2 = 2 * rIn}) =
            {(uE, 2 * rIn)} ∧
          IsFirstSingularPoint rIn D (uE, 2 * rIn) ∧
          Tendsto r (𝓝[D] (uE, 2 * rIn)) (𝓝 0) ∧
          (uE, 2 * rIn) ∈ closure (singularBoundary rIn D)) ∧
        (closure D \ D = singularBoundary rIn D ∪ {(vStar, vStar)} ∪ {(uE, 2 * rIn)} ∧
          closure D \ D = closure (singularBoundary rIn D)) ∧
        ((∀ q ∈ closure D \ (D ∪ centerEndpoint D),
          ∃ ε > 0, ∀ p ∈ D, dist p q < ε → partialV D r p < 0) ∧
          (vStar, vStar) ∈ closure {p ∈ D | partialV D r p < 0}) := by
  intro rIn vStar φ₀ lam hlam D Ω r φ hm
  have hsol := hbg.1
  have hext := hbg.2.2.1
  have hmain := B0ChainC.b0Main_of_inputs hn hΛ huIn hVflat hsol hext
  have hred := FrontierW84.bpRed hn hΛ huIn hsol hext hVflat lam D Ω r φ hm
  have hb : centerEndpoint D = {(vStar, vStar)} := hred.2.1.2.2.1
  have hv := Spr247.tStar_pos hm.1 hb
  have hvTop := hred.2.1.2.2.2.2.1
  have hrange : vStar ∈ Ioo 0 (2 * rIn) := ⟨hv, hvTop⟩
  have hline : ∀ u, 0 ≤ u → u < vStar → (u, vStar) ∈ D :=
    fun u hu0 hu => (hred.2.2.2 u ⟨hu0, hu⟩).1
  have hblow := (b0Blowup_fromSolution_of_inputs hn hΛ huIn hsol hext
    (hVflat.1.trans_le hVflat.2)).2
  have hmass := (bpCone_mLimitOne hn hΛ huIn hbg hVflat).2.2
  have hnotrap := B0ChainC.b0Notrap_of_inputs hn hΛ huIn hVflat hsol hext
  have hEmpty := (BpChainC.bpRoot_applyB0E_closed Λ hΛ rIn vStar hrange φ₀ hmain.1.2
    (gaugeD rIn vStar) (gaugeLapse n uIn V0 Ωb rb) (gaugeRadius n uIn V0 rb)
    (gaugeScalar n uIn V0 rb φb) rfl hmain.2.1 hnotrap hblow hmass
    lam hlam D Ω r φ hm).1
  have hm5 : IsMaximalDevelopment 3 Λ rIn (BpChainC.General.phiLam 5 φ₀ vStar lam) D Ω r φ :=
    hm
  have hacc := (BpChainC.General.bpInst_closed (by norm_num : 2 ≤ (5 : ℕ)) hΛ hrange
    hmain.2.1 rfl hnotrap hblow hmass lam (ne_of_gt hlam) hm5).2
  have hslice := spbSlice_sliceStructure hm.1 hb hvTop hline
  obtain ⟨-, uE, huE, hcont, -, htop, -, ⟨β₀, hlim, hbd⟩, hB, -,
    hEdgePart, -, hfirst, -⟩ := Sst246.spbStruct hm hΛ hb hv hvTop
  have huESup : sSup {u | u ∈ Ico 0 vStar ∧ (u, 2 * rIn) ∈ D} = uE := by
    rw [huE.2.2, csSup_Ico huE.1]
  have hlt : uE < vStar := huESup ▸ spbPos_uELtVStar hn hΛ huIn hbg hVflat lam hlam D Ω r φ hm
  obtain ⟨βSlice, hlimSlice, -, -, -, hiff⟩ := hslice.2.2.2.2
  have hβSlice : βSlice = vStar := hiff.mp hEmpty
  have hβ₀ : β₀ = vStar := (tendsto_nhds_unique hlim hlimSlice).trans hβSlice
  rw [hβ₀] at hlim hbd
  have hbd' : closure D \ D = {(vStar, vStar)} ∪
      {q | uE ≤ q.1 ∧ q.1 < vStar ∧ q.2 = sliceBeta rIn D q.1} := by
    simpa using hbd
  have hβEdge : sliceBeta rIn D uE = 2 * rIn := htop uE huE.1.le le_rfl hlt
  have hBmem (u : ℝ) (hu : u ∈ Ioo uE vStar) :
      (u, sliceBeta rIn D u) ∈ singularBoundary rIn D := by
    rw [hB]
    exact ⟨hu.1, hu.2, rfl⟩
  obtain ⟨uMid, huMid⟩ := nonempty_Ioo.mpr hlt
  have hBnonempty : (singularBoundary rIn D).Nonempty := ⟨_, hBmem uMid huMid⟩
  obtain ⟨βGraph, hlimGraph, f, hbij, hfcont, hfanti, hfleft, hfright, hG, hflim⟩ :=
    Spr247.spbGraph hm hΛ hb hvTop huE hlt
  have hβGraph : βGraph = vStar := tendsto_nhds_unique hlimGraph hlim
  subst βGraph
  have hfEdge : f (2 * rIn) = uE := by
    simpa only [hβEdge] using hfleft uE ⟨le_rfl, hlt⟩
  have hgraph : singularBoundary rIn D =
      {q | vStar < q.2 ∧ q.2 < 2 * rIn ∧ q.1 = f q.2} := by
    ext q
    constructor
    · intro hq
      have hqB := hB ▸ hq
      have hqG : q ∈ {q | uE ≤ q.1 ∧ q.1 < vStar ∧ q.2 = sliceBeta rIn D q.1} :=
        ⟨hqB.1.le, hqB.2⟩
      rw [hG] at hqG
      obtain ⟨v, hvI, hvq⟩ := hqG
      have hqv : q.2 = v := (congrArg Prod.snd hvq).symm
      exact ⟨hqv ▸ hvI.1, hq.2.2.2, by rw [hqB.2.2, hfleft q.1 ⟨hqB.1.le, hqB.2.1⟩]⟩
    · rintro ⟨hqv, hqtop, hqu⟩
      have hvI : q.2 ∈ Ioc vStar (2 * rIn) := ⟨hqv, hqtop.le⟩
      have hfu := hbij.mapsTo hvI
      have hfuE : uE < f q.2 := by
        rw [← hfEdge]
        exact hfanti hvI ⟨hvTop, le_rfl⟩ hqtop
      rw [hB]
      exact ⟨hqu ▸ hfuE, hqu ▸ hfu.2, by rw [hqu, hfright q.2 hvI]⟩
  have hEdge : ((closure D \ D) ∩ {q | q ∈ domainOfDependence rIn ∧ q.2 = 2 * rIn}) =
      {(uE, 2 * rIn)} := by
    rw [← hEdgePart hlt, hEmpty, empty_union, hb]
    ext q
    refine ⟨fun hq => ⟨hq, ?_⟩, fun hq => hq.1⟩
    rintro (rfl : q = (vStar, vStar))
    exact hvTop.ne hq.2.2
  have hEdgeBd : (uE, 2 * rIn) ∈ closure D \ D :=
    (hEdge.symm ▸ mem_singleton (uE, 2 * rIn)).1
  have hdecomp : closure D \ D =
      singularBoundary rIn D ∪ {(vStar, vStar)} ∪ {(uE, 2 * rIn)} := by
    rw [hbd', hB]
    ext q
    constructor
    · rintro (hcentre | hq)
      · exact Or.inl (Or.inr hcentre)
      · rcases hq.1.lt_or_eq with hu | hu
        · exact Or.inl (Or.inl ⟨hu, hq.2⟩)
        · exact Or.inr (Prod.ext hu.symm (by simpa [← hu, hβEdge] using hq.2.2))
    · rintro ((hq | hcentre) | hq)
      · exact Or.inr ⟨hq.1.le, hq.2⟩
      · exact Or.inl hcentre
      · have he : q = (uE, 2 * rIn) := hq
        subst q
        exact Or.inr ⟨le_rfl, hlt, hβEdge.symm⟩
  have hRadius : ∀ q ∈ closure D \ D, Tendsto r (𝓝[D] q) (𝓝 0) := by
    intro q hq
    apply Spn249.spbR0_tendsto hm hΛ hb hvTop q
    rw [hEdgePart hlt, hb]
    rw [hdecomp] at hq
    rcases hq with (hq | hq) | hq
    · exact Or.inl (Or.inl hq)
    · exact Or.inr hq
    · exact Or.inl (Or.inr hq)
  have hcentreCl : (vStar, vStar) ∈ closure (singularBoundary rIn D) := by
    apply mem_closure_of_tendsto (f := fun u : ℝ => (u, sliceBeta rIn D u))
      (b := 𝓝[<] vStar) ((tendsto_id.mono_left nhdsWithin_le_nhds).prodMk_nhds hlim)
    filter_upwards [Ioo_mem_nhdsLT hlt] with u hu
    exact hBmem u hu
  have hEdgeCl : (uE, 2 * rIn) ∈ closure (singularBoundary rIn D) := by
    rw [← hβEdge]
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
  have hclT : closure D ⊆ domainOfDependence rIn :=
    closure_minimal hm.1.2.1 (isClosed_domainOfDependence rIn)
  have hclosed : IsClosed (closure D \ D) := by
    obtain ⟨U, hU, hDU⟩ := hm.1.2.2.1
    have hboundary : closure D \ D = closure D \ U := by
      ext q
      have hmem (hq : q ∈ closure D) : q ∈ D ↔ q ∈ U := by
        rw [hDU]
        exact ⟨fun h => h.1, fun hu => ⟨hu, hclT hq⟩⟩
      exact ⟨fun ⟨hq, hnot⟩ => ⟨hq, fun hu => hnot ((hmem hq).2 hu)⟩,
        fun ⟨hq, hnot⟩ => ⟨hq, fun hd => hnot ((hmem hq).1 hd)⟩⟩
    rw [hboundary]
    exact isClosed_closure.sdiff hU
  have hexhaust : closure D \ D = closure (singularBoundary rIn D) := by
    refine subset_antisymm ?_ (closure_minimal (fun _ hq => hq.1) hclosed)
    rw [hdecomp]
    rintro q ((hq | hq) | hq)
    · exact subset_closure hq
    · exact (show q = (vStar, vStar) from hq) ▸ hcentreCl
    · exact (show q = (uE, 2 * rIn) from hq) ▸ hEdgeCl
  refine ⟨hEmpty, uE, ⟨huE.1, hlt⟩, ⟨hBnonempty, hB⟩,
    (Spr247.spbAch hm hΛ hb hvTop).1, hRadius,
    ⟨f, hgraph, hfcont, hfanti, hbij, hfEdge, (hflim rfl).2⟩,
    ⟨hEdge, hfirst _ ⟨le_rfl, hlt, hβEdge.symm⟩, hRadius _ hEdgeBd, hEdgeCl⟩,
    ⟨hdecomp, hexhaust⟩, ?_, hacc⟩
  intro q hq
  have hqD : q ∉ D := fun hd => hq.2 (Or.inl hd)
  have hqu : q.1 < vStar := by
    have hqBd : q ∈ closure D \ D := ⟨hq.1, hqD⟩
    rw [hbd'] at hqBd
    rcases hqBd with hqCentre | hqGraph
    · exact (hq.2 (Or.inr (hb ▸ hqCentre))).elim
    · exact hqGraph.2.1
  obtain ⟨x, -, -, hx1, hx2, -, htrap⟩ :=
    Tn234.spbTn_trappedNeighbourhood hm hΛ hb hv hvTop q ⟨hclT hq.1, hqD⟩ hqu
  refine ⟨min (q.1 - x.1) (q.2 - x.2), lt_min (sub_pos.mpr hx1) (sub_pos.mpr hx2), ?_⟩
  intro p hp hdist
  rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, max_lt_iff, lt_min_iff, lt_min_iff] at hdist
  exact htrap p hp (by linarith [(abs_lt.mp hdist.1.1).1])
    (by linarith [(abs_lt.mp hdist.2.2).1])

end CriticalCollapse.FrontierW87
