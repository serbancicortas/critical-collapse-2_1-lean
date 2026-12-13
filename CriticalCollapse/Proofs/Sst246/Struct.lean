module

public import CriticalCollapse.Proofs.Nf243.NoFlat
public import CriticalCollapse.Proofs.Geom2.BoundaryBelowTStar
public import CriticalCollapse.Model.SingularBoundary

@[expose] public section

namespace CriticalCollapse.Sst246
open Set Filter Topology Geom Spb235 Ms237 Nf243

/-- Graph node SPB-STRUCT: the structure theorem.
Standing setting `Λ < 0 D` is a maximal classical `C³`
development (`IsMaximalDevelopment 3`) with `b_Γ = {(t*,t*)}`, `0 < t* < 2 r_in`.
Conclusion (source order): SPB-SLICE holds (parts (a)-(e), written out), and with `u_e ∈ (0,t*]` the
number of SPB-SLICE(b): `β` is continuous on `[0,t*)`, strictly decreasing on `[u_e,t*)`,
`β(u) = 2 r_in` for `u ≤ u_e`; and
(a) `D = (T ∩ {u < u_e}) ∪ {(u,v) ∈ T : u_e ≤ u < t*, v < β(u)}`;
(b) `closure(D) \ D = {b_Γ} ∪ 𝓑₀ ∪ G`, `G := {(u,β(u)) : u_e ≤ u < t*}`,
`𝓑₀ = {t*} × (t*,β₀]`, `β₀ = lim_{u ↑ t*} β(u)`;
(c) `𝓑 = {(u,β(u)) : u_e < u < t*}` and `𝓘_T = G ∩ I_T` equals `{(u_e,2 r_in)}` if `u_e < t*` and
is empty if `u_e = t*` (`𝓘_T := ((closure D \ D) ∩ I_T) \ (𝓑₀ ∪ b_Γ)`, L.0.2; `I_T = {v = 2 r_in} ∩ T`);
(d) every point of `G` is a first singular point and no point of `𝓑₀` is. -/
theorem spbStruct {Λ rIn : ℝ} {φd : ℝ → ℝ} {D : Set (ℝ × ℝ)}
    {Ω2 r φ : ℝ × ℝ → ℝ} (hm : IsMaximalDevelopment 3 Λ rIn φd D Ω2 r φ) (hΛ : Λ < 0)
    {tS : ℝ} (hb : centerEndpoint D = {((tS, tS) : ℝ × ℝ)}) (h0 : 0 < tS)
    (htS : tS < 2 * rIn) :
    -- SPB-SLICE (a)
    ((D ⊆ {q | q.1 < tS} ∧
      (∀ u, 0 ≤ u → u < tS →
        ({v | ((u, v) : ℝ × ℝ) ∈ D} = Set.Icc u (2 * rIn) ∧ sliceBeta rIn D u = 2 * rIn) ∨
        ({v | ((u, v) : ℝ × ℝ) ∈ D} = Set.Ico u (sliceBeta rIn D u) ∧
          tS < sliceBeta rIn D u ∧ sliceBeta rIn D u ≤ 2 * rIn)) ∧
      AntitoneOn (sliceBeta rIn D) (Set.Ico 0 tS)) ∧
    -- (b)
    (∃! uE : ℝ, 0 < uE ∧ uE ≤ tS ∧
      {u | u ∈ Set.Ico 0 tS ∧ ((u, 2 * rIn) : ℝ × ℝ) ∈ D} = Set.Ico 0 uE) ∧
    -- (c)
    (∀ u₀, 0 ≤ u₀ → u₀ < tS → ContinuousWithinAt (sliceBeta rIn D) (Set.Ici u₀) u₀) ∧
    -- (d)
    ((∀ u, 0 < u → u < tS →
      Filter.Tendsto (sliceBeta rIn D) (nhdsWithin u (Set.Iio u))
        (nhds (sliceBetaLeft rIn D u)) ∧ sliceBeta rIn D u ≤ sliceBetaLeft rIn D u) ∧
      sliceBetaLeft rIn D 0 = sliceBeta rIn D 0 ∧ sliceBeta rIn D 0 = 2 * rIn ∧
      closure D ∩ {q | q.1 < tS} =
        {q | q ∈ domainOfDependence rIn ∧ q.1 < tS ∧ q.2 ≤ sliceBetaLeft rIn D q.1}) ∧
    -- (e)
    (∃ β₀ : ℝ, Filter.Tendsto (sliceBeta rIn D) (nhdsWithin tS (Set.Iio tS)) (nhds β₀) ∧
      tS ≤ β₀ ∧ β₀ ≤ 2 * rIn ∧
      centralSingularBoundary D = {tS} ×ˢ Set.Ioc tS β₀ ∧
      (centralSingularBoundary D = ∅ ↔ β₀ = tS))) ∧
    ∃ uE : ℝ, (0 < uE ∧ uE ≤ tS ∧
        {u | u ∈ Set.Ico 0 tS ∧ ((u, 2 * rIn) : ℝ × ℝ) ∈ D} = Set.Ico 0 uE) ∧
      ContinuousOn (sliceBeta rIn D) (Set.Ico 0 tS) ∧
      StrictAntiOn (sliceBeta rIn D) (Set.Ico uE tS) ∧
      (∀ u, 0 ≤ u → u ≤ uE → u < tS → sliceBeta rIn D u = 2 * rIn) ∧
      -- (a)
      D = ({q | q ∈ domainOfDependence rIn ∧ q.1 < uE} ∪
        {q | q ∈ domainOfDependence rIn ∧ uE ≤ q.1 ∧ q.1 < tS ∧ q.2 < sliceBeta rIn D q.1}) ∧
      -- (b)
      (∃ β₀ : ℝ, Filter.Tendsto (sliceBeta rIn D) (nhdsWithin tS (Set.Iio tS)) (nhds β₀) ∧
        closure D \ D = {((tS, tS) : ℝ × ℝ)} ∪ ({tS} ×ˢ Set.Ioc tS β₀) ∪
          {q | uE ≤ q.1 ∧ q.1 < tS ∧ q.2 = sliceBeta rIn D q.1}) ∧
      -- (c)
      (singularBoundary rIn D = {q | uE < q.1 ∧ q.1 < tS ∧ q.2 = sliceBeta rIn D q.1}) ∧
      (((closure D \ D) ∩ {q | q ∈ domainOfDependence rIn ∧ q.2 = 2 * rIn}) \
          (centralSingularBoundary D ∪ centerEndpoint D) =
        {q | uE ≤ q.1 ∧ q.1 < tS ∧ q.2 = sliceBeta rIn D q.1} ∩
          {q | q ∈ domainOfDependence rIn ∧ q.2 = 2 * rIn}) ∧
      (uE < tS →
        ((closure D \ D) ∩ {q | q ∈ domainOfDependence rIn ∧ q.2 = 2 * rIn}) \
          (centralSingularBoundary D ∪ centerEndpoint D) = {((uE, 2 * rIn) : ℝ × ℝ)}) ∧
      (uE = tS →
        ((closure D \ D) ∩ {q | q ∈ domainOfDependence rIn ∧ q.2 = 2 * rIn}) \
          (centralSingularBoundary D ∪ centerEndpoint D) = ∅) ∧
      -- (d)
      (∀ q ∈ {q : ℝ × ℝ | uE ≤ q.1 ∧ q.1 < tS ∧ q.2 = sliceBeta rIn D q.1},
        IsFirstSingularPoint rIn D q) ∧
      (∀ q ∈ centralSingularBoundary D, ¬ IsFirstSingularPoint rIn D q) := by
  classical
  have hd := hm.1
  have hline := hline_of_max hm hΛ hb
  have hslice := spbSlice_sliceStructure hd hb htS hline
  have hslice' := hslice
  obtain ⟨⟨hA1, hsl, hanti⟩, ⟨uE, huE, huniq⟩, hrc, ⟨hDleft, -, -, -⟩,
    ⟨β₀, hlim, htβ, hβ₀, hcent, -⟩⟩ := hslice
  obtain ⟨uE', huE', -, hbd, -, -⟩ := Geom2.spbBdry0_boundaryBelowTStar hd hb htS hline
  have huu : uE = uE' := (huniq uE' huE').symm
  subst huu
  obtain ⟨hleft, hjump, hcont⟩ := spbNojump hm hΛ hb h0 htS
  have hDT : D ⊆ domainOfDependence rIn := hd.2.1
  have hpos := huE.1
  have hEt := huE.2.1
  -- membership of the top edge
  have hmemU : ∀ u, 0 ≤ u → u < tS → (((u, 2 * rIn) : ℝ × ℝ) ∈ D ↔ u < uE) := by
    intro u hu0 hut
    have h := Set.ext_iff.1 huE.2.2 u
    simp only [mem_ofPred_eq, mem_Ico] at h
    constructor
    · intro hD; exact (h.1 ⟨⟨hu0, hut⟩, hD⟩).2
    · intro hu; exact (h.2 ⟨hu0, hu⟩).2
  have hβtop : ∀ u, 0 ≤ u → u < uE → sliceBeta rIn D u = 2 * rIn := by
    intro u hu0 hu
    have h := (hmemU u hu0 (lt_of_lt_of_le hu hEt)).2 hu
    unfold sliceBeta
    simp [h]
  have hDlt : ∀ u v, 0 ≤ u → u < uE → (((u, v) : ℝ × ℝ) ∈ D ↔ u ≤ v ∧ v ≤ 2 * rIn) := by
    intro u v hu0 hu
    have hut : u < tS := lt_of_lt_of_le hu hEt
    have h2 := (hmemU u hu0 hut).2 hu
    rcases hsl u hu0 hut with ⟨h, -⟩ | ⟨h, h1, h3⟩
    · have := Set.ext_iff.1 h v
      simpa using this
    · exfalso
      have : (2 * rIn) ∈ {v | ((u, v) : ℝ × ℝ) ∈ D} := h2
      rw [h] at this
      exact absurd this.2 (not_lt.2 h3)
  have hDge : ∀ u v, uE ≤ u → u < tS → (((u, v) : ℝ × ℝ) ∈ D ↔ u ≤ v ∧ v < sliceBeta rIn D u) := by
    intro u v hu hut
    have hu0 : 0 ≤ u := hpos.le.trans hu
    rcases hsl u hu0 hut with ⟨h, -⟩ | ⟨h, h1, h3⟩
    · exfalso
      have : (2 * rIn) ∈ {v | ((u, v) : ℝ × ℝ) ∈ D} := by
        rw [h]; exact ⟨by linarith, le_rfl⟩
      exact absurd ((hmemU u hu0 hut).1 this) (not_lt.2 hu)
    · have := Set.ext_iff.1 h v
      simpa using this
  -- strict decrease
  have hstrict : StrictAntiOn (sliceBeta rIn D) (Ico uE tS) := by
    rcases hEt.lt_or_eq with hlt | heq
    · exact (spbNoflat hm hΛ hb h0 htS huE hlt).1
    · rw [heq, Ico_self]; intro x hx; exact absurd hx (notMem_empty x)
  have hβlt : ∀ u, uE < u → u < tS → sliceBeta rIn D u < 2 * rIn := by
    intro u h1 h2
    exact (spbNoflat hm hΛ hb h0 htS huE (h1.trans h2)).2 u ⟨h1, h2⟩
  have hβeq : ∀ u, uE ≤ u → u < tS → (sliceBeta rIn D u = 2 * rIn ↔ u = uE) := by
    intro u h1 h2
    constructor
    · intro h
      rcases h1.lt_or_eq with hlt | heq
      · exact absurd h (hβlt u hlt h2).ne
      · exact heq.symm
    · intro h
      subst h
      exact hjump u huE.1 huE.2.1 huE.2.2 h2
  -- closure facts
  have hclT : closure D ⊆ domainOfDependence rIn :=
    closure_minimal hDT (Geom.isClosed_domainOfDependence rIn)
  have hclU : closure D ⊆ {q | q.1 ≤ tS} :=
    closure_minimal (fun q hq => show q.1 ≤ tS from le_of_lt (hA1 hq)) (isClosed_le continuous_fst continuous_const)
  have hbmem : ((tS, tS) : ℝ × ℝ) ∈ centerEndpoint D := by rw [hb]; exact mem_singleton _
  have hbD : ((tS, tS) : ℝ × ℝ) ∉ D := fun h => hbmem.2 ⟨h, rfl⟩
  have hbcl : ((tS, tS) : ℝ × ℝ) ∈ closure D := closure_mono inter_subset_left hbmem.1
  have hbT : ((tS, tS) : ℝ × ℝ) ∈ domainOfDependence rIn := hclT hbcl
  have hbdG : ∀ q : ℝ × ℝ, q.1 < tS →
      (q ∈ closure D \ D ↔ uE ≤ q.1 ∧ q.2 = sliceBeta rIn D q.1) := by
    intro q hq
    rw [hbd q hq]
    constructor
    · rintro ⟨h1, h2, h3⟩
      rw [hleft q.1 (hpos.trans_le h1) hq] at h3
      exact ⟨h1, le_antisymm h3 h2⟩
    · rintro ⟨h1, h2⟩
      rw [hleft q.1 (hpos.trans_le h1) hq]
      exact ⟨h1, h2.ge, h2.le⟩
  have hmain : closure D \ D = {((tS, tS) : ℝ × ℝ)} ∪ ({tS} ×ˢ Ioc tS β₀) ∪
      {q | uE ≤ q.1 ∧ q.1 < tS ∧ q.2 = sliceBeta rIn D q.1} := by
    ext ⟨u, v⟩
    simp only [Set.mem_sdiff, mem_union, mem_singleton_iff, mem_prod, mem_Ioc, mem_ofPred_eq,
      Prod.mk.injEq]
    constructor
    · rintro ⟨hcl, hnD⟩
      rcases lt_trichotomy u tS with hlt | heq | hgt
      · right
        have := (hbdG (u, v) hlt).1 ⟨hcl, hnD⟩
        exact ⟨this.1, hlt, this.2⟩
      · have hvT := hclT hcl
        have hv : tS ≤ v := heq ▸ hvT.2.1
        rcases hv.eq_or_lt with hv' | hv'
        · left; left; exact ⟨heq, hv'.symm⟩
        · left; right
          have : ((u, v) : ℝ × ℝ) ∈ centralSingularBoundary D :=
            ⟨hcl, (tS, tS), hbmem, heq, hv'⟩
          rw [hcent] at this
          exact ⟨this.1, this.2⟩
      · exact absurd (hclU hcl) (not_le.2 hgt)
    · rintro ((⟨h1, h2⟩ | ⟨h1, h2⟩) | ⟨h1, h2, h3⟩)
      · subst h1; subst h2; exact ⟨hbcl, hbD⟩
      · have hmem : ((u, v) : ℝ × ℝ) ∈ centralSingularBoundary D := by
          rw [hcent]; exact ⟨h1, h2⟩
        refine ⟨hmem.1, fun hD => ?_⟩
        have : u < tS := hA1 hD
        linarith
      · exact (hbdG (u, v) h2).2 ⟨h1, h3⟩
  -- the graph G is in closure D \ D, hence in T
  have hGcl : ∀ q : ℝ × ℝ, (uE ≤ q.1 ∧ q.1 < tS ∧ q.2 = sliceBeta rIn D q.1) →
      q ∈ closure D \ D := fun q hq => (hbdG q hq.2.1).2 ⟨hq.1, hq.2.2⟩
  -- the edge part
  have hedge : ((closure D \ D) ∩ {q | q ∈ domainOfDependence rIn ∧ q.2 = 2 * rIn}) \
      (centralSingularBoundary D ∪ centerEndpoint D) =
      {q | uE ≤ q.1 ∧ q.1 < tS ∧ q.2 = sliceBeta rIn D q.1} ∩
        {q | q ∈ domainOfDependence rIn ∧ q.2 = 2 * rIn} := by
    ext q
    simp only [Set.mem_sdiff, mem_inter_iff, mem_union, mem_ofPred_eq, not_or]
    constructor
    · rintro ⟨⟨hcl, hT⟩, hn1, hn2⟩
      have hq : q ∈ closure D \ D := hcl
      rw [hmain] at hq
      rcases hq with (hq | hq) | hq
      · exact absurd (by rw [hb]; exact hq) hn2
      · exact absurd (by rw [hcent]; exact hq) hn1
      · exact ⟨hq, hT⟩
    · rintro ⟨hq, hT⟩
      refine ⟨⟨hGcl q hq, hT⟩, fun h => ?_, fun h => ?_⟩
      · rw [hcent] at h
        have := h.1
        simp only [mem_singleton_iff] at this
        linarith [hq.2.1]
      · rw [hb] at h
        simp only [mem_singleton_iff] at h
        rw [h] at hq
        simp only at hq
        linarith [hq.2.1]
  have hGT : ∀ q : ℝ × ℝ, (uE ≤ q.1 ∧ q.1 < tS ∧ q.2 = sliceBeta rIn D q.1) →
      q ∈ domainOfDependence rIn := fun q hq => hclT (hGcl q hq).1
  refine ⟨hslice', uE, huE, hcont, hstrict, ?_, ?_, ⟨β₀, hlim, hmain⟩, ?_, hedge, ?_, ?_, ?_, ?_⟩
  · -- β = 2 r_in for u ≤ uE
    intro u hu0 hu hut
    rcases hu.lt_or_eq with hlt | heq
    · exact hβtop u hu0 hlt
    · subst heq; exact hjump u huE.1 huE.2.1 huE.2.2 hut
  · -- (a)
    ext ⟨u, v⟩
    simp only [mem_union, mem_ofPred_eq]
    constructor
    · intro hD
      have hT := hDT hD
      have hut := hA1 hD
      simp only [mem_ofPred_eq] at hut
      by_cases hu : u < uE
      · exact Or.inl ⟨hT, hu⟩
      · push Not at hu
        exact Or.inr ⟨hT, hu, hut, ((hDge u v hu hut).1 hD).2⟩
    · rintro (⟨hT, hu⟩ | ⟨hT, hu, hut, hv⟩)
      · exact (hDlt u v hT.1 hu).2 ⟨hT.2.1, hT.2.2⟩
      · exact (hDge u v hu hut).2 ⟨hT.2.1, hv⟩
  · -- (c) 𝓑
    ext ⟨u, v⟩
    simp only [singularBoundary, mem_ofPred_eq, Set.mem_sdiff]
    constructor
    · rintro ⟨hcl, hn1, hn2, hlt2⟩
      have hcl' : ((u, v) : ℝ × ℝ) ∈ closure D \ D := hcl
      rw [hmain] at hcl'
      rcases hcl' with (hq | hq) | hq
      · exact absurd (by rw [hb]; exact hq) hn1
      · exact absurd (by rw [hcent]; exact hq) hn2
      · obtain ⟨h1, h2, h3⟩ := hq
        refine ⟨?_, h2, h3⟩
        rcases h1.lt_or_eq with h | h
        · exact h
        · exfalso
          have := (hβeq u h1 h2).2 h.symm
          simp only at h3 hlt2
          rw [h3] at hlt2
          exact absurd this hlt2.ne
    · rintro ⟨h1, h2, h3⟩
      have hq : ((u, v) : ℝ × ℝ) ∈ closure D \ D := hGcl (u, v) ⟨h1.le, h2, h3⟩
      refine ⟨hq, fun h => ?_, fun h => ?_, ?_⟩
      · rw [hb] at h
        simp only [mem_singleton_iff, Prod.mk.injEq] at h
        linarith [h.1]
      · rw [hcent] at h
        simp only [mem_prod, mem_singleton_iff] at h
        linarith [h.1]
      · have h3' : v = sliceBeta rIn D u := h3
        show v < 2 * rIn
        rw [h3']
        exact hβlt u h1 h2
  · -- (c) edge, u_e < t*
    intro hlt
    rw [hedge]
    ext ⟨u, v⟩
    simp only [mem_inter_iff, mem_ofPred_eq, mem_singleton_iff, Prod.mk.injEq]
    constructor
    · rintro ⟨⟨h1, h2, h3⟩, hT, h4⟩
      have hu : u = uE := (hβeq u h1 h2).1 (h3.symm.trans h4)
      exact ⟨hu, h4⟩
    · rintro ⟨rfl, rfl⟩
      refine ⟨⟨le_rfl, hlt, (hjump u huE.1 huE.2.1 huE.2.2 hlt).symm⟩, ?_, rfl⟩
      exact ⟨hpos.le, by linarith, by linarith⟩
  · -- (c) edge, u_e = t*
    intro heq
    rw [hedge]
    ext ⟨u, v⟩
    simp only [mem_inter_iff, mem_ofPred_eq, mem_empty_iff_false, iff_false, not_and]
    intro ⟨h1, h2, h3⟩
    exact absurd h2 (not_lt.2 (heq ▸ h1))
  · -- (d) first singular
    intro q hq
    have hqcl := hGcl q hq
    refine ⟨⟨hclT hqcl.1, hqcl.2⟩, ?_⟩
    rintro ⟨y1, y2⟩ ⟨⟨hyT, hy1, hy2⟩, hne⟩
    simp only [mem_singleton_iff] at hne
    simp only at hy1 hy2
    have hyt : y1 < tS := lt_of_le_of_lt hy1 hq.2.1
    by_cases hlt : y1 < uE
    · exact (hDlt y1 y2 hyT.1 hlt).2 ⟨hyT.2.1, hyT.2.2⟩
    · push Not at hlt
      refine (hDge y1 y2 hlt hyt).2 ⟨hyT.2.1, ?_⟩
      rcases hy1.lt_or_eq with h | h
      · have := hstrict ⟨hlt, hyt⟩ ⟨hq.1, hq.2.1⟩ h
        have h3 : q.2 = sliceBeta rIn D q.1 := hq.2.2
        linarith
      · have h3 : q.2 = sliceBeta rIn D q.1 := hq.2.2
        have : y2 ≠ q.2 := fun h' => hne (Prod.ext h h')
        rw [h]
        exact lt_of_lt_of_eq (lt_of_le_of_ne hy2 this) h3
  · -- (d) no first singular point in 𝓑₀
    intro q hq hfs
    rw [hcent] at hq
    simp only [mem_prod, mem_singleton_iff, mem_Ioc] at hq
    have hmem : ((tS, tS) : ℝ × ℝ) ∈ pastBox rIn q \ {q} := by
      refine ⟨⟨hbT, hq.1.ge, hq.2.1.le⟩, ?_⟩
      intro h
      simp only [mem_singleton_iff] at h
      have := congrArg Prod.snd h
      simp only at this
      linarith [hq.2.1]
    exact hbD (hfs.2 hmem)

end CriticalCollapse.Sst246
