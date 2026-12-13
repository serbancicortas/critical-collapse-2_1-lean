module

public import CriticalCollapse.Proofs.Mgd230.Domains

@[expose] public section
namespace CriticalCollapse.Mgd230
open Set

section
variable {k : ℕ} {Λ R : ℝ} {φd : ℝ → ℝ} {D : Set (ℝ × ℝ)}
  {Ω r φ : ℝ × ℝ → ℝ} (hd : IsDevelopment k Λ R φd D Ω r φ)
  (hΛ : Λ < 0) {a : ℝ} (hDp : Mg155.deltaP a ⊆ D)
  (hv : ∀ q ∈ Mg155.deltaP a, 0 < partialV D r q)
  {u₀ : ℝ} (hu : u₀ ∈ Ico 0 a)
include hd hDp hv hu

omit hΛ in
/-- Graph node MG-DOMAIN (MASS-GAP L304): inversion on the initial slice
recovers the label of every point of that slice. -/
lemma generatorV_radius {v : ℝ} (hvI : v ∈ Icc u₀ a)
    (hr : r (u₀,v) ∈ Icc 0 (r (u₀,a))) :
    generatorV hd hDp hv hu (r (u₀,v)) hr = v := by
  have hs := generatorV_spec hd hDp hv hu hr
  exact (radius_slice_strictMono hd hDp hv hu).injOn hs.1 hvI hs.2

omit hΛ in
/-- Graph node MG-DOMAIN (MASS-GAP L306): the outer initial radius labels
exactly the incoming line `v = a`. -/
lemma generatorV_outer :
    generatorV hd hDp hv hu (r (u₀,a)) (outerInitialRadius_mem hd hDp hu) = a :=
  generatorV_radius hd hDp hv hu ⟨hu.2.le,le_rfl⟩ _

omit hΛ in
/-- Graph node MG-DOMAIN (MASS-GAP L304): the initial normalized time
belongs to every generator's actual parameter domain. -/
lemma generatorTimes_start {r₀ : ℝ} (hr : r₀ ∈ Icc 0 (r (u₀,a))) :
    Mg155.uB D r u₀ ∈ generatorTimes hd hDp hv hu r₀ hr :=
  ⟨u₀,⟨⟨le_rfl,(generatorV_spec hd hDp hv hu hr).1.1⟩,hu.2⟩,rfl⟩

include hΛ in
/-- Graph node MG-DOMAIN (MASS-GAP L304): in double-null coordinates the
generator is the constant-`v` line, parametrized by valid Bondi times. -/
lemma chi_on_line {r₀ t : ℝ} (hr : r₀ ∈ Icc 0 (r (u₀,a))) (ht : t ∈ Icc 0 a)
    (hs : Mg155.uB D r t ∈ generatorTimes hd hDp hv hu r₀ hr) :
    chi hd hDp hv hu r₀ hr (Mg155.uB D r t) hs =
      (Mg155.uB D r t,r (t,generatorV hd hDp hv hu r₀ hr)) := by
  unfold chi
  rw [timeInverse_uB hd hΛ hDp (ht.1.trans ht.2) ht]

include hΛ in
/-- Graph node MG-DOMAIN (MASS-GAP L304): the parametrized incoming
generator starts at its prescribed initial radius. -/
lemma chi_start {r₀ : ℝ} (hr : r₀ ∈ Icc 0 (r (u₀,a))) :
    chi hd hDp hv hu r₀ hr (Mg155.uB D r u₀)
      (generatorTimes_start hd hDp hv hu hr) = (Mg155.uB D r u₀,r₀) := by
  rw [chi_on_line hd hΛ hDp hv hu hr ⟨hu.1,hu.2.le⟩,
    (generatorV_spec hd hDp hv hu hr).2]

include hΛ in
/-- Graph node MG-DOMAIN (MASS-GAP L305): every generator strictly inside
the outer radius reaches a regular centre before the singular time. -/
theorem mgDomain_interiorGenerator {r₀ : ℝ} (hr : r₀ ∈ Ico 0 (r (u₀,a))) :
    ∃ v ∈ Ico u₀ a,
      generatorV hd hDp hv hu r₀ ⟨hr.1,hr.2.le⟩ = v ∧
      generatorTimes hd hDp hv hu r₀ ⟨hr.1,hr.2.le⟩ =
        Icc (Mg155.uB D r u₀) (Mg155.uB D r v) ∧
      (∃ hs : Mg155.uB D r v ∈ generatorTimes hd hDp hv hu r₀ ⟨hr.1,hr.2.le⟩,
        chi hd hDp hv hu r₀ ⟨hr.1,hr.2.le⟩ (Mg155.uB D r v) hs =
          (Mg155.uB D r v,0)) ∧
      Mg155.uB D r v < Mg155.uB D r a := by
  have hs := generatorV_spec hd hDp hv hu ⟨hr.1,hr.2.le⟩
  let v := generatorV hd hDp hv hu r₀ ⟨hr.1,hr.2.le⟩
  have hva : v < a := by
    apply lt_of_le_of_ne hs.1.2
    intro he
    change v = a at he
    have hh := hs.2
    change r (u₀,v) = r₀ at hh
    rw [he] at hh
    exact hr.2.ne hh.symm
  have hvI : v ∈ Ico 0 a := ⟨hu.1.trans hs.1.1,hva⟩
  have ha : 0 ≤ a := hu.1.trans hu.2.le
  have hmono := uB_strictMono hd hDp hΛ ha
  refine ⟨v,⟨hs.1.1,hva⟩,rfl,?_,?_,hmono ⟨hvI.1,hva.le⟩ ⟨ha,le_rfl⟩ hva⟩
  · have he : Icc u₀ v ∩ Iio a = Icc u₀ v := by
      apply inter_eq_left.mpr
      intro t ht; exact ht.2.trans_lt hva
    change Mg155.uB D r '' (Icc u₀ v ∩ Iio a) = _
    rw [he]
    have hsub : Icc u₀ v ⊆ Icc 0 a := Icc_subset_Icc hu.1 hva.le
    exact ((uB_continuous hd hDp hΛ ha).mono hsub).image_Icc_of_monotoneOn hs.1.1
      (hmono.mono hsub).monotoneOn
  · refine ⟨⟨v,⟨⟨hs.1.1,le_rfl⟩,hva⟩,rfl⟩,?_⟩
    have hline := chi_on_line hd hΛ hDp hv hu ⟨hr.1,hr.2.le⟩ ⟨hvI.1,hva.le⟩
      (show Mg155.uB D r v ∈ generatorTimes hd hDp hv hu r₀ ⟨hr.1,hr.2.le⟩ from
        ⟨v,⟨⟨hs.1.1,le_rfl⟩,hva⟩,rfl⟩)
    have hz : r (v,v) = 0 :=
      (hd.2.2.2.2.2.2.1 _ (hDp (Mg155.diag_mem_deltaP hvI))).2.mpr rfl
    exact hline.trans (Prod.ext rfl hz)

include hΛ in
/-- Graph node MG-DOMAIN (MASS-GAP L306): the outer generator is `v = a`,
its parameter interval excludes the singular endpoint, and its radius stays positive. -/
theorem mgDomain_outerGenerator :
    generatorV hd hDp hv hu (r (u₀,a)) (outerInitialRadius_mem hd hDp hu) = a ∧
      generatorTimes hd hDp hv hu (r (u₀,a)) (outerInitialRadius_mem hd hDp hu) =
        Ico (Mg155.uB D r u₀) (Mg155.uB D r a) ∧
      (∀ t ∈ Ico u₀ a, ∃ hs : Mg155.uB D r t ∈
          generatorTimes hd hDp hv hu (r (u₀,a)) (outerInitialRadius_mem hd hDp hu),
        chi hd hDp hv hu (r (u₀,a)) (outerInitialRadius_mem hd hDp hu)
          (Mg155.uB D r t) hs = (Mg155.uB D r t,r (t,a)) ∧ 0 < r (t,a)) := by
  have he := generatorV_outer hd hDp hv hu
  refine ⟨he,?_,?_⟩
  · change Mg155.uB D r '' (Icc u₀
      (generatorV hd hDp hv hu (r (u₀,a)) (outerInitialRadius_mem hd hDp hu)) ∩ Iio a) = _
    rw [he]
    have hI : Icc u₀ a ∩ Iio a = Ico u₀ a := by
      ext t
      simp only [mem_inter_iff,mem_Icc,mem_Iio,mem_Ico]
      exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,h.2.le⟩,h.2⟩⟩
    rw [hI,uB_image_Ico hd hΛ hDp ⟨hu.1,hu.2.le⟩]
  · intro t ht
    have htI : t ∈ Ico 0 a := ⟨hu.1.trans ht.1,ht.2⟩
    have hs : Mg155.uB D r t ∈ generatorTimes hd hDp hv hu (r (u₀,a))
        (outerInitialRadius_mem hd hDp hu) := by
      refine ⟨t,?_,rfl⟩
      rw [he]
      exact ⟨⟨ht.1,ht.2.le⟩,ht.2⟩
    refine ⟨hs,?_,?_⟩
    · rw [chi_on_line hd hΛ hDp hv hu _ ⟨htI.1,htI.2.le⟩,he]
    · have hrad := hd.2.2.2.2.2.2.1 _ (slice_mem hDp htI ⟨htI.2.le,le_rfl⟩)
      apply lt_of_le_of_ne hrad.1
      intro hz
      exact ht.2.ne (hrad.2.mp hz.symm)

omit hΛ hv in
/-- Graph node MG-DOMAIN (MASS-GAP L306): the actual development contains
exactly the half-open incoming line up to its missing centre endpoint. -/
lemma outerLine_domain (hp : (a,a) ∉ D) :
    {t : ℝ | u₀ ≤ t ∧ (t,a) ∈ D} = Ico u₀ a := by
  ext t
  constructor
  · rintro ⟨h0,ht⟩
    have hta : t ≤ a := (hd.2.1 ht).2.1
    refine ⟨h0,lt_of_le_of_ne hta ?_⟩
    intro he
    exact hp (he ▸ ht)
  · intro ht
    exact ⟨ht.1,slice_mem hDp ⟨hu.1.trans ht.1,ht.2⟩ ⟨ht.2.le,le_rfl⟩⟩

include hΛ in
/-- Graph node MG-DOMAIN (WCC2 L977–983): truncation at initial radius r₁
has the incoming generator χ_{u₀,r₁} as its outer radial boundary. -/
theorem mgDomain_truncatedAtRadius {r₁ u₁ : ℝ}
    (hr₁ : r₁ ∈ Ioc 0 (r (u₀,a))) (h01 : u₀ < u₁) (h1a : u₁ < a)
    (h1v : u₁ ≤ generatorV hd hDp hv hu r₁ ⟨hr₁.1.le,hr₁.2⟩) :
    truncatedDomain D r u₀ u₁ (generatorV hd hDp hv hu r₁ ⟨hr₁.1.le,hr₁.2⟩) =
      {q | ∃ hs : q.1 ∈ generatorTimes hd hDp hv hu r₁ ⟨hr₁.1.le,hr₁.2⟩,
        Mg155.uB D r u₀ ≤ q.1 ∧ q.1 ≤ Mg155.uB D r u₁ ∧
        0 ≤ q.2 ∧ q.2 ≤ (chi hd hDp hv hu r₁ ⟨hr₁.1.le,hr₁.2⟩ q.1 hs).2} := by
  have hspec := generatorV_spec hd hDp hv hu ⟨hr₁.1.le,hr₁.2⟩
  rw [mgDomain_truncated hd hΛ hDp hv hu.1 h01.le h1a h1v hspec.1.2]
  ext q
  constructor
  · rintro ⟨hq,hlo,hhi,hr0,hrb⟩
    have himage : q.1 ∈ Mg155.uB D r '' Icc u₀ u₁ := by
      have hsub : Icc u₀ u₁ ⊆ Icc 0 a := Icc_subset_Icc hu.1 h1a.le
      rw [((uB_continuous hd hDp hΛ (hu.1.trans hu.2.le)).mono hsub).image_Icc_of_monotoneOn
        h01.le ((uB_strictMono hd hDp hΛ (hu.1.trans hu.2.le)).mono hsub).monotoneOn]
      exact ⟨hlo,hhi⟩
    obtain ⟨t,ht,he⟩ := himage
    have hs : q.1 ∈ generatorTimes hd hDp hv hu r₁ ⟨hr₁.1.le,hr₁.2⟩ :=
      ⟨t,⟨⟨ht.1,ht.2.trans h1v⟩,ht.2.trans_lt h1a⟩,he⟩
    exact ⟨hs,hlo,hhi,hr0,hrb⟩
  · rintro ⟨hs,hlo,hhi,hr0,hrb⟩
    exact ⟨generatorTimes_mem hd hDp hv hu _ hs,hlo,hhi,hr0,hrb⟩

end
end CriticalCollapse.Mgd230
