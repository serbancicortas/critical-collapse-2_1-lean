module

public import CriticalCollapse.Proofs.Mgi284.WeightedMeasure
public import CriticalCollapse.Proofs.Mgi257.Domain

@[expose] public section
namespace CriticalCollapse.Mgi284
open Set Filter Topology MeasureTheory Mgd230 Mg155 Cont180 Mgv242 Mgp282 Mgh1290

/-- Graph node `MG-H1-IMP`: the integral of a
weighted density on a compact full-cone truncation equals its iterated Bondi
integral; the density is integrable for ρ<1. -/
theorem mgH1Imp_truncation_integral {k : ℕ} {Λ R ρ : ℝ} {φd : ℝ → ℝ}
    {D : Set (ℝ × ℝ)} {Ω r φ : ℝ × ℝ → ℝ} {a ρ₀ : ℝ}
    (hΛ : Λ < 0) (hd : IsDevelopment k Λ R φd D Ω r φ)
    (hρ₀ : ρ₀ ∈ Ioc 0 R) (hm : Elem.dataMass Λ R φd ρ₀ < 1)
    (hDp : deltaP a ⊆ D) (hv : ∀ q ∈ deltaP a, 0 < partialV D r q) (ha2 : a ≤ 2 * ρ₀)
    {u₀ u₁ : ℝ} (hu : u₀ ∈ Ico 0 a) (h01 : u₀ ≤ u₁) (h1a : u₁ < a)
    (hρ : ρ < 1) {F G : ℝ × ℝ → ℝ} (hG : ContinuousOn G (bondiImage D r a))
    (hFG : ∀ q ∈ bondiImage D r a, F q = q.2 ^ (-ρ) * G q) :
    IntegrableOn F (truncatedDomain D r u₀ u₁ a) volume ∧
      (∫ q in truncatedDomain D r u₀ u₁ a, F q) =
        ∫ s in (uB D r u₀)..(uB D r u₁),
          ∫ y in (0 : ℝ)..generatorRadius hd hDp hv hu s (r (u₀,a)), F (s,y) := by
  have ha : 0 < a := hu.1.trans_lt hu.2
  let U := bondiImage D r a
  let R₁ := fun s => generatorRadius hd hDp hv hu s (r (u₀,a))
  let Om := truncatedDomain D r u₀ u₁ a
  have hm' := uB_strictMono hd hDp hΛ ha.le
  have hs01 : uB D r u₀ ≤ uB D r u₁ := hm'.monotoneOn
    ⟨hu.1,hu.2.le⟩ ⟨hu.1.trans h01,h1a.le⟩ h01
  have hrpos : 0 < r (u₀,a) := by
    have hz : r (u₀,u₀) = 0 := (hd.2.2.2.2.2.2.1 _ (slice_mem hDp hu ⟨le_rfl,hu.2.le⟩)).2.mpr rfl
    simpa only [hz] using (radius_slice_strictMono hd hDp hv hu ⟨le_rfl,hu.2.le⟩ ⟨hu.2.le,le_rfl⟩ hu.2)
  have hrs : r (u₀,a) ∈ Ioc 0 (r (u₀,a)) := ⟨hrpos,le_rfl⟩
  have h1v : u₁ ≤ generatorV hd hDp hv hu (r (u₀,a)) ⟨hrs.1.le,hrs.2⟩ := by
    rw [generatorV_outer hd hDp hv hu]
    exact h1a.le
  have hR := generatorRadius_slice_facts hΛ hρ₀ hm hd hDp hv ha2 hu hrs h01 h1a h1v
  have hK : IsCompact Om := Mgi257.truncatedDomain_isCompact hd hΛ hDp hu.1 h1a le_rfl
  have hsubU : Om ⊆ U := by
    rintro q ⟨p,hp,rfl⟩
    exact mem_image_of_mem _ (mem_deltaP_iff.mpr
      ⟨hu.1.trans hp.1,hp.2.2.1,hp.2.2.2,hp.2.1.trans_lt h1a⟩)
  have hOm_char : ∀ s y, (s, y) ∈ truncatedDomain D r u₀ u₁ a ↔
      s ∈ Icc (uB D r u₀) (uB D r u₁) ∧ y ∈ Icc 0 (R₁ s) := by
    intro s y
    rw [mgDomain_truncated hd hΛ hDp hv hu.1 h01 h1a h1a.le le_rfl]
    constructor
    · rintro ⟨hs_img, hs0, hs1, hy0, hyR⟩
      have hsI : s ∈ Icc (uB D r u₀) (uB D r u₁) := ⟨hs0, hs1⟩
      obtain ⟨t, ht, hts⟩ := uB_exists_time hd hΛ hDp hv hu h01 h1a hsI
      have htI : t ∈ Ico 0 a := ⟨hu.1.trans ht.1, ht.2.trans_lt h1a⟩
      have heInv : timeInverse D r a s (image_mono Ico_subset_Icc_self hs_img) = t :=
        hm'.injOn (timeInverse_spec _).1 ⟨htI.1, htI.2.le⟩ ((timeInverse_spec _).2.trans hts.symm)
      rw [heInv] at hyR
      have hR1_eq : R₁ s = r (t, a) := by
        dsimp only [R₁]; rw [← hts]; exact generatorRadius_outer' hΛ hd hDp hv hu h01 h1a ht
      exact ⟨hsI, hy0, hR1_eq ▸ hyR⟩
    · rintro ⟨hsI, hy0, hyR⟩
      obtain ⟨t, ht, hts⟩ := uB_exists_time hd hΛ hDp hv hu h01 h1a hsI
      have htI : t ∈ Ico 0 a := ⟨hu.1.trans ht.1, ht.2.trans_lt h1a⟩
      have hs_img : s ∈ uB D r '' Ico 0 a := ⟨t, htI, hts⟩
      have heInv : timeInverse D r a s (image_mono Ico_subset_Icc_self hs_img) = t :=
        hm'.injOn (timeInverse_spec _).1 ⟨htI.1, htI.2.le⟩ ((timeInverse_spec _).2.trans hts.symm)
      have hR1_eq : R₁ s = r (t, a) := by
        dsimp only [R₁]; rw [← hts]; exact generatorRadius_outer' hΛ hd hDp hv hu h01 h1a ht
      refine ⟨hs_img, hsI.1, hsI.2, hy0, ?_⟩
      rw [heInv, ← hR1_eq]; exact hyR
  have hbox : Om ⊆ Icc (uB D r u₀) (uB D r u₁) ×ˢ Icc 0 (r (u₀,a)) := by
    rintro ⟨s,y⟩ hq
    have hh := (hOm_char s y).mp hq
    obtain ⟨t,ht,hts⟩ := uB_exists_time hd hΛ hDp hv hu h01 h1a hh.1
    have hrle : R₁ s ≤ r (u₀,a) := by rw [← hts]; exact (hR.1 t ht).2.2.1
    exact ⟨hh.1,hh.2.1,hh.2.2.trans hrle⟩
  have hi : IntegrableOn F Om volume :=
    (weighted_integrableOn_compact hrpos.le hρ hK hbox (hG.mono hsubU)).congr_fun
      (fun q hq => (hFG q (hsubU hq)).symm) hK.measurableSet
  refine ⟨hi,?_⟩
  rw [← integral_indicator hK.measurableSet]
  have hint_ind : Integrable (Om.indicator F) ((volume : Measure ℝ).prod volume) := by
    rw [← Measure.volume_eq_prod]
    exact (integrable_indicator_iff hK.measurableSet).mpr hi
  rw [Measure.volume_eq_prod,integral_prod _ hint_ind]
  have hslice_y : ∀ s, (∫ y, Om.indicator F (s, y)) =
      (Icc (uB D r u₀) (uB D r u₁)).indicator
        (fun s => ∫ y in (0 : ℝ)..R₁ s, F (s, y)) s := by
    intro s
    by_cases hs : s ∈ Icc (uB D r u₀) (uB D r u₁)
    · rw [indicator_of_mem hs]
      obtain ⟨t, ht, hts⟩ := uB_exists_time hd hΛ hDp hv hu h01 h1a hs
      have hRnn : 0 ≤ R₁ s := by rw [← hts]; exact (hR.1 t ht).2.1
      have hRa : R₁ s ≤ r (t, a) := by rw [← hts]; exact (hR.1 t ht).2.2.2
      have e_ind : ∀ y, Om.indicator F (s, y) = (Icc 0 (R₁ s)).indicator (fun y => F (s, y)) y := by
        intro y
        by_cases hy : y ∈ Icc 0 (R₁ s)
        · rw [indicator_of_mem ((hOm_char s y).2 ⟨hs, hy⟩), indicator_of_mem hy]
        · rw [indicator_of_notMem (fun h => hy ((hOm_char s y).1 h).2), indicator_of_notMem hy]
      simp_rw [e_ind]
      rw [integral_indicator measurableSet_Icc, integral_Icc_eq_integral_Ioc,
        ← intervalIntegral.integral_of_le hRnn]
    · rw [indicator_of_notMem hs]
      have e_zero : ∀ y, Om.indicator F (s, y) = 0 := fun y =>
        indicator_of_notMem (fun h => hs ((hOm_char s y).1 h).1) _
      simp [e_zero]
  simp_rw [hslice_y]
  rw [integral_indicator measurableSet_Icc, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le hs01]

end CriticalCollapse.Mgi284
