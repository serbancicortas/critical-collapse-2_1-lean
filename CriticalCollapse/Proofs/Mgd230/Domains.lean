module

public import CriticalCollapse.Proofs.Mgd230.Carriers

@[expose] public section
namespace CriticalCollapse.Mgd230
open Set

section
variable {k : ℕ} {Λ R : ℝ} {φd : ℝ → ℝ} {D : Set (ℝ × ℝ)}
  {Ω r φ : ℝ × ℝ → ℝ} (hd : IsDevelopment k Λ R φd D Ω r φ)
  (hΛ : Λ < 0) {a : ℝ} (hDp : Mg155.deltaP a ⊆ D)
include hd hΛ hDp

/-- Graph node MG-DOMAIN (MASS-GAP L307): converting a normalized time back
to double-null time recovers every point of the closed time interval. -/
lemma timeInverse_uB (ha : 0 ≤ a) {t : ℝ} (ht : t ∈ Icc 0 a) :
    timeInverse D r a (Mg155.uB D r t) ⟨t,ht,rfl⟩ = t := by
  have hs := timeInverse_spec (D := D) (r := r) ⟨t,ht,rfl⟩
  exact (uB_strictMono hd hDp hΛ ha).injOn hs.1 ht hs.2

/-- Graph node MG-DOMAIN (MASS-GAP L307): normalized time maps each
half-open remaining time interval onto the corresponding Bondi interval. -/
lemma uB_image_Ico {b : ℝ} (hb : b ∈ Icc 0 a) :
    Mg155.uB D r '' Ico b a = Ico (Mg155.uB D r b) (Mg155.uB D r a) := by
  have ha := hb.1.trans hb.2
  have hs : Icc b a ⊆ Icc 0 a := Icc_subset_Icc hb.1 le_rfl
  exact ((uB_continuous hd hDp hΛ ha).mono hs).image_Ico_of_strictMonoOn
    hb.2 ((uB_strictMono hd hDp hΛ ha).mono hs)

/-- Graph node MG-DOMAIN (MASS-GAP L307): the Bondi image of the punctured
triangle has exactly the stated time bounds and radial fibres `[0,R(u)]`. -/
theorem mgDomain_image
    (hv : ∀ q ∈ Mg155.deltaP a, 0 < partialV D r q)
    {u₀ : ℝ} (hu : u₀ ∈ Ico 0 a) :
    bondiDomain D r u₀ a =
      {q | ∃ hq : q.1 ∈ Mg155.uB D r '' Ico 0 a,
        Mg155.uB D r u₀ ≤ q.1 ∧ q.1 < Mg155.uB D r a ∧
        0 ≤ q.2 ∧ q.2 ≤ outerRadius D r a q.1 hq} := by
  have ha : 0 ≤ a := hu.1.trans hu.2.le
  have hm := uB_strictMono hd hDp hΛ ha
  have hInv : ∀ {t : ℝ} (ht : t ∈ Icc 0 a), timeInverse D r a (Mg155.uB D r t) ⟨t,ht,rfl⟩ = t :=
    fun ht => timeInverse_uB hd hΛ hDp ha ht
  ext q
  constructor
  · rintro ⟨⟨t,v⟩,ht,rfl⟩
    have htI : t ∈ Ico 0 a := ⟨hu.1.trans ht.1,ht.2.2.2⟩
    have htC : t ∈ Icc 0 a := ⟨htI.1,htI.2.le⟩
    have hrange : r (t,v) ∈ Icc 0 (r (t,a)) := by
      rw [← radius_slice_image hd hDp hv htI]
      exact ⟨v,⟨ht.2.1,ht.2.2.1⟩,rfl⟩
    refine ⟨⟨t,htI,rfl⟩,hm.monotoneOn ⟨hu.1,hu.2.le⟩ htC ht.1,
      hm htC ⟨ha,le_rfl⟩ htI.2,hrange.1,?_⟩
    change r (t,v) ≤ r (timeInverse D r a (Mg155.uB D r t) ⟨t,htC,rfl⟩,a)
    rw [hInv htC]
    exact hrange.2
  · rintro ⟨hqtime,hq⟩
    have hs : q.1 ∈ Mg155.uB D r '' Ico u₀ a := by
      rw [uB_image_Ico hd hΛ hDp ⟨hu.1,hu.2.le⟩]
      exact ⟨hq.1,hq.2.1⟩
    obtain ⟨t,ht,he⟩ := hs
    have htI : t ∈ Ico 0 a := ⟨hu.1.trans ht.1,ht.2⟩
    have heInv : timeInverse D r a q.1 (image_mono Ico_subset_Icc_self hqtime) = t := by
      exact hm.injOn (timeInverse_spec _).1 ⟨htI.1,htI.2.le⟩
        ((timeInverse_spec _).2.trans he.symm)
    have hrange : q.2 ∈ Icc 0 (r (t,a)) := by
      simpa only [mem_Icc,outerRadius,heInv] using And.intro hq.2.2.1 hq.2.2.2
    rw [← radius_slice_image hd hDp hv htI] at hrange
    obtain ⟨v,hvI,hev⟩ := hrange
    refine ⟨(t,v),⟨ht.1,hvI.1,hvI.2,ht.2⟩,?_⟩
    exact Prod.ext he hev

omit hΛ in
/-- Graph node MG-DOMAIN (WCC2 L977–983): a radial slice cut off at any
incoming generator still fills its entire radius interval. -/
lemma radius_cut_image
    (hv : ∀ q ∈ Mg155.deltaP a, 0 < partialV D r q)
    {t v : ℝ} (ht : t ∈ Ico 0 a) (hvI : v ∈ Icc t a) :
    (fun z => r (t,z)) '' Icc t v = Icc 0 (r (t,v)) := by
  have hs : Icc t v ⊆ Icc t a := Icc_subset_Icc_right hvI.2
  have hz : r (t,t) = 0 :=
    (hd.2.2.2.2.2.2.1 _ (slice_mem hDp ht ⟨le_rfl,ht.2.le⟩)).2.mpr rfl
  simpa only [hz] using ((radius_slice_continuous hd hDp ht).mono hs).image_Icc_of_monotoneOn
    hvI.1 ((radius_slice_strictMono hd hDp hv ht).mono hs).monotoneOn

/-- Graph node MG-DOMAIN (WCC2 L977–983): the truncated domain is bounded
by its initial/final outgoing slices and the selected incoming generator. -/
theorem mgDomain_truncated
    (hv : ∀ q ∈ Mg155.deltaP a, 0 < partialV D r q)
    {u₀ u₁ v₁ : ℝ} (hu₀ : 0 ≤ u₀) (h01 : u₀ ≤ u₁)
    (hu₁ : u₁ < a) (h1v : u₁ ≤ v₁) (hv₁ : v₁ ≤ a) :
    truncatedDomain D r u₀ u₁ v₁ =
      {q | ∃ hq : q.1 ∈ Mg155.uB D r '' Ico 0 a,
        Mg155.uB D r u₀ ≤ q.1 ∧ q.1 ≤ Mg155.uB D r u₁ ∧
        0 ≤ q.2 ∧ q.2 ≤ r (timeInverse D r a q.1
          (image_mono Ico_subset_Icc_self hq),v₁)} := by
  have ha : 0 ≤ a := hu₀.trans (h01.trans hu₁.le)
  have hm := uB_strictMono hd hDp hΛ ha
  have hInv : ∀ {t : ℝ} (ht : t ∈ Icc 0 a), timeInverse D r a (Mg155.uB D r t) ⟨t,ht,rfl⟩ = t :=
    fun ht => timeInverse_uB hd hΛ hDp ha ht
  have hsub : Icc u₀ u₁ ⊆ Icc 0 a := Icc_subset_Icc hu₀ hu₁.le
  have himage : Mg155.uB D r '' Icc u₀ u₁ =
      Icc (Mg155.uB D r u₀) (Mg155.uB D r u₁) :=
    ((uB_continuous hd hDp hΛ ha).mono hsub).image_Icc_of_monotoneOn h01
      (hm.mono hsub).monotoneOn
  ext q
  constructor
  · rintro ⟨⟨t,v⟩,ht,rfl⟩
    have htI : t ∈ Ico 0 a := ⟨hu₀.trans ht.1,ht.2.1.trans_lt hu₁⟩
    have htC : t ∈ Icc 0 a := ⟨htI.1,htI.2.le⟩
    have hrange : r (t,v) ∈ Icc 0 (r (t,v₁)) := by
      rw [← radius_cut_image hd hDp hv htI ⟨ht.2.1.trans h1v,hv₁⟩]
      exact ⟨v,⟨ht.2.2.1,ht.2.2.2⟩,rfl⟩
    refine ⟨⟨t,htI,rfl⟩,hm.monotoneOn (hsub ⟨le_rfl,h01⟩) htC ht.1,
      hm.monotoneOn htC (hsub ⟨h01,le_rfl⟩) ht.2.1,hrange.1,?_⟩
    change r (t,v) ≤ r (timeInverse D r a (Mg155.uB D r t) ⟨t,htC,rfl⟩,v₁)
    rw [hInv htC]
    exact hrange.2
  · rintro ⟨hqtime,hq⟩
    have hs : q.1 ∈ Mg155.uB D r '' Icc u₀ u₁ := by
      rw [himage]; exact ⟨hq.1,hq.2.1⟩
    obtain ⟨t,ht,he⟩ := hs
    have htI : t ∈ Ico 0 a := ⟨hu₀.trans ht.1,ht.2.trans_lt hu₁⟩
    have heInv : timeInverse D r a q.1 (image_mono Ico_subset_Icc_self hqtime) = t := by
      exact hm.injOn (timeInverse_spec _).1 (hsub ht)
        ((timeInverse_spec _).2.trans he.symm)
    have hrange : q.2 ∈ Icc 0 (r (t,v₁)) := by
      simpa only [mem_Icc,heInv] using And.intro hq.2.2.1 hq.2.2.2
    rw [← radius_cut_image hd hDp hv htI ⟨ht.2.trans h1v,hv₁⟩] at hrange
    obtain ⟨v,hvI,hev⟩ := hrange
    exact ⟨(t,v),⟨ht.1,ht.2,hvI.1,hvI.2⟩,Prod.ext he hev⟩

end
end CriticalCollapse.Mgd230
