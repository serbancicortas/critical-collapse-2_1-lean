module

public import CriticalCollapse.Proofs.Mgv242.Split

@[expose] public section
namespace CriticalCollapse.Mgi257
open Set Filter Topology Mgd230 Mgv242 MeasureTheory
open scoped ENNReal

section
variable {k : ℕ} {Λ R : ℝ} {φd : ℝ → ℝ} {D : Set (ℝ × ℝ)}
  {Ω r φ : ℝ × ℝ → ℝ} (hd : IsDevelopment k Λ R φd D Ω r φ)
  (hΛ : Λ < 0) {a : ℝ} (hDp : Mg155.deltaP a ⊆ D)
include hd hΛ hDp

/-- Graph node MG-VOL#iterated (WCC2 L977–983, L1028–1033): each truncation
strictly below the final outgoing time is compact in Bondi coordinates. -/
theorem truncatedDomain_isCompact {u₀ u₁ v₁ : ℝ} (hu₀ : 0 ≤ u₀)
    (h1a : u₁ < a) (hv₁ : v₁ ≤ a) :
    IsCompact (truncatedDomain D r u₀ u₁ v₁) := by
  have hclosed : IsClosed (truncatedNullDomain u₀ u₁ v₁) := by
    have heq : truncatedNullDomain u₀ u₁ v₁ =
        (Icc u₀ u₁ ×ˢ Icc u₀ v₁) ∩ {q : ℝ × ℝ | q.1 ≤ q.2} := by
      ext q
      simp only [truncatedNullDomain, mem_ofPred_eq, mem_inter_iff, mem_prod, mem_Icc]
      constructor
      · rintro ⟨h0, h1, h2, h3⟩
        exact ⟨⟨⟨h0, h1⟩, ⟨h0.trans h2, h3⟩⟩, h2⟩
      · rintro ⟨⟨h0, h1⟩, h2⟩
        exact ⟨h0.1, h0.2, h2, h1.2⟩
    rw [heq]
    exact (isClosed_Icc.prod isClosed_Icc).inter (isClosed_le continuous_fst continuous_snd)
  have hcompact : IsCompact (truncatedNullDomain u₀ u₁ v₁) :=
    (isCompact_Icc.prod isCompact_Icc).of_isClosed_subset hclosed (by
      intro q hq
      exact ⟨⟨hq.1, hq.2.1⟩, ⟨hq.1.trans hq.2.2.1, hq.2.2.2⟩⟩)
  by_cases h01 : u₀ ≤ u₁
  · have ha : 0 ≤ a := hu₀.trans (h01.trans h1a.le)
    have hc : ContinuousOn (Cont180.chartMap (Mg155.uB D r) r)
        (truncatedNullDomain u₀ u₁ v₁) := by
      refine ((uB_continuous hd hDp hΛ ha).comp continuousOn_fst ?_).prodMk
        (hd.2.2.2.2.2.1.2.2.2.1.continuousOn.mono ?_)
      · intro q hq
        exact ⟨hu₀.trans hq.1, hq.2.1.trans h1a.le⟩
      · intro q hq
        exact hDp (Mg155.mem_deltaP_iff.mpr
          ⟨hu₀.trans hq.1, hq.2.2.1, hq.2.2.2.trans hv₁, hq.2.1.trans_lt h1a⟩)
    exact hcompact.image_of_continuousOn hc
  · have he : truncatedNullDomain u₀ u₁ v₁ = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro q hq
      exact h01 (hq.1.trans hq.2.1)
    simp [truncatedDomain, he]

variable (hv : ∀ q ∈ Mg155.deltaP a, 0 < partialV D r q)
  {u₀ : ℝ} (hu : u₀ ∈ Ico 0 a)

/-- Graph node MG-VOL#iterated (WCC2 L1028–1033): every point sampled by
the generator-coordinate iterated integral belongs to the truncation. -/
lemma generatorPoint_mem_truncatedDomain {r₁ u₁ x s : ℝ}
    (hr₁ : r₁ ∈ Ioc 0 (r (u₀,a))) (h01 : u₀ ≤ u₁) (h1a : u₁ < a)
    (hx : x ∈ Icc 0 r₁)
    (hs : s ∈ Icc (Mg155.uB D r u₀)
      (min (generatorEndTime D r u₀ a x) (Mg155.uB D r u₁))) :
    (s, generatorRadius hd hDp hv hu s x) ∈
      truncatedDomain D r u₀ u₁ (sliceInverse r u₀ a r₁) := by
  obtain ⟨t, ht, hts⟩ := uB_exists_time hd hΛ hDp hv hu h01 h1a
    ⟨hs.1, hs.2.trans (min_le_right _ _)⟩
  have htI : t ∈ Ico u₀ a := ⟨ht.1, ht.2.trans_lt h1a⟩
  have hxI : x ∈ Icc 0 (r (u₀,a)) := ⟨hx.1, hx.2.trans hr₁.2⟩
  have hxt : r (u₀,t) ≤ x := by
    apply (endTime_le_iff hd hΛ hDp hv hu htI hxI).mp
    rw [hts]
    exact hs.2.trans (min_le_left _ _)
  have hx' : x ∈ Icc (r (u₀,t)) (r (u₀,a)) := ⟨hxt, hxI.2⟩
  have hp := (label_mem_deltaP hd hΛ hDp hv hu htI hx').1
  have hVle := sliceInverse_monotone hd hΛ hDp hv hu hxI
    ⟨hr₁.1.le, hr₁.2⟩ hx.2
  rw [generatorRadius_eq' hd hΛ hDp hv hu hts.symm htI hx']
  exact ⟨(t, sliceInverse r u₀ a x),
    ⟨ht.1, ht.2, (Mg155.mem_deltaP_iff.mp hp).2.1, hVle⟩,
    by simp [Cont180.chartMap, hts]⟩

/-- Graph node MG-VOL#iterated (WCC2 L1028–1033): every point sampled by
the Bondi-coordinate iterated integral belongs to the truncation. -/
lemma slicePoint_mem_truncatedDomain {r₁ u₁ s y : ℝ}
    (hr₁ : r₁ ∈ Ioc 0 (r (u₀,a))) (h01 : u₀ ≤ u₁) (h1a : u₁ < a)
    (h1v : u₁ ≤ sliceInverse r u₀ a r₁)
    (hs : s ∈ Icc (Mg155.uB D r u₀) (Mg155.uB D r u₁))
    (hy : y ∈ Icc 0 (generatorRadius hd hDp hv hu s r₁)) :
    (s, y) ∈ truncatedDomain D r u₀ u₁ (sliceInverse r u₀ a r₁) := by
  obtain ⟨t, ht, hts⟩ := uB_exists_time hd hΛ hDp hv hu h01 h1a hs
  have htI : t ∈ Ico u₀ a := ⟨ht.1, ht.2.trans_lt h1a⟩
  have hV := sliceInverse_spec hd hDp hv hu ⟨hr₁.1.le, hr₁.2⟩
  have htV : t ≤ sliceInverse r u₀ a r₁ := ht.2.trans h1v
  have hc : r (u₀,t) ≤ r₁ := by
    rw [← hV.2]
    exact (radius_slice_strictMono hd hDp hv hu).monotoneOn
      ⟨ht.1, htI.2.le⟩ hV.1 htV
  rw [generatorRadius_eq' hd hΛ hDp hv hu hts.symm htI ⟨hc, hr₁.2⟩] at hy
  rw [← radius_cut_image hd hDp hv ⟨hu.1.trans ht.1, htI.2⟩ ⟨htV, hV.1.2⟩] at hy
  obtain ⟨v, hv', hvy⟩ := hy
  exact ⟨(t, v), ⟨ht.1, ht.2, hv'.1, hv'.2⟩, Prod.ext hts hvy⟩

end
end CriticalCollapse.Mgi257
