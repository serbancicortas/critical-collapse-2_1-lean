module

public import CriticalCollapse.Proofs.Mgi284.WeightedMeasure
public import CriticalCollapse.Proofs.Mgi257.Main

@[expose] public section
namespace CriticalCollapse.Mgi284
open Set Filter Topology MeasureTheory Mgd230 Mg155 Cont180 Mgv242 Mgp282 Mgh1290

/-- Graph node `MG-H1-IMP#weighted-energy`:
the centre-inclusive generator chart and its volume Jacobian are continuous on
the compact stopped generator parameter domain. -/
theorem mgH1Imp_generator_chart {k : ℕ} {Λ R : ℝ} {φd : ℝ → ℝ}
    {D : Set (ℝ × ℝ)} {Ω r φ : ℝ × ℝ → ℝ} {a : ℝ}
    (hΛ : Λ < 0) (hd : IsDevelopment k Λ R φd D Ω r φ)
    (hDp : deltaP a ⊆ D) (hv : ∀ q ∈ deltaP a, 0 < partialV D r q)
    {u₀ : ℝ} (hu : u₀ ∈ Ico 0 a) {r₁ : ℝ} (hr₁ : r₁ ∈ Ioc 0 (r (u₀,a)))
    {u₁ : ℝ} (h01 : u₀ ≤ u₁) (h1a : u₁ < a) :
    let Om := (Icc 0 r₁ ×ˢ Icc (uB D r u₀) (uB D r u₁)) ∩
      {p : ℝ × ℝ | p.2 ≤ generatorEndTime D r u₀ a p.1}
    IsCompact Om ∧
      ContinuousOn (fun p : ℝ × ℝ => (p.2, generatorRadius hd hDp hv hu p.2 p.1)) Om ∧
      ContinuousOn (fun p : ℝ × ℝ => volumeForm hd hDp hv hu p.2 p.1) Om := by
  dsimp only
  have ha : 0 < a := hu.1.trans_lt hu.2
  have hm' := uB_strictMono hd hDp hΛ ha.le
  set s0 := uB D r u₀
  set s1 := uB D r u₁
  have hs01 : s0 ≤ s1 := hm'.monotoneOn ⟨hu.1, hu.2.le⟩ ⟨hu.1.trans h01, h1a.le⟩ h01
  set Om : Set (ℝ × ℝ) := (Icc 0 r₁ ×ˢ Icc s0 s1) ∩ {p | p.2 ≤ generatorEndTime D r u₀ a p.1}
  have hI01 : Icc 0 r₁ ⊆ Icc 0 (r (u₀, a)) := Icc_subset_Icc_right hr₁.2
  have hOm_facts : ∀ x s, (x, s) ∈ Om → ∃ t ∈ Icc u₀ u₁, uB D r t = s ∧
      r (u₀, t) ≤ x ∧ x ∈ Icc 0 r₁ := by
    rintro x s ⟨⟨hx, hs⟩, hse⟩
    obtain ⟨t, ht, hts⟩ := uB_exists_time hd hΛ hDp hv hu h01 h1a hs
    refine ⟨t, ht, hts, ?_, hx⟩
    have htI : t ∈ Ico u₀ a := ⟨ht.1, ht.2.trans_lt h1a⟩
    rw [← endTime_le_iff hd hΛ hDp hv hu htI (hI01 hx), hts]
    exact hse
  have hOm_closed : IsClosed Om := by
    have hc : ContinuousOn (fun p : ℝ × ℝ => generatorEndTime D r u₀ a p.1 - p.2)
        (Icc 0 r₁ ×ˢ Icc s0 s1) :=
      ((endTime_continuousOn hd hΛ hDp hv hu).comp continuousOn_fst
        (fun p hp => hI01 hp.1)).sub continuousOn_snd
    have := hc.preimage_isClosed_of_isClosed (isClosed_Icc.prod isClosed_Icc)
      (isClosed_Ici (a := (0 : ℝ)))
    convert this using 2
    ext p
    simp [sub_nonneg]
  have hOm_compact : IsCompact Om :=
    (isCompact_Icc.prod isCompact_Icc).of_isClosed_subset hOm_closed inter_subset_left
  refine ⟨hOm_compact, ?_, ?_⟩
  all_goals

    set T : ℝ → ℝ := Function.invFunOn (uB D r) (Icc 0 a)
    have hTc : ContinuousOn T (uB D r '' Icc 0 a) :=
      Gt36P.Chart.gt36_continuousOn_invFunOn isCompact_Icc (uB_continuous hd hDp hΛ ha.le)
        hm'.injOn
    have hTt : ∀ t ∈ Icc 0 a, T (uB D r t) = t := fun t ht => hm'.injOn.leftInvOn_invFunOn ht
    have hs_img : ∀ p ∈ Om, p.2 ∈ uB D r '' Icc 0 a := by
      rintro ⟨x, s⟩ hp
      obtain ⟨t, ht, hts, -⟩ := hOm_facts x s hp
      exact ⟨t, ⟨hu.1.trans ht.1, (ht.2.trans_lt h1a).le⟩, hts⟩
    have hVc : ContinuousOn (sliceInverse r u₀ a) (Icc 0 (r (u₀, a))) :=
      sliceInverse_continuousOn hd hΛ hDp hv hu
    have hcT : ContinuousOn (fun p : ℝ × ℝ => T p.2) Om := hTc.comp continuousOn_snd hs_img
    have hcV : ContinuousOn (fun p : ℝ × ℝ => sliceInverse r u₀ a p.1) Om :=
      hVc.comp continuousOn_fst (fun p hp => hI01 hp.1.1)
    have hmapD : ∀ p ∈ Om, (T p.2, sliceInverse r u₀ a p.1) ∈ deltaP a ∧
        (u₀, sliceInverse r u₀ a p.1) ∈ deltaP a ∧
        (p.2, r (T p.2, sliceInverse r u₀ a p.1)) ∈ bondiImage D r a := by
      rintro ⟨x, s⟩ hp
      obtain ⟨t, ht, hts, hxt, hx⟩ := hOm_facts x s hp
      have htI : t ∈ Ico u₀ a := ⟨ht.1, ht.2.trans_lt h1a⟩
      have hTs : T s = t := by rw [← hts]; exact hTt t ⟨hu.1.trans ht.1, htI.2.le⟩
      have hx' : x ∈ Icc (r (u₀, t)) (r (u₀, a)) := ⟨hxt, hr₁.2.trans' hx.2⟩
      obtain ⟨hp1, hp2⟩ := label_mem_deltaP hd hΛ hDp hv hu htI hx'
      refine ⟨by simpa [hTs] using hp1, hp2, ?_⟩
      simp only [hTs]
      exact ⟨(t, sliceInverse r u₀ a x), by simpa [hTs] using hp1, by simp [chartMap, hts]⟩
    have hAc : ContinuousOn (partialV D r) D := fun p hp =>
      (Cont180.dn_dA hd.2.2.2.2.2.1 hp).continuousWithinAt
    have hrc : ContinuousOn r D := hd.2.2.2.2.2.1.2.2.2.1.continuousOn
    have c1 : ContinuousOn (fun p : ℝ × ℝ => (p.2, r (T p.2, sliceInverse r u₀ a p.1))) Om :=
      continuousOn_snd.prodMk (hrc.comp (hcT.prodMk hcV) (fun p hp => hDp (hmapD p hp).1))
    have cA1 : ContinuousOn (fun p : ℝ × ℝ => partialV D r (T p.2, sliceInverse r u₀ a p.1)) Om :=
      hAc.comp (hcT.prodMk hcV) (fun p hp => hDp (hmapD p hp).1)
    have cA2 : ContinuousOn (fun p : ℝ × ℝ => partialV D r (u₀, sliceInverse r u₀ a p.1)) Om :=
      hAc.comp (continuousOn_const.prodMk hcV) (fun p hp => hDp (hmapD p hp).2.1)
    have cW := cA1.div cA2 (fun p hp => (hv _ (hmapD p hp).2.1).ne')
    first
    | refine c1.congr ?_
      rintro ⟨x,s⟩ hp
      obtain ⟨t, ht, hts, hxt, hx⟩ := hOm_facts x s hp
      have htI : t ∈ Ico u₀ a := ⟨ht.1, ht.2.trans_lt h1a⟩
      have hTs : T s = t := by rw [← hts]; exact hTt t ⟨hu.1.trans ht.1, htI.2.le⟩
      have hx' : x ∈ Icc (r (u₀,t)) (r (u₀,a)) := ⟨hxt, hr₁.2.trans' hx.2⟩
      change (s, generatorRadius hd hDp hv hu s x) = (s, r (T s, sliceInverse r u₀ a x))
      apply Prod.ext
      · rfl
      · exact (generatorRadius_eq' hd hΛ hDp hv hu hts.symm htI hx').trans
          (by rw [hTs])
    | refine cW.congr ?_
      rintro ⟨x,s⟩ hp
      obtain ⟨t, ht, hts, hxt, hx⟩ := hOm_facts x s hp
      have htI : t ∈ Ico u₀ a := ⟨ht.1, ht.2.trans_lt h1a⟩
      have hTs : T s = t := by rw [← hts]; exact hTt t ⟨hu.1.trans ht.1, htI.2.le⟩
      have hx' : x ∈ Icc (r (u₀,t)) (r (u₀,a)) := ⟨hxt, hr₁.2.trans' hx.2⟩
      change volumeForm hd hDp hv hu s x = partialV D r (T s, sliceInverse r u₀ a x) / partialV D r (u₀, sliceInverse r u₀ a x)
      rw [volumeForm_eq' hd hΛ hDp hv hu hts.symm htI hx', hTs]

end CriticalCollapse.Mgi284
