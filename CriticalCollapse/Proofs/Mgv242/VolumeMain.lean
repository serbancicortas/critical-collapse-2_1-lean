module

public import CriticalCollapse.Proofs.Mgv242.Volume

@[expose] public section
namespace CriticalCollapse.Mgv242
open Set Filter Topology Mgd230 MeasureTheory

section
variable {k : ℕ} {Λ R : ℝ} {φd : ℝ → ℝ} {D : Set (ℝ × ℝ)}
  {Ω r φ : ℝ × ℝ → ℝ} (hd : IsDevelopment k Λ R φd D Ω r φ)
  (hΛ : Λ < 0) {a : ℝ} (hDp : Mg155.deltaP a ⊆ D)
  (hv : ∀ q ∈ Mg155.deltaP a, 0 < partialV D r q)
  {u₀ : ℝ} (hu : u₀ ∈ Ico 0 a)
include hd hΛ hDp hv hu

/-- Fubini for the volume form (WCC2 l.1028-1033, MASS-GAP L335 `dVol = du dr = 𝐯 ds dr₀`):
for `E` continuous on the truncated Bondi domain `𝒟_{u₁,r₁}`,
`∫₀^{r₁}∫_{u₀}^{min(u_Γ(r̃),u₁)} E(χ_{u₀,r̃}(u)) 𝐯 du dr̃ = ∫_{u₀}^{u₁}∫₀^{r(χ_{u₀,r₁}(u))} E(u,r) dr du`
(all times are normalized by `u_B`). -/
theorem dVol_iterated {r₁ : ℝ} (hr₁ : r₁ ∈ Ioc 0 (r (u₀,a))) {u₁ : ℝ} (h01 : u₀ ≤ u₁)
    (h1a : u₁ < a) (h1v : u₁ ≤ sliceInverse r u₀ a r₁) {E : ℝ × ℝ → ℝ}
    (hE : ContinuousOn E (truncatedDomain D r u₀ u₁ (sliceInverse r u₀ a r₁))) :
    ∫ x in (0 : ℝ)..r₁, ∫ s in (Mg155.uB D r u₀)..(min (generatorEndTime D r u₀ a x)
        (Mg155.uB D r u₁)),
        E (s, generatorRadius hd hDp hv hu s x) * volumeForm hd hDp hv hu s x =
      ∫ s in (Mg155.uB D r u₀)..(Mg155.uB D r u₁),
        ∫ y in (0 : ℝ)..generatorRadius hd hDp hv hu s r₁, E (s, y) := by
  have ha : 0 ≤ a := hu.1.trans hu.2.le
  have hm := uB_strictMono hd hDp hΛ ha
  have hr₁' : r₁ ∈ Icc 0 (r (u₀,a)) := ⟨hr₁.1.le, hr₁.2⟩
  have hV1 := sliceInverse_spec hd hDp hv hu hr₁'
  set s0 := Mg155.uB D r u₀ with hs0
  set s1 := Mg155.uB D r u₁ with hs1
  have hs01 : s0 ≤ s1 :=
    hm.monotoneOn ⟨hu.1, hu.2.le⟩ ⟨hu.1.trans h01, h1a.le⟩ h01
  set F : ℝ → ℝ → ℝ := fun x s =>
    E (s, generatorRadius hd hDp hv hu s x) * volumeForm hd hDp hv hu s x with hF
  set Om : Set (ℝ × ℝ) := (Icc 0 r₁ ×ˢ Icc s0 s1) ∩
    {p | p.2 ≤ generatorEndTime D r u₀ a p.1} with hOm
  set Q : ℝ → ℝ → ℝ := fun x s => Om.indicator (fun p => F p.1 p.2) (x, s) with hQ
  have hI01 : Icc 0 r₁ ⊆ Icc 0 (r (u₀,a)) := Icc_subset_Icc_right hr₁.2
  -- facts about points of `Om`
  have hOm_facts : ∀ x s, (x, s) ∈ Om → ∃ t ∈ Icc u₀ u₁, Mg155.uB D r t = s ∧
      r (u₀,t) ≤ x ∧ x ∈ Icc 0 r₁ := by
    rintro x s ⟨⟨hx, hs⟩, hse⟩
    obtain ⟨t, ht, hts⟩ := uB_exists_time hd hΛ hDp hv hu h01 h1a hs
    refine ⟨t, ht, hts, ?_, hx⟩
    have htI : t ∈ Ico u₀ a := ⟨ht.1, ht.2.trans_lt h1a⟩
    rw [← endTime_le_iff hd hΛ hDp hv hu htI (hI01 hx), hts]
    exact hse
  -- closed and compact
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
  -- continuity of the integrand on `Om`
  have hFc : ContinuousOn (fun p : ℝ × ℝ => F p.1 p.2) Om := by
    set T : ℝ → ℝ := Function.invFunOn (Mg155.uB D r) (Icc 0 a) with hT
    have hTc : ContinuousOn T (Mg155.uB D r '' Icc 0 a) :=
      Gt36P.Chart.gt36_continuousOn_invFunOn isCompact_Icc (uB_continuous hd hDp hΛ ha)
        hm.injOn
    have hTt : ∀ t ∈ Icc 0 a, T (Mg155.uB D r t) = t := fun t ht =>
      hm.injOn.leftInvOn_invFunOn ht
    have hs_img : ∀ p ∈ Om, p.2 ∈ Mg155.uB D r '' Icc 0 a := by
      rintro ⟨x, s⟩ hp
      obtain ⟨t, ht, hts, -⟩ := hOm_facts x s hp
      exact ⟨t, ⟨hu.1.trans ht.1, (ht.2.trans_lt h1a).le⟩, hts⟩
    have hVc : ContinuousOn (sliceInverse r u₀ a) (Icc 0 (r (u₀,a))) :=
      sliceInverse_continuousOn hd hΛ hDp hv hu
    have hcT : ContinuousOn (fun p : ℝ × ℝ => T p.2) Om :=
      hTc.comp continuousOn_snd hs_img
    have hcV : ContinuousOn (fun p : ℝ × ℝ => sliceInverse r u₀ a p.1) Om :=
      hVc.comp continuousOn_fst (fun p hp => hI01 hp.1.1)
    have hmapD : ∀ p ∈ Om, (T p.2, sliceInverse r u₀ a p.1) ∈ Mg155.deltaP a ∧
        (u₀, sliceInverse r u₀ a p.1) ∈ Mg155.deltaP a ∧
        (p.2, r (T p.2, sliceInverse r u₀ a p.1)) ∈
          truncatedDomain D r u₀ u₁ (sliceInverse r u₀ a r₁) := by
      rintro ⟨x, s⟩ hp
      obtain ⟨t, ht, hts, hxt, hx⟩ := hOm_facts x s hp
      have htI : t ∈ Ico u₀ a := ⟨ht.1, ht.2.trans_lt h1a⟩
      have hTs : T s = t := by rw [← hts]; exact hTt t ⟨hu.1.trans ht.1, htI.2.le⟩
      have hx' : x ∈ Icc (r (u₀,t)) (r (u₀,a)) := ⟨hxt, hr₁.2.trans' hx.2⟩
      obtain ⟨hp1, hp2⟩ := label_mem_deltaP hd hΛ hDp hv hu htI hx'
      have hVle : sliceInverse r u₀ a x ≤ sliceInverse r u₀ a r₁ :=
        sliceInverse_monotone hd hΛ hDp hv hu (hI01 hx) hr₁' hx.2
      refine ⟨by simpa [hTs] using hp1, hp2, ?_⟩
      simp only [hTs]
      exact ⟨(t, sliceInverse r u₀ a x), ⟨ht.1, ht.2, (Mg155.mem_deltaP_iff.1 hp1).2.1,
        hVle⟩, by simp [Cont180.chartMap, hts]⟩
    have hAc : ContinuousOn (partialV D r) D := fun p hp =>
      (Cont180.dn_dA hd.2.2.2.2.2.1 hp).continuousWithinAt
    have hrc : ContinuousOn r D := hd.2.2.2.2.2.1.2.2.2.1.continuousOn.mono subset_rfl
    have c1 : ContinuousOn (fun p : ℝ × ℝ => (p.2, r (T p.2, sliceInverse r u₀ a p.1))) Om :=
      continuousOn_snd.prodMk (hrc.comp (hcT.prodMk hcV) (fun p hp => hDp (hmapD p hp).1))
    have cE := hE.comp c1 (fun p hp => (hmapD p hp).2.2)
    have cA1 : ContinuousOn (fun p : ℝ × ℝ => partialV D r (T p.2, sliceInverse r u₀ a p.1)) Om :=
      hAc.comp (hcT.prodMk hcV) (fun p hp => hDp (hmapD p hp).1)
    have cA2 : ContinuousOn (fun p : ℝ × ℝ => partialV D r (u₀, sliceInverse r u₀ a p.1)) Om :=
      hAc.comp (continuousOn_const.prodMk hcV) (fun p hp => hDp (hmapD p hp).2.1)
    have cG := cE.mul (cA1.div cA2 (fun p hp => (hv _ (hmapD p hp).2.1).ne'))
    refine cG.congr ?_
    rintro ⟨x, s⟩ hp
    obtain ⟨t, ht, hts, hxt, hx⟩ := hOm_facts x s hp
    have htI : t ∈ Ico u₀ a := ⟨ht.1, ht.2.trans_lt h1a⟩
    have hTs : T s = t := by rw [← hts]; exact hTt t ⟨hu.1.trans ht.1, htI.2.le⟩
    have hx' : x ∈ Icc (r (u₀,t)) (r (u₀,a)) := ⟨hxt, hr₁.2.trans' hx.2⟩
    show F x s = E (s, r (T s, _)) * (partialV D r (T s, _) / partialV D r (u₀, _))
    rw [hTs]
    simp only [hF]
    rw [generatorRadius_eq' hd hΛ hDp hv hu hts.symm htI hx',
      volumeForm_eq' hd hΛ hDp hv hu hts.symm htI hx']
  -- integrability of `Q`
  have hQint : IntegrableOn (Function.uncurry Q) (uIoc 0 r₁ ×ˢ uIoc s0 s1) := by
    have h1 : Function.uncurry Q = Om.indicator (fun p : ℝ × ℝ => F p.1 p.2) := by
      funext ⟨x, s⟩; rfl
    rw [h1]
    exact ((integrable_indicator_iff hOm_closed.measurableSet).2
      (hFc.integrableOn_compact hOm_compact)).integrableOn
  rw [show (∫ x in (0 : ℝ)..r₁, ∫ s in s0..(min (generatorEndTime D r u₀ a x) s1), F x s) =
      ∫ x in (0 : ℝ)..r₁, ∫ s in s0..s1, Q x s from ?_]
  swap
  · refine intervalIntegral.integral_congr (fun x hx => ?_)
    rw [uIcc_of_le hr₁.1.le] at hx
    have hxI := hI01 hx
    have hVx := sliceInverse_spec hd hDp hv hu hxI
    have hmin : s0 ≤ min (generatorEndTime D r u₀ a x) s1 := by
      refine le_min ?_ hs01
      exact hm.monotoneOn ⟨hu.1, hu.2.le⟩ ⟨hu.1.trans hVx.1.1, hVx.1.2⟩ hVx.1.1
    rw [intervalIntegral.integral_of_le hmin, intervalIntegral.integral_of_le hs01,
      ← integral_Icc_eq_integral_Ioc, ← integral_Icc_eq_integral_Ioc]
    have e1 : ∫ s in Icc s0 s1, Q x s =
        ∫ s in Icc s0 s1, (Iic (generatorEndTime D r u₀ a x)).indicator (F x) s := by
      refine setIntegral_congr_fun measurableSet_Icc (fun s hs => ?_)
      by_cases hse : s ≤ generatorEndTime D r u₀ a x
      · have hmem : (x, s) ∈ Om := ⟨⟨hx, hs⟩, hse⟩
        show Om.indicator (fun p : ℝ × ℝ => F p.1 p.2) (x, s) = _
        rw [indicator_of_mem hmem, indicator_of_mem (show s ∈ Iic _ from hse)]
      · have hmem : (x, s) ∉ Om := fun h => hse h.2
        show Om.indicator (fun p : ℝ × ℝ => F p.1 p.2) (x, s) = _
        rw [indicator_of_notMem hmem, indicator_of_notMem (show s ∉ Iic _ from hse)]
    have hset : Icc s0 s1 ∩ Iic (generatorEndTime D r u₀ a x) =
        Icc s0 (min (generatorEndTime D r u₀ a x) s1) := by
      ext s
      simp only [mem_inter_iff, mem_Icc, mem_Iic, le_min_iff]
      tauto
    rw [e1, setIntegral_indicator measurableSet_Iic, hset]
  rw [intervalIntegral_intervalIntegral_swap hQint]
  refine intervalIntegral.integral_congr (fun s hs => ?_)
  rw [uIcc_of_le hs01] at hs
  obtain ⟨t, ht, hts⟩ := uB_exists_time hd hΛ hDp hv hu h01 h1a hs
  have htI : t ∈ Ico u₀ a := ⟨ht.1, ht.2.trans_lt h1a⟩
  have htV : t ≤ sliceInverse r u₀ a r₁ := ht.2.trans h1v
  have hc : r (u₀,t) ≤ r₁ := by
    rw [← hV1.2]
    exact (radius_slice_strictMono hd hDp hv hu).monotoneOn ⟨htI.1, htI.2.le⟩ hV1.1 htV
  have hc0 : 0 ≤ r (u₀,t) :=
    slice_radius_nonneg hd hΛ hDp hv hu ⟨le_rfl, hu.2.le⟩ hu.2 ⟨htI.1, htI.2.le⟩
  have hstep := slice_change_of_variables hd hΛ hDp hv hu htI hc hr₁.2
    (g := fun y => E (s, y)) (by
      rw [← hts]; exact slice_continuity hd hΛ hDp hv hu hr₁ h1a h1v hE ht)
  rw [← hts] at hstep ⊢
  rw [← hstep]
  rw [intervalIntegral.integral_of_le hr₁.1.le, intervalIntegral.integral_of_le hc,
    ← integral_Icc_eq_integral_Ioc, ← integral_Icc_eq_integral_Ioc]
  have hs' : Mg155.uB D r t ∈ Icc s0 s1 := hts ▸ hs
  have e2 : ∫ x in Icc 0 r₁, Q x (Mg155.uB D r t) =
      ∫ x in Icc 0 r₁, (Icc (r (u₀,t)) r₁).indicator (fun x => F x (Mg155.uB D r t)) x := by
    refine setIntegral_congr_fun measurableSet_Icc (fun x hx => ?_)
    have hxI := hI01 hx
    have hiff := endTime_le_iff hd hΛ hDp hv hu htI hxI
    by_cases hxc : r (u₀,t) ≤ x
    · have hmem : (x, Mg155.uB D r t) ∈ Om := ⟨⟨hx, hs'⟩, hiff.2 hxc⟩
      show Om.indicator (fun p : ℝ × ℝ => F p.1 p.2) (x, Mg155.uB D r t) = _
      rw [indicator_of_mem hmem, indicator_of_mem (show x ∈ Icc (r (u₀,t)) r₁ from ⟨hxc, hx.2⟩)]
    · have hmem : (x, Mg155.uB D r t) ∉ Om := fun h => hxc (hiff.1 h.2)
      show Om.indicator (fun p : ℝ × ℝ => F p.1 p.2) (x, Mg155.uB D r t) = _
      rw [indicator_of_notMem hmem,
        indicator_of_notMem (show x ∉ Icc (r (u₀,t)) r₁ from fun h => hxc h.1)]
  have hset2 : Icc 0 r₁ ∩ Icc (r (u₀,t)) r₁ = Icc (r (u₀,t)) r₁ := by
    ext x
    simp only [mem_inter_iff, mem_Icc]
    constructor
    · rintro ⟨-, h⟩; exact h
    · rintro h; exact ⟨⟨hc0.trans h.1, h.2⟩, h⟩
  rw [e2, setIntegral_indicator measurableSet_Icc, hset2]

end
end CriticalCollapse.Mgv242
