module

public import CriticalCollapse.Proofs.Mgh1o297.CutoffGeometry

@[expose] public section
namespace CriticalCollapse.Mgh1o297

open Set Filter Topology MeasureTheory Mgd230 Mg155 Cont180 Mgv242 Mgp282 Mgh1290
open scoped ENNReal

section WeightedGeneratorTransport

variable {k : ℕ} {Λ R : ℝ} {φd : ℝ → ℝ} {D : Set (ℝ × ℝ)}
  {Ω r φ : ℝ × ℝ → ℝ} {a : ℝ}
variable (hΛ : Λ < 0) (hd : IsDevelopment k Λ R φd D Ω r φ)
  {ρ₀ : ℝ} (hρ₀ : ρ₀ ∈ Ioc 0 R) (hm : Elem.dataMass Λ R φd ρ₀ < 1)
  (hDp : deltaP a ⊆ D) (hv : ∀ q ∈ deltaP a, 0 < partialV D r q) (ha2 : a ≤ 2 * ρ₀)
include hΛ hd hρ₀ hm hDp hv ha2

def cutoffOm (D : Set (ℝ × ℝ)) (r : ℝ × ℝ → ℝ) (a u r₀ : ℝ) : Set (ℝ × ℝ) :=
  (Icc r₀ (r (0, a)) ×ˢ Icc 0 (uB D r u)) ∩ {p : ℝ × ℝ | p.2 ≤ stopTime D r a u r₀ p.1}

lemma stopTime_at_r0 {u r₀ : ℝ} (hu_pos : 0 < u) (hua : u < a) (hr₀ : r₀ ∈ Ioc 0 (r (u, a))) :
    stopTime D r a u r₀ r₀ = 0 := by
  have ha : 0 < a := hu_pos.trans hua
  have hru_le : r (u, a) ≤ r (0, a) :=
    radius_decreasing hd hΛ hDp hv ⟨le_rfl, ha⟩ hρ₀ hm ha2 (t := u) ⟨hu_pos.le, hua⟩ hua.le le_rfl
  have hm_uB := uB_strictMono hd hDp hΛ ha.le
  have hsU_pos : 0 < uB D r u := by
    rw [show (0 : ℝ) = uB D r 0 by simp [uB]]
    exact hm_uB ⟨le_rfl, ha.le⟩ ⟨hu_pos.le, hua.le⟩ hu_pos
  have hx0_le : r₀ ≤ xCut D r a r₀ (uB D r u) := by
    rcases (xCut_spec hΛ hd hρ₀ hm hDp hv ha2 hu_pos hua hr₀).2.1 with ⟨h, _⟩ | h
    · exact h.le
    · rw [mem_singleton_iff] at h; linarith [hr₀.2, hru_le, h]
  have hst : stopTime D r a u r₀ r₀ = sCut D r a u r₀ r₀ := by
    dsimp only [stopTime]; exact ite_eq_left_iff.mpr fun h => False.elim (h hx0_le)
  rw [hst]
  have hx0 := (xCut_spec hΛ hd hρ₀ hm hDp hv ha2 hu_pos hua hr₀).1
  have hs0 := (sCut_spec hΛ hd hρ₀ hm hDp hv ha2 hu_pos hua hr₀).2.2.2.2.2.2 0 ⟨le_rfl, hsU_pos.le⟩
  rwa [hx0] at hs0

lemma cutoff_om_data {u r₀ : ℝ} (hu_pos : 0 < u) (hua : u < a) (hr₀ : r₀ ∈ Ioc 0 (r (u, a)))
    (hu0 : (0 : ℝ) ∈ Ico 0 a)
    {S : ℝ × ℝ → ℝ} (hS : ContinuousOn S (cutoffBondi D r a u r₀)) :
    let T := Function.invFunOn (uB D r) (Icc 0 a)
    let Om := cutoffOm D r a u r₀
    IsClosed Om ∧ IsCompact Om ∧
    (∀ p ∈ Om, ∃ t ∈ Icc 0 u, uB D r t = p.2 ∧ T p.2 = t ∧
      r (0, t) ≤ p.1 ∧ (t, sliceInverse r 0 a p.1) ∈ deltaP a ∧
      (0, sliceInverse r 0 a p.1) ∈ deltaP a ∧
      (p.2, r (t, sliceInverse r 0 a p.1)) ∈ cutoffBondi D r a u r₀) ∧
    ContinuousOn (fun p : ℝ × ℝ =>
      S (p.2, generatorRadius hd hDp hv hu0 p.2 p.1) * volumeForm hd hDp hv hu0 p.2 p.1) Om ∧
    (∀ p ∈ Om, 0 ≤ volumeForm hd hDp hv hu0 p.2 p.1) := by
  classical
  intro T Om
  have ha : 0 < a := hu_pos.trans hua
  have hm_uB := uB_strictMono hd hDp hΛ ha.le
  have hz_uB : uB D r 0 = 0 := by simp [uB]
  have hru_le : r (u, a) ≤ r (0, a) :=
    radius_decreasing hd hΛ hDp hv ⟨le_rfl, ha⟩ hρ₀ hm ha2 (t := u) ⟨hu_pos.le, hua⟩ hua.le le_rfl
  have hr0_le : r₀ ≤ r (0, a) := hr₀.2.trans hru_le
  have hst0 := stopTime_at_r0 hΛ hd hρ₀ hm hDp hv ha2 hu_pos hua hr₀
  obtain ⟨-, hcb_yes⟩ := stopTime_cutoff_facts hΛ hd hρ₀ hm hDp hv ha2 hu_pos hua hr₀
  have hTc : ContinuousOn T (uB D r '' Icc 0 a) :=
    Gt36P.Chart.gt36_continuousOn_invFunOn isCompact_Icc (uB_continuous hd hDp hΛ ha.le) hm_uB.injOn
  have hTt : ∀ t ∈ Icc 0 a, T (uB D r t) = t := fun t ht => hm_uB.injOn.leftInvOn_invFunOn ht
  have hVc : ContinuousOn (sliceInverse r 0 a) (Icc 0 (r (0, a))) :=
    sliceInverse_continuousOn hd hΛ hDp hv hu0
  have hI0a : Icc r₀ (r (0, a)) ⊆ Icc 0 (r (0, a)) := Icc_subset_Icc_left hr₀.1.le
  have hst_cont := stopTime_continuousOn hΛ hd hρ₀ hm hDp hv ha2 hu_pos hua hr₀
  have hOm_closed : IsClosed Om := by
    have hc : ContinuousOn (fun p : ℝ × ℝ => stopTime D r a u r₀ p.1 - p.2)
        (Icc r₀ (r (0, a)) ×ˢ Icc 0 (uB D r u)) :=
      (hst_cont.comp continuousOn_fst fun _ hp => hp.1).sub continuousOn_snd
    convert hc.preimage_isClosed_of_isClosed (isClosed_Icc.prod isClosed_Icc)
      (isClosed_Ici (a := (0 : ℝ))) using 2
    ext p; simp [Om, cutoffOm, sub_nonneg]
  have hOm_comp : IsCompact Om :=
    (isCompact_Icc.prod isCompact_Icc).of_isClosed_subset hOm_closed inter_subset_left
  have hmap : ∀ p ∈ Om, ∃ t ∈ Icc 0 u, uB D r t = p.2 ∧ T p.2 = t ∧
      r (0, t) ≤ p.1 ∧ (t, sliceInverse r 0 a p.1) ∈ deltaP a ∧
      (0, sliceInverse r 0 a p.1) ∈ deltaP a ∧
      (p.2, r (t, sliceInverse r 0 a p.1)) ∈ cutoffBondi D r a u r₀ := by
    rintro ⟨x, s⟩ ⟨⟨hx, hs⟩, hle⟩
    dsimp only at hx hs hle
    obtain ⟨t, ht, hts⟩ := uB_exists_time hd hΛ hDp hv hu0 hu_pos.le hua (by rwa [hz_uB])
    have hTs : T s = t := by dsimp only [T]; rw [← hts]; exact hTt t ⟨ht.1, ht.2.trans_lt hua |>.le⟩
    have hV := sliceInverse_spec hd hDp hv hu0 (hI0a hx)
    have htv : t ≤ sliceInverse r 0 a x := by
      rcases eq_or_lt_of_le hx.1 with rfl | hx_gt
      · have hs0 : s = 0 := le_antisymm (hle.trans hst0.le) hs.1
        have ht0 : t = 0 := hm_uB.injOn ⟨ht.1, ht.2.trans_lt hua |>.le⟩ ⟨le_rfl, ha.le⟩
          (hts.trans (hs0.trans hz_uB.symm))
        rw [ht0]; exact hV.1.1
      · have hs_end := hle.trans (hcb_yes x ⟨hx_gt, hx.2⟩).2.1
        rw [← hts] at hs_end
        by_contra hlt
        exact absurd (hm_uB hV.1 ⟨ht.1, ht.2.trans_lt hua |>.le⟩ (not_le.mp hlt)) hs_end.not_gt
    have htI : t ∈ Ico 0 a := ⟨ht.1, ht.2.trans_lt hua⟩
    have hrt : r (0, t) ≤ x := by
      rw [← hV.2]
      exact (radius_slice_strictMono hd hDp hv hu0).monotoneOn ⟨ht.1, htI.2.le⟩ hV.1 htv
    have hcb_pt : (s, r (t, sliceInverse r 0 a x)) ∈ cutoffBondi D r a u r₀ := by
      rw [← generatorRadius_eq' hd hΛ hDp hv hu0 hts.symm htI ⟨hrt, hx.2⟩]
      rcases eq_or_lt_of_le hx.1 with rfl | hx_gt
      · have hs0 : s = 0 := le_antisymm (hle.trans hst0.le) hs.1
        have h0s : uB D r 0 = s := hz_uB.trans hs0.symm
        have hz00 : r (0, 0) = 0 := (hd.2.2.2.2.2.2.1 _ (slice_mem hDp hu0 ⟨le_rfl, ha.le⟩)).2.mpr rfl
        refine ⟨0, ⟨le_rfl, hu_pos.le⟩, h0s.symm, ?_⟩
        rw [generatorRadius_eq' hd hΛ hDp hv hu0 h0s.symm ⟨le_rfl, ha⟩
          (by rw [hz00]; exact ⟨hr₀.1.le, hr0_le⟩), hV.2]
        exact ⟨le_rfl, hr0_le⟩
      · exact (hcb_yes x ⟨hx_gt, hx.2⟩).2.2.2.1 s ⟨hs.1, hle⟩
    exact ⟨t, ht, hts, hTs, hrt, mem_deltaP_iff.mpr ⟨ht.1, htv, hV.1.2, htI.2⟩,
      mem_deltaP_iff.mpr ⟨le_rfl, hV.1.1, hV.1.2, ha⟩, hcb_pt⟩
  have hGc : ContinuousOn (fun p : ℝ × ℝ =>
      S (p.2, generatorRadius hd hDp hv hu0 p.2 p.1) * volumeForm hd hDp hv hu0 p.2 p.1) Om := by
    have hs_img : ∀ p ∈ Om, p.2 ∈ uB D r '' Icc 0 a := fun p hp =>
      let ⟨t, ht, hts, _⟩ := hmap p hp; ⟨t, ⟨ht.1, ht.2.trans_lt hua |>.le⟩, hts⟩
    have hcT : ContinuousOn (fun p : ℝ × ℝ => T p.2) Om := hTc.comp continuousOn_snd hs_img
    have hcV : ContinuousOn (fun p : ℝ × ℝ => sliceInverse r 0 a p.1) Om :=
      hVc.comp continuousOn_fst fun _ hp => hI0a hp.1.1
    have hAc : ContinuousOn (partialV D r) D := fun p hp => (Cont180.dn_dA hd.2.2.2.2.2.1 hp).continuousWithinAt
    have hrc : ContinuousOn r D := hd.2.2.2.2.2.1.2.2.2.1.continuousOn
    have c1 : ContinuousOn (fun p : ℝ × ℝ => (p.2, r (T p.2, sliceInverse r 0 a p.1))) Om :=
      continuousOn_snd.prodMk (hrc.comp (hcT.prodMk hcV) fun p hp =>
        let ⟨_, _, _, hTs, _, hp1, _⟩ := hmap p hp; hDp (hTs ▸ hp1))
    have cS : ContinuousOn (fun p : ℝ × ℝ => S (p.2, r (T p.2, sliceInverse r 0 a p.1))) Om :=
      hS.comp c1 fun p hp => let ⟨_, _, _, hTs, _, _, _, hcb⟩ := hmap p hp; hTs ▸ hcb
    have cA1 : ContinuousOn (fun p : ℝ × ℝ => partialV D r (T p.2, sliceInverse r 0 a p.1)) Om :=
      hAc.comp (hcT.prodMk hcV) fun p hp => let ⟨_, _, _, hTs, _, hp1, _⟩ := hmap p hp; hDp (hTs ▸ hp1)
    have cA2 : ContinuousOn (fun p : ℝ × ℝ => partialV D r (0, sliceInverse r 0 a p.1)) Om :=
      hAc.comp (continuousOn_const.prodMk hcV) fun p hp =>
        let ⟨_, _, _, _, _, _, hp2, _⟩ := hmap p hp; hDp hp2
    refine (cS.mul (cA1.div cA2 fun p hp =>
      let ⟨_, _, _, _, _, _, hp2, _⟩ := hmap p hp; (hv _ hp2).ne')).congr ?_
    rintro ⟨x, s⟩ hp
    obtain ⟨t, ht, hts, hTs, hrt, _⟩ := hmap (x, s) hp
    dsimp only at hts hTs hrt hp
    have htI : t ∈ Ico 0 a := ⟨ht.1, ht.2.trans_lt hua⟩
    simp only [Pi.mul_apply, Pi.div_apply]
    rw [hTs, generatorRadius_eq' hd hΛ hDp hv hu0 hts.symm htI ⟨hrt, hp.1.1.2⟩,
      volumeForm_eq' hd hΛ hDp hv hu0 hts.symm htI ⟨hrt, hp.1.1.2⟩]
  have hvol_nn : ∀ p ∈ Om, 0 ≤ volumeForm hd hDp hv hu0 p.2 p.1 := by
    rintro ⟨x, s⟩ hp
    obtain ⟨t, ht, hts, -, hrt, hp1, hp2, -⟩ := hmap (x, s) hp
    dsimp only at hts hrt hp
    rw [volumeForm_eq' hd hΛ hDp hv hu0 hts.symm ⟨ht.1, ht.2.trans_lt hua⟩ ⟨hrt, hp.1.1.2⟩]
    exact div_nonneg (hv _ hp1).le (hv _ hp2).le
  exact ⟨hOm_closed, hOm_comp, hmap, hGc, hvol_nn⟩

lemma cutoff_slice_intervalIntegrable {u r₀ : ℝ} (hu_pos : 0 < u) (hua : u < a)
    (hr₀ : r₀ ∈ Ioc 0 (r (u, a))) {F : ℝ × ℝ → ℝ} (hF : ContinuousOn F (cutoffBondi D r a u r₀)) :
    let T := Function.invFunOn (uB D r) (Icc 0 a)
    (∀ s ∈ Icc 0 (uB D r u), r₀ ≤ r (T s, a) ∧
      IntervalIntegrable (fun y => F (s, y)) volume r₀ (r (T s, a))) ∧
    IntervalIntegrable (fun s => ∫ y in r₀..(r (T s, a)), F (s, y)) volume 0 (uB D r u) := by
  classical
  intro T
  have hu0 : 0 ∈ Ico 0 a := ⟨le_rfl, hu_pos.trans hua⟩
  have ha : 0 < a := hu_pos.trans hua
  have hm_uB := uB_strictMono hd hDp hΛ ha.le
  have hz_uB : uB D r 0 = 0 := by simp [uB]
  have hsU_pos : 0 < uB D r u := by
    rw [← hz_uB]; exact hm_uB ⟨le_rfl, ha.le⟩ ⟨hu_pos.le, hua.le⟩ hu_pos
  have hTt : ∀ t ∈ Icc 0 a, T (uB D r t) = t := fun t ht => hm_uB.injOn.leftInvOn_invFunOn ht
  have hcb_comp := cutoffBondi_isCompact hΛ hd hDp hv hu_pos.le hua hr₀.1
  have hru_t : ∀ s ∈ Icc 0 (uB D r u), r₀ ≤ r (T s, a) ∧
      ContinuousOn (fun y => F (s, y)) (Icc r₀ (r (T s, a))) := by
    intro s hs
    obtain ⟨t, ht, hts⟩ := uB_exists_time hd hΛ hDp hv hu0 hu_pos.le hua (by rwa [hz_uB])
    have hTs : T s = t := by dsimp only [T]; rw [← hts]; exact hTt t ⟨ht.1, ht.2.trans_lt hua |>.le⟩
    have hle : r₀ ≤ r (T s, a) := by
      rw [hTs]
      exact hr₀.2.trans (radius_decreasing hd hΛ hDp hv ⟨ht.1, ht.2.trans_lt hua⟩ hρ₀ hm ha2
        (t := u) ⟨ht.2, hua⟩ hua.le le_rfl)
    have hmap_y : MapsTo (fun y => (s, y)) (Icc r₀ (r (T s, a))) (cutoffBondi D r a u r₀) :=
      fun y hy => ⟨t, ht, hts.symm, hTs ▸ hy⟩
    exact ⟨hle, hF.comp (continuousOn_const.prodMk continuousOn_id) hmap_y⟩
  refine ⟨fun s hs => ⟨(hru_t s hs).1, (hru_t s hs).2.intervalIntegrable_of_Icc (hru_t s hs).1⟩, ?_⟩
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hsU_pos.le]
  have hcb_int : Integrable (Function.uncurry fun s y => (cutoffBondi D r a u r₀).indicator F (s, y))
      volume := by
    have h_eq : (Function.uncurry fun s y => (cutoffBondi D r a u r₀).indicator F (s, y)) =
        (cutoffBondi D r a u r₀).indicator F := by funext ⟨s, y⟩; rfl
    rw [h_eq, integrable_indicator_iff hcb_comp.isClosed.measurableSet]
    exact hF.integrableOn_compact hcb_comp
  have hcb_int' : Integrable (Function.uncurry fun s y => (cutoffBondi D r a u r₀).indicator F (s, y))
      ((volume : Measure ℝ).prod volume) := by
    rwa [← Measure.volume_eq_prod]
  refine hcb_int'.integral_prod_left.integrableOn.congr_fun (fun s hs => ?_) measurableSet_Ioc
  obtain ⟨t, ht, hts⟩ := uB_exists_time hd hΛ hDp hv hu0 hu_pos.le hua
    (by rw [hz_uB]; exact ⟨hs.1.le, hs.2⟩)
  have hTs : T s = t := by dsimp only [T]; rw [← hts]; exact hTt t ⟨ht.1, ht.2.trans_lt hua |>.le⟩
  have hle := (hru_t s ⟨hs.1.le, hs.2⟩).1
  have hind : ∀ y, (cutoffBondi D r a u r₀).indicator F (s, y) =
      (Icc r₀ (r (T s, a))).indicator (fun y => F (s, y)) y := by
    intro y
    by_cases hy : y ∈ Icc r₀ (r (T s, a))
    · have hm : (s, y) ∈ cutoffBondi D r a u r₀ := ⟨t, ht, hts.symm, hTs ▸ hy⟩
      rw [indicator_of_mem hm, indicator_of_mem hy]
    · have hm : (s, y) ∉ cutoffBondi D r a u r₀ := by
        rintro ⟨t', ht', hts', hy'⟩
        have ht'_eq : t' = t := hm_uB.injOn ⟨ht'.1, ht'.2.trans_lt hua |>.le⟩
          ⟨ht.1, ht.2.trans_lt hua |>.le⟩ (by rw [← hts', hts])
        rw [ht'_eq, ← hTs] at hy'; exact hy hy'
      rw [indicator_of_notMem hm, indicator_of_notMem hy]
  calc (∫ y, (cutoffBondi D r a u r₀).indicator F (s, y))
      = ∫ y, (Icc r₀ (r (T s, a))).indicator (fun y => F (s, y)) y :=
        integral_congr_ae (ae_of_all _ hind)
    _ = ∫ y in r₀..(r (T s, a)), F (s, y) := by
        rw [integral_indicator measurableSet_Icc, integral_Icc_eq_integral_Ioc,
          ← intervalIntegral.integral_of_le hle]

/-- Nonnegative Fubini / iterated-volume identity on `𝒟^{r₀}(u)` via `Mgv242.dVol_lintegral`. -/
lemma fubini_cutoff_nonneg {u r₀ : ℝ} (hu_pos : 0 < u) (hua : u < a) (hr₀ : r₀ ∈ Ioc 0 (r (u, a)))
    (hu0 : (0 : ℝ) ∈ Ico 0 a)
    {S : ℝ × ℝ → ℝ} (hS : ContinuousOn S (cutoffBondi D r a u r₀))
    (hSnn : ∀ q ∈ cutoffBondi D r a u r₀, 0 ≤ S q) :
    let sU := uB D r u
    let T := Function.invFunOn (uB D r) (Icc 0 a)
    IntervalIntegrable (fun x => ∫ s in (0 : ℝ)..(stopTime D r a u r₀ x),
        S (s, generatorRadius hd hDp hv hu0 s x) * volumeForm hd hDp hv hu0 s x)
      volume r₀ (r (0, a)) ∧
    (∫ x in r₀..(r (0, a)), ∫ s in (0 : ℝ)..(stopTime D r a u r₀ x),
        S (s, generatorRadius hd hDp hv hu0 s x) * volumeForm hd hDp hv hu0 s x) =
      ∫ s in (0 : ℝ)..sU, ∫ y in r₀..(r (T s, a)), S (s, y) := by
  classical
  intro sU T
  have ha : 0 < a := hu_pos.trans hua
  have hm_uB := uB_strictMono hd hDp hΛ ha.le
  have hz_uB : uB D r 0 = 0 := by simp [uB]
  have hsU_pos : 0 < sU := by
    rw [← hz_uB]; exact hm_uB ⟨le_rfl, ha.le⟩ ⟨hu_pos.le, hua.le⟩ hu_pos
  have hr0a_pos : 0 < r (0, a) := outer_radius_pos hd hDp hv hu0
  have hru_le : r (u, a) ≤ r (0, a) :=
    radius_decreasing hd hΛ hDp hv ⟨le_rfl, ha⟩ hρ₀ hm ha2 (t := u) ⟨hu_pos.le, hua⟩ hua.le le_rfl
  have hr0_le : r₀ ≤ r (0, a) := hr₀.2.trans hru_le
  have hcb_comp := cutoffBondi_isCompact hΛ hd hDp hv hu_pos.le hua hr₀.1
  have hst0 := stopTime_at_r0 hΛ hd hρ₀ hm hDp hv ha2 hu_pos hua hr₀
  obtain ⟨hcb_no, hcb_yes⟩ := stopTime_cutoff_facts hΛ hd hρ₀ hm hDp hv ha2 hu_pos hua hr₀
  obtain ⟨hOm_closed, hOm_comp, hmap, hGc, hvol_nn⟩ :=
    cutoff_om_data hΛ hd hρ₀ hm hDp hv ha2 hu_pos hua hr₀ hu0 hS
  obtain ⟨hslice_i, hRHS_ii⟩ := cutoff_slice_intervalIntegrable hΛ hd hρ₀ hm hDp hv ha2 hu_pos hua hr₀ hS
  have hRHS_int : IntegrableOn (fun s => ∫ y in r₀..(r (T s, a)), S (s, y)) (Ioc 0 sU) volume :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hsU_pos.le).mp hRHS_ii
  set G : ℝ → ℝ → ℝ := fun x s =>
    S (s, generatorRadius hd hDp hv hu0 s x) * volumeForm hd hDp hv hu0 s x
  let Om := cutoffOm D r a u r₀
  let Q : ℝ → ℝ → ℝ := fun x s => Om.indicator (fun p : ℝ × ℝ => G p.1 p.2) (x, s)
  have hQ_int : Integrable (Function.uncurry Q) volume := by
    have h1 : Function.uncurry Q = Om.indicator (fun p : ℝ × ℝ => G p.1 p.2) := by
      funext ⟨x, s⟩; rfl
    rw [h1, integrable_indicator_iff hOm_closed.measurableSet]
    exact hGc.integrableOn_compact hOm_comp
  have hint_x : Integrable (fun x => ∫ s, Q x s) volume :=
    (by rw [← Measure.volume_eq_prod]; exact hQ_int :
      Integrable (Function.uncurry Q) ((volume : Measure ℝ).prod volume)).integral_prod_left
  have hst_mem_of : ∀ x ∈ Icc r₀ (r (0, a)), stopTime D r a u r₀ x ∈ Icc 0 sU := by
    intro x hx
    rcases eq_or_lt_of_le hx.1 with rfl | hx_gt
    · rw [hst0]; exact ⟨le_rfl, hsU_pos.le⟩
    · exact ⟨(hcb_yes x ⟨hx_gt, hx.2⟩).1.1.le, (hcb_yes x ⟨hx_gt, hx.2⟩).1.2⟩
  have hQx_eq : ∀ x ∈ Icc r₀ (r (0, a)),
      (∫ s, Q x s) = ∫ s in (0 : ℝ)..(stopTime D r a u r₀ x), G x s := by
    intro x hx
    have hst_mem := hst_mem_of x hx
    have hind : ∀ s, Q x s = (Icc 0 (stopTime D r a u r₀ x)).indicator (G x) s := by
      intro s
      by_cases hs : s ∈ Icc 0 (stopTime D r a u r₀ x)
      · have hmOm : (x, s) ∈ Om := ⟨⟨hx, ⟨hs.1, hs.2.trans hst_mem.2⟩⟩, hs.2⟩
        show Om.indicator (fun p : ℝ × ℝ => G p.1 p.2) (x, s) = _
        rw [indicator_of_mem hmOm, indicator_of_mem hs]
      · have hmOm : (x, s) ∉ Om := fun h => hs ⟨h.1.2.1, h.2⟩
        show Om.indicator (fun p : ℝ × ℝ => G p.1 p.2) (x, s) = _
        rw [indicator_of_notMem hmOm, indicator_of_notMem hs]
    simp_rw [hind]
    rw [integral_indicator measurableSet_Icc, integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le hst_mem.1]
  have hLHS_ii : IntervalIntegrable
      (fun x => ∫ s in (0 : ℝ)..(stopTime D r a u r₀ x), G x s) volume r₀ (r (0, a)) := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hr0_le]
    exact hint_x.integrableOn.congr_fun (fun x hx => hQx_eq x ⟨hx.1.le, hx.2⟩) measurableSet_Ioc
  -- Apply `dVol_lintegral` to `Scut`
  let Scut : ℝ × ℝ → ℝ := (cutoffBondi D r a u r₀).piecewise S (fun _ => 0)
  have hScut_meas : Measurable Scut :=
    hS.measurable_piecewise continuousOn_const hcb_comp.isClosed.measurableSet
  have hE_meas : Measurable (fun q => ENNReal.ofReal (Scut q)) := hScut_meas.ennreal_ofReal
  have hV0a := sliceInverse_spec hd hDp hv hu0 ⟨hr0a_pos.le, le_rfl⟩
  have hsi_a : sliceInverse r 0 a (r (0, a)) = a :=
    (radius_slice_strictMono hd hDp hv hu0).injOn hV0a.1 ⟨ha.le, le_rfl⟩ hV0a.2
  have hdVol := dVol_lintegral hd hΛ hDp hv hu0 (r₁ := r (0, a)) ⟨hr0a_pos, le_rfl⟩
    hu_pos.le hua (by rw [hsi_a]; exact hua.le) hE_meas
  rw [hz_uB] at hdVol
  -- Evaluate LHS of `hdVol`
  have hLHS_lin : ∫⁻ x in Ioc 0 (r (0, a)),
        ∫⁻ s in Ioc 0 (min (generatorEndTime D r 0 a x) sU),
          ENNReal.ofReal (Scut (s, generatorRadius hd hDp hv hu0 s x)) *
            ENNReal.ofReal (volumeForm hd hDp hv hu0 s x) =
      ENNReal.ofReal (∫ x in r₀..(r (0, a)), ∫ s in (0 : ℝ)..(stopTime D r a u r₀ x), G x s) := by
    have hunion : Ioc (0 : ℝ) r₀ ∪ Ioc r₀ (r (0, a)) = Ioc 0 (r (0, a)) :=
      Ioc_union_Ioc_eq_Ioc hr₀.1.le hr0_le
    have hdisj : Disjoint (Ioc (0 : ℝ) r₀) (Ioc r₀ (r (0, a))) := by
      rw [Set.disjoint_iff]; rintro z ⟨h1, h2⟩; linarith [h1.2, h2.1]
    rw [← hunion, lintegral_union measurableSet_Ioc hdisj]
    have hzero1 : ∫⁻ x in Ioc (0 : ℝ) r₀,
        ∫⁻ s in Ioc 0 (min (generatorEndTime D r 0 a x) sU),
          ENNReal.ofReal (Scut (s, generatorRadius hd hDp hv hu0 s x)) *
            ENNReal.ofReal (volumeForm hd hDp hv hu0 s x) = 0 := by
      refine setLIntegral_eq_zero measurableSet_Ioc fun x hx => ?_
      refine setLIntegral_eq_zero measurableSet_Ioc fun s hs => ?_
      have hsc0 : Scut (s, generatorRadius hd hDp hv hu0 s x) = 0 :=
        Set.piecewise_eq_of_notMem _ _ _ (hcb_no x hx s hs)
      simp [hsc0]
    rw [hzero1, zero_add]
    have hinner : ∀ x ∈ Ioc r₀ (r (0, a)),
        (∫⁻ s in Ioc 0 (min (generatorEndTime D r 0 a x) sU),
          ENNReal.ofReal (Scut (s, generatorRadius hd hDp hv hu0 s x)) *
            ENNReal.ofReal (volumeForm hd hDp hv hu0 s x)) =
        ENNReal.ofReal (∫ s in (0 : ℝ)..(stopTime D r a u r₀ x), G x s) := by
      intro x hx
      obtain ⟨hb_mem, hb_le, _, hyes, hno⟩ := hcb_yes x hx
      have hmin_le : stopTime D r a u r₀ x ≤ min (generatorEndTime D r 0 a x) sU := le_min hb_le hb_mem.2
      have hunion_s : Ioc 0 (stopTime D r a u r₀ x) ∪
          Ioc (stopTime D r a u r₀ x) (min (generatorEndTime D r 0 a x) sU) =
          Ioc 0 (min (generatorEndTime D r 0 a x) sU) :=
        Ioc_union_Ioc_eq_Ioc hb_mem.1.le hmin_le
      have hdisj_s : Disjoint (Ioc 0 (stopTime D r a u r₀ x))
          (Ioc (stopTime D r a u r₀ x) (min (generatorEndTime D r 0 a x) sU)) := by
        rw [Set.disjoint_iff]; rintro z ⟨h1, h2⟩; linarith [h1.2, h2.1]
      rw [← hunion_s, lintegral_union measurableSet_Ioc hdisj_s]
      have hzero2 : ∫⁻ s in Ioc (stopTime D r a u r₀ x) (min (generatorEndTime D r 0 a x) sU),
          ENNReal.ofReal (Scut (s, generatorRadius hd hDp hv hu0 s x)) *
            ENNReal.ofReal (volumeForm hd hDp hv hu0 s x) = 0 := by
        refine setLIntegral_eq_zero measurableSet_Ioc fun s hs => ?_
        have hsc0 : Scut (s, generatorRadius hd hDp hv hu0 s x) = 0 :=
          Set.piecewise_eq_of_notMem _ _ _ (hno s hs)
        simp [hsc0]
      rw [hzero2, add_zero]
      have hcongr_s : ∫⁻ s in Ioc 0 (stopTime D r a u r₀ x),
            ENNReal.ofReal (Scut (s, generatorRadius hd hDp hv hu0 s x)) *
              ENNReal.ofReal (volumeForm hd hDp hv hu0 s x) =
          ∫⁻ s in Ioc 0 (stopTime D r a u r₀ x), ENNReal.ofReal (G x s) := by
        refine setLIntegral_congr_fun measurableSet_Ioc fun s hs => ?_
        have hmem_s := hyes s ⟨hs.1.le, hs.2⟩
        have hsc : Scut (s, generatorRadius hd hDp hv hu0 s x) = S (s, generatorRadius hd hDp hv hu0 s x) :=
          Set.piecewise_eq_of_mem _ _ _ hmem_s
        rw [hsc, ← ENNReal.ofReal_mul (hSnn _ hmem_s)]
      rw [hcongr_s, intervalIntegral.integral_of_le hb_mem.1.le]
      have hInt_s : IntegrableOn (G x) (Ioc 0 (stopTime D r a u r₀ x)) volume := by
        have hinj : MapsTo (fun s => (x, s)) (Icc 0 (stopTime D r a u r₀ x)) Om := fun s hs =>
          ⟨⟨⟨hx.1.le, hx.2⟩, ⟨hs.1, hs.2.trans hb_mem.2⟩⟩, hs.2⟩
        exact ((hGc.comp (continuousOn_const.prodMk continuousOn_id) hinj).integrableOn_Icc).mono_set
          Ioc_subset_Icc_self
      have hnn_s : ∀ᵐ s ∂volume.restrict (Ioc 0 (stopTime D r a u r₀ x)), 0 ≤ G x s :=
        ae_restrict_of_forall_mem measurableSet_Ioc fun s hs =>
          mul_nonneg (hSnn _ (hyes s ⟨hs.1.le, hs.2⟩))
            (hvol_nn (x, s) ⟨⟨⟨hx.1.le, hx.2⟩, ⟨hs.1.le, hs.2.trans hb_mem.2⟩⟩, hs.2⟩)
      exact (ofReal_integral_eq_lintegral_ofReal hInt_s hnn_s).symm
    rw [setLIntegral_congr_fun measurableSet_Ioc hinner, intervalIntegral.integral_of_le hr0_le]
    have hnn_outer : ∀ᵐ x ∂volume.restrict (Ioc r₀ (r (0, a))),
        0 ≤ ∫ s in (0 : ℝ)..(stopTime D r a u r₀ x), G x s := by
      refine ae_restrict_of_forall_mem measurableSet_Ioc fun x hx => ?_
      obtain ⟨hb_mem, -, -, hyes, -⟩ := hcb_yes x hx
      rw [intervalIntegral.integral_of_le hb_mem.1.le]
      exact integral_nonneg_of_ae (ae_restrict_of_forall_mem measurableSet_Ioc fun s hs =>
        mul_nonneg (hSnn _ (hyes s ⟨hs.1.le, hs.2⟩))
          (hvol_nn (x, s) ⟨⟨⟨hx.1.le, hx.2⟩, ⟨hs.1.le, hs.2.trans hb_mem.2⟩⟩, hs.2⟩))
    have hLHS_ioc := (intervalIntegrable_iff_integrableOn_Ioc_of_le hr0_le).mp hLHS_ii
    exact (ofReal_integral_eq_lintegral_ofReal hLHS_ioc hnn_outer).symm
  -- Evaluate RHS of `hdVol`
  have hRHS_lin : ∫⁻ s in Ioc 0 sU,
        ∫⁻ y in Ioc 0 (generatorRadius hd hDp hv hu0 s (r (0, a))), ENNReal.ofReal (Scut (s, y)) =
      ENNReal.ofReal (∫ s in (0 : ℝ)..sU, ∫ y in r₀..(r (T s, a)), S (s, y)) := by
    have hinner_s : ∀ s ∈ Ioc 0 sU,
        (∫⁻ y in Ioc 0 (generatorRadius hd hDp hv hu0 s (r (0, a))), ENNReal.ofReal (Scut (s, y))) =
        ENNReal.ofReal (∫ y in r₀..(r (T s, a)), S (s, y)) := by
      intro s hs
      obtain ⟨t, ht, hts⟩ := uB_exists_time hd hΛ hDp hv hu0 hu_pos.le hua
        (by rw [hz_uB]; exact ⟨hs.1.le, hs.2⟩)
      have hTs : T s = t := by dsimp only [T]; rw [← hts]; exact hm_uB.injOn.leftInvOn_invFunOn ⟨ht.1, ht.2.trans_lt hua |>.le⟩
      have htI : t ∈ Ico 0 a := ⟨ht.1, ht.2.trans_lt hua⟩
      have hgen_ta : generatorRadius hd hDp hv hu0 s (r (0, a)) = r (T s, a) := by
        rw [hTs, generatorRadius_eq' hd hΛ hDp hv hu0 hts.symm htI
          ⟨(radius_slice_strictMono hd hDp hv hu0).monotoneOn ⟨ht.1, htI.2.le⟩ ⟨ha.le, le_rfl⟩ htI.2.le, le_rfl⟩,
          hsi_a]
      have hru_t : r₀ ≤ r (T s, a) := (hslice_i s ⟨hs.1.le, hs.2⟩).1
      rw [hgen_ta]
      have hunion_y : Ioc (0 : ℝ) r₀ ∪ Ioc r₀ (r (T s, a)) = Ioc 0 (r (T s, a)) :=
        Ioc_union_Ioc_eq_Ioc hr₀.1.le hru_t
      have hdisj_y : Disjoint (Ioc (0 : ℝ) r₀) (Ioc r₀ (r (T s, a))) := by
        rw [Set.disjoint_iff]; rintro z ⟨h1, h2⟩; linarith [h1.2, h2.1]
      rw [← hunion_y, lintegral_union measurableSet_Ioc hdisj_y]
      have hzero_y : ∫⁻ y in Ioc (0 : ℝ) r₀, ENNReal.ofReal (Scut (s, y)) = 0 := by
        rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
        refine setLIntegral_eq_zero measurableSet_Ioo fun y hy => ?_
        have hnot : (s, y) ∉ cutoffBondi D r a u r₀ := by
          rintro ⟨_, _, _, hy2⟩; linarith [hy.2, hy2.1]
        have hsc0 : Scut (s, y) = 0 := Set.piecewise_eq_of_notMem _ _ _ hnot
        simp [hsc0]
      rw [hzero_y, zero_add]
      have hcongr_y : ∫⁻ y in Ioc r₀ (r (T s, a)), ENNReal.ofReal (Scut (s, y)) =
          ∫⁻ y in Ioc r₀ (r (T s, a)), ENNReal.ofReal (S (s, y)) := by
        refine setLIntegral_congr_fun measurableSet_Ioc fun y hy => ?_
        have hm_y : (s, y) ∈ cutoffBondi D r a u r₀ := ⟨t, ht, hts.symm, hTs ▸ ⟨hy.1.le, hy.2⟩⟩
        have hsc : Scut (s, y) = S (s, y) := Set.piecewise_eq_of_mem _ _ _ hm_y
        rw [hsc]
      rw [hcongr_y, intervalIntegral.integral_of_le hru_t]
      have hInt_y : IntegrableOn (fun y => S (s, y)) (Ioc r₀ (r (T s, a))) volume :=
        ((intervalIntegrable_iff_integrableOn_Ioc_of_le hru_t).mp (hslice_i s ⟨hs.1.le, hs.2⟩).2)
      have hnn_y : ∀ᵐ y ∂volume.restrict (Ioc r₀ (r (T s, a))), 0 ≤ S (s, y) :=
        ae_restrict_of_forall_mem measurableSet_Ioc fun y hy =>
          hSnn _ ⟨t, ht, hts.symm, hTs ▸ ⟨hy.1.le, hy.2⟩⟩
      exact (ofReal_integral_eq_lintegral_ofReal hInt_y hnn_y).symm
    rw [setLIntegral_congr_fun measurableSet_Ioc hinner_s, intervalIntegral.integral_of_le hsU_pos.le]
    have hnn_outer_s : ∀ᵐ s ∂volume.restrict (Ioc 0 sU), 0 ≤ ∫ y in r₀..(r (T s, a)), S (s, y) := by
      refine ae_restrict_of_forall_mem measurableSet_Ioc fun s hs => ?_
      obtain ⟨t, ht, hts⟩ := uB_exists_time hd hΛ hDp hv hu0 hu_pos.le hua
        (by rw [hz_uB]; exact ⟨hs.1.le, hs.2⟩)
      have hTs : T s = t := by dsimp only [T]; rw [← hts]; exact hm_uB.injOn.leftInvOn_invFunOn ⟨ht.1, ht.2.trans_lt hua |>.le⟩
      rw [intervalIntegral.integral_of_le (hslice_i s ⟨hs.1.le, hs.2⟩).1]
      exact integral_nonneg_of_ae (ae_restrict_of_forall_mem measurableSet_Ioc fun y hy =>
        hSnn _ ⟨t, ht, hts.symm, hTs ▸ ⟨hy.1.le, hy.2⟩⟩)
    exact (ofReal_integral_eq_lintegral_ofReal hRHS_int hnn_outer_s).symm
  rw [hLHS_lin, hRHS_lin] at hdVol
  have hLHS_nn : 0 ≤ ∫ x in r₀..(r (0, a)), ∫ s in (0 : ℝ)..(stopTime D r a u r₀ x), G x s := by
    refine intervalIntegral.integral_nonneg hr0_le fun x hx => ?_
    rcases eq_or_lt_of_le hx.1 with rfl | hx_gt
    · rw [hst0, intervalIntegral.integral_same]
    · obtain ⟨hb_mem, -, -, hyes, -⟩ := hcb_yes x ⟨hx_gt, hx.2⟩
      refine intervalIntegral.integral_nonneg hb_mem.1.le fun s hs => ?_
      exact mul_nonneg (hSnn _ (hyes s hs))
        (hvol_nn (x, s) ⟨⟨hx, ⟨hs.1, hs.2.trans hb_mem.2⟩⟩, hs.2⟩)
  have hRHS_nn : 0 ≤ ∫ s in (0 : ℝ)..sU, ∫ y in r₀..(r (T s, a)), S (s, y) := by
    refine intervalIntegral.integral_nonneg hsU_pos.le fun s hs => ?_
    obtain ⟨t, ht, hts⟩ := uB_exists_time hd hΛ hDp hv hu0 hu_pos.le hua
      (by rw [hz_uB]; exact hs)
    have hTs : T s = t := by dsimp only [T]; rw [← hts]; exact hm_uB.injOn.leftInvOn_invFunOn ⟨ht.1, ht.2.trans_lt hua |>.le⟩
    refine intervalIntegral.integral_nonneg (hslice_i s hs).1 fun y hy => ?_
    exact hSnn _ ⟨t, ht, hts.symm, hTs ▸ hy⟩
  exact ⟨hLHS_ii, (ENNReal.ofReal_eq_ofReal_iff hLHS_nn hRHS_nn).mp hdVol⟩

/-- Signed Fubini / iterated-volume identity on `𝒟^{r₀}(u)` via `Mgv242.dVol_lintegral` (`MG-VOL#iterated`). -/
lemma fubini_cutoff_signed {u r₀ : ℝ} (hu_pos : 0 < u) (hua : u < a) (hr₀ : r₀ ∈ Ioc 0 (r (u, a)))
    (hu0 : (0 : ℝ) ∈ Ico 0 a)
    {F : ℝ × ℝ → ℝ} (hF : ContinuousOn F (cutoffBondi D r a u r₀)) :
    let sU := uB D r u
    let T := Function.invFunOn (uB D r) (Icc 0 a)
    IntervalIntegrable (fun x => ∫ s in (0 : ℝ)..(stopTime D r a u r₀ x),
        F (s, generatorRadius hd hDp hv hu0 s x) * volumeForm hd hDp hv hu0 s x)
      volume r₀ (r (0, a)) ∧
    (∫ x in r₀..(r (0, a)), ∫ s in (0 : ℝ)..(stopTime D r a u r₀ x),
        F (s, generatorRadius hd hDp hv hu0 s x) * volumeForm hd hDp hv hu0 s x) =
      ∫ s in (0 : ℝ)..sU, ∫ y in r₀..(r (T s, a)), F (s, y) := by
  classical
  intro sU T
  have hFp : ContinuousOn (fun q => max (F q) 0) (cutoffBondi D r a u r₀) :=
    hF.sup continuousOn_const
  have hFm : ContinuousOn (fun q => max (-F q) 0) (cutoffBondi D r a u r₀) :=
    hF.neg.sup continuousOn_const
  obtain ⟨hip, heqp⟩ := fubini_cutoff_nonneg hΛ hd hρ₀ hm hDp hv ha2 hu_pos hua hr₀ hu0 hFp
    (fun _ _ => le_max_right _ _)
  obtain ⟨him, heqm⟩ := fubini_cutoff_nonneg hΛ hd hρ₀ hm hDp hv ha2 hu_pos hua hr₀ hu0 hFm
    (fun _ _ => le_max_right _ _)
  have ha : 0 < a := hu_pos.trans hua
  have hm_uB := uB_strictMono hd hDp hΛ ha.le
  have hz_uB : uB D r 0 = 0 := by simp [uB]
  have hsU_pos : 0 < sU := by
    rw [← hz_uB]; exact hm_uB ⟨le_rfl, ha.le⟩ ⟨hu_pos.le, hua.le⟩ hu_pos
  have hru_le : r (u, a) ≤ r (0, a) :=
    radius_decreasing hd hΛ hDp hv ⟨le_rfl, ha⟩ hρ₀ hm ha2 (t := u) ⟨hu_pos.le, hua⟩ hua.le le_rfl
  have hr0_le : r₀ ≤ r (0, a) := hr₀.2.trans hru_le
  obtain ⟨-, hcb_yes⟩ := stopTime_cutoff_facts hΛ hd hρ₀ hm hDp hv ha2 hu_pos hua hr₀
  obtain ⟨-, -, -, hGc_p, -⟩ := cutoff_om_data hΛ hd hρ₀ hm hDp hv ha2 hu_pos hua hr₀ hu0 hFp
  obtain ⟨-, -, -, hGc_m, -⟩ := cutoff_om_data hΛ hd hρ₀ hm hDp hv ha2 hu_pos hua hr₀ hu0 hFm
  obtain ⟨hslice_p, hR_int_p⟩ := cutoff_slice_intervalIntegrable hΛ hd hρ₀ hm hDp hv ha2 hu_pos hua hr₀ hFp
  obtain ⟨hslice_m, hR_int_m⟩ := cutoff_slice_intervalIntegrable hΛ hd hρ₀ hm hDp hv ha2 hu_pos hua hr₀ hFm
  have hL_congr : ∀ x ∈ Ioc r₀ (r (0, a)),
      (∫ s in (0 : ℝ)..(stopTime D r a u r₀ x),
        max (F (s, generatorRadius hd hDp hv hu0 s x)) 0 * volumeForm hd hDp hv hu0 s x) -
      (∫ s in (0 : ℝ)..(stopTime D r a u r₀ x),
        max (-F (s, generatorRadius hd hDp hv hu0 s x)) 0 * volumeForm hd hDp hv hu0 s x) =
      ∫ s in (0 : ℝ)..(stopTime D r a u r₀ x),
        F (s, generatorRadius hd hDp hv hu0 s x) * volumeForm hd hDp hv hu0 s x := by
    intro x hx
    obtain ⟨hb_mem, -, -, -, -⟩ := hcb_yes x hx
    have hinj : MapsTo (fun s => (x, s)) (Icc 0 (stopTime D r a u r₀ x)) (cutoffOm D r a u r₀) :=
      fun s hs => ⟨⟨⟨hx.1.le, hx.2⟩, ⟨hs.1, hs.2.trans hb_mem.2⟩⟩, hs.2⟩
    have i1 : IntervalIntegrable (fun s => max (F (s, generatorRadius hd hDp hv hu0 s x)) 0 *
        volumeForm hd hDp hv hu0 s x) volume 0 (stopTime D r a u r₀ x) :=
      (hGc_p.comp (continuousOn_const.prodMk continuousOn_id) hinj).intervalIntegrable_of_Icc
        (μ := volume) hb_mem.1.le
    have i2 : IntervalIntegrable (fun s => max (-F (s, generatorRadius hd hDp hv hu0 s x)) 0 *
        volumeForm hd hDp hv hu0 s x) volume 0 (stopTime D r a u r₀ x) :=
      (hGc_m.comp (continuousOn_const.prodMk continuousOn_id) hinj).intervalIntegrable_of_Icc
        (μ := volume) hb_mem.1.le
    rw [← intervalIntegral.integral_sub i1 i2]
    refine intervalIntegral.integral_congr (μ := volume) fun s _ => ?_
    change (max (F _) 0 * _ - max (-F _) 0 * _) = F _ * _
    have hsplit : ∀ y : ℝ, max y 0 - max (-y) 0 = y := fun y => by
      rcases le_total y 0 with h | h
      · simp [h]
      · simp [h]
    calc max (F (s, generatorRadius hd hDp hv hu0 s x)) 0 * volumeForm hd hDp hv hu0 s x -
        max (-F (s, generatorRadius hd hDp hv hu0 s x)) 0 * volumeForm hd hDp hv hu0 s x
      _ = (max (F (s, generatorRadius hd hDp hv hu0 s x)) 0 -
          max (-F (s, generatorRadius hd hDp hv hu0 s x)) 0) * volumeForm hd hDp hv hu0 s x := by ring
      _ = F (s, generatorRadius hd hDp hv hu0 s x) * volumeForm hd hDp hv hu0 s x := by rw [hsplit]
  have hL_ae : ∀ᵐ x ∂volume, x ∈ uIoc r₀ (r (0, a)) →
      ((∫ s in (0 : ℝ)..(stopTime D r a u r₀ x),
        max (F (s, generatorRadius hd hDp hv hu0 s x)) 0 * volumeForm hd hDp hv hu0 s x) -
      (∫ s in (0 : ℝ)..(stopTime D r a u r₀ x),
        max (-F (s, generatorRadius hd hDp hv hu0 s x)) 0 * volumeForm hd hDp hv hu0 s x)) =
      ∫ s in (0 : ℝ)..(stopTime D r a u r₀ x),
        F (s, generatorRadius hd hDp hv hu0 s x) * volumeForm hd hDp hv hu0 s x := by
    filter_upwards with x hx
    exact hL_congr x (uIoc_of_le hr0_le ▸ hx)
  have hL_diff : IntervalIntegrable
      (fun x => ∫ s in (0 : ℝ)..(stopTime D r a u r₀ x),
        F (s, generatorRadius hd hDp hv hu0 s x) * volumeForm hd hDp hv hu0 s x)
      volume r₀ (r (0, a)) := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hr0_le]
    refine ((intervalIntegrable_iff_integrableOn_Ioc_of_le hr0_le).mp (hip.sub him)).congr_fun_ae ?_
    refine (ae_restrict_iff' measurableSet_Ioc).mpr ?_
    filter_upwards [hL_ae] with x hx hxI
    exact hx (uIoc_of_le hr0_le ▸ hxI)
  refine ⟨hL_diff, ?_⟩
  rw [← intervalIntegral.integral_congr_ae hL_ae, intervalIntegral.integral_sub hip him, heqp, heqm,
    ← intervalIntegral.integral_sub hR_int_p hR_int_m]
  refine intervalIntegral.integral_congr_ae ?_
  filter_upwards with s hs
  have hs_cc : s ∈ Icc 0 sU := Ioc_subset_Icc_self (uIoc_of_le hsU_pos.le ▸ hs)
  rw [← intervalIntegral.integral_sub (hslice_p s hs_cc).2 (hslice_m s hs_cc).2]
  refine intervalIntegral.integral_congr (μ := volume) fun y _ => ?_
  change max (F (s, y)) 0 - max (-F (s, y)) 0 = F (s, y)
  rcases le_total (F (s, y)) 0 with h | h
  · simp [h]
  · simp [h]

omit hρ₀ hm ha2 in
/-- Continuity and off-centre agreement of `Mgp282.sourceG`, `psi`, `∂_r ψ` on `Uoff = Φ(Δ_p \ Γ)`. -/
lemma bondiG_sdiff_fields (hf : ContDiffOn ℝ 3 φd (Icc 0 R)) (ha : 0 < a) :
    let S := deltaP a \ centerLine
    let Uoff := BondiS210.bondiImage D r S
    let U := bondiImage D r a
    let wOn := bondiW D r φ a
    let XOff := BondiS210.bondiX D r φ S
    let XOn := bondiX D r φ a
    let gbOff := BondiS210.bondiGamBar D r S
    let gbOn := bondiGamBar D r a
    (∀ q ∈ Uoff, sourceG Uoff gbOff XOff q = sourceG U gbOn XOn q) ∧
    ContinuousOn (psi U wOn) Uoff ∧
    ContinuousOn (partialV U (psi U wOn)) Uoff ∧
    ContinuousOn (sourceG U gbOn XOn) Uoff := by
  dsimp only
  set S := deltaP a \ centerLine
  set Uoff := BondiS210.bondiImage D r S
  set U := bondiImage D r a
  set wOn := bondiW D r φ a
  set XOff := BondiS210.bondiX D r φ S
  set XOn := bondiX D r φ a
  set gbOff := BondiS210.bondiGamBar D r S
  set gbOn := bondiGamBar D r a
  have hUeq : ∀ {q' : ℝ × ℝ}, q' ∈ Uoff → Uoff =ᶠ[𝓝 q'] U := fun hq' =>
    bondiImage_sdiff_eventuallyEq hd hDp hq'
  have hpartialU_eq : ∀ {f g : ℝ × ℝ → ℝ}, EqOn f g Uoff → ∀ {q' : ℝ × ℝ}, q' ∈ Uoff →
      partialU Uoff f q' = partialU U g q' := by
    intro f g hfg q' hq'
    unfold partialU
    have hfg' : f =ᶠ[𝓝[Uoff] q'] g := by
      filter_upwards [self_mem_nhdsWithin] with y hy
      exact hfg hy
    rw [hfg'.fderivWithin_eq (hfg hq'), fderivWithin_congr_set (hUeq hq')]
  have hpartialV_eq : ∀ {f g : ℝ × ℝ → ℝ}, EqOn f g Uoff → ∀ {q' : ℝ × ℝ}, q' ∈ Uoff →
      partialV Uoff f q' = partialV U g q' := by
    intro f g hfg q' hq'
    unfold partialV
    have hfg' : f =ᶠ[𝓝[Uoff] q'] g := by
      filter_upwards [self_mem_nhdsWithin] with y hy
      exact hfg hy
    rw [hfg'.fderivWithin_eq (hfg hq'), fderivWithin_congr_set (hUeq hq')]
  have hBeq : EqOn (sourceB Uoff gbOff) (sourceB U gbOn) Uoff := by
    intro q' hq'
    unfold sourceB
    rw [hpartialU_eq (fun _ h => (bondi_sdiff_fields hΛ hd ha hDp hv h).2.1) hq']
  have hBXeq : EqOn (fun p => sourceB Uoff gbOff p * XOff p)
      (fun p => sourceB U gbOn p * XOn p) Uoff := fun q' hq' => by
    have hX := (bondi_sdiff_fields hΛ hd ha hDp hv hq').1
    dsimp only [XOff, XOn, S] at hX ⊢
    rw [hBeq hq', hX]
  have hV1 : EqOn (partialV Uoff (fun p => sourceB Uoff gbOff p * XOff p))
      (partialV U (fun p => sourceB U gbOn p * XOn p)) Uoff := fun q' hq' =>
    hpartialV_eq hBXeq hq'
  have hGeq : EqOn (sourceG Uoff gbOff XOff) (sourceG U gbOn XOn) Uoff := fun q' hq' => by
    unfold sourceG
    rw [hpartialV_eq hV1 hq']
  have hReg := mgPsiReg hΛ hd hf hDp (deltaP_past (R := R)) hv (Mixed204.deltaT_uniqueDiffOn ha)
  have hStepA := mgPsiRegStepA hΛ hd hf hDp (deltaP_past (R := R)) hv (Mixed204.deltaT_uniqueDiffOn ha)
  refine ⟨fun q hq => hGeq hq, ?_, ?_, ?_⟩
  · exact hReg.1.1.continuousOn.congr fun q hq => (bondiW_sdiff_fields hΛ hd ha hDp hv hq).2.2.1.symm
  · exact hReg.1.2.congr fun q hq => (bondiW_sdiff_fields hΛ hd ha hDp hv hq).2.2.2.symm
  · exact hStepA.2.1.2.congr fun q hq => (hGeq hq).symm

omit hρ₀ hm ha2 in
lemma cutoff_fields_continuousOn (hf : ContDiffOn ℝ 3 φd (Icc 0 R))
    {u r₀ σ : ℝ} (hu0 : 0 ≤ u) (hua : u < a) (hr₀ : 0 < r₀) :
    let U := bondiImage D r a
    let w := bondiW D r φ a
    let X := bondiX D r φ a
    let gb := bondiGamBar D r a
    let gam := bondiGam D Ω r a
    let ps := psi U w
    let g := partialV U ps
    let G := sourceG U gb X
    let K := cutoffBondi D r a u r₀
    ContinuousOn gb K ∧ ContinuousOn gam K ∧ ContinuousOn (partialV U gb) K ∧
    ContinuousOn X K ∧ ContinuousOn (partialV U w) K ∧ ContinuousOn ps K ∧
    ContinuousOn g K ∧ ContinuousOn G K ∧
    ContinuousOn (fun q => gb q * g q ^ 2 / q.2 ^ (1 + σ)) K ∧
    ContinuousOn (fun q => 3 * gb q / (8 * q.2 ^ (2 + σ)) * (2 * ps q * g q)) K ∧
    ContinuousOn (fun q => g q * G q / q.2 ^ σ + 3 / 2 * partialV U gb q * g q ^ 2 / q.2 ^ σ +
      |Λ| * gam q * q.2 ^ (2 - σ) * X q ^ 2 * ps q * g q) K ∧
    ContinuousOn (fun q => g q ^ 2 * q.2 ^ (-σ)) K := by
  dsimp only
  have ha : 0 < a := hu0.trans_lt hua
  have hgeo := fullBondi_geometric_regularity hΛ hd ha hDp hv
  have hXc : ContinuousOn (bondiX D r φ a) (bondiImage D r a) := fun q hq =>
    (bondiX_differentiableWithinAt hΛ hd ha hDp hv hq).continuousWithinAt
  have hwc : ContinuousOn (partialV (bondiImage D r a) (bondiW D r φ a)) (bondiImage D r a) :=
    MassGap194.mgW3v_bondiForms_drW hΛ hd ha hDp hv
  have hsub_off : cutoffBondi D r a u r₀ ⊆ BondiS210.bondiImage D r (deltaP a \ centerLine) :=
    cutoffBondi_subset_sdiff hd hDp hv hu0 hua hr₀
  have hsub_U : cutoffBondi D r a u r₀ ⊆ bondiImage D r a := fun _ hq =>
    (bondiImage_sdiff_eq hd hDp ▸ hsub_off hq).1
  have hSdiff := bondiG_sdiff_fields hΛ hd hDp hv hf ha
  have hq0 : ∀ q ∈ cutoffBondi D r a u r₀, q.2 ≠ 0 := by
    rintro q ⟨t, _, _, hq2⟩; linarith [hr₀, hq2.1]
  have hgc := hgeo.1.continuousOn.mono hsub_U
  have hgamc := hgeo.2.1.continuousOn.mono hsub_U
  have hgbc := hgeo.2.2.mono hsub_U
  have hXc' := hXc.mono hsub_U
  have hwc' := hwc.mono hsub_U
  have hpsc := hSdiff.2.1.mono hsub_off
  have hgc' := hSdiff.2.2.1.mono hsub_off
  have hGc := hSdiff.2.2.2.mono hsub_off
  have hp_pow : ∀ α : ℝ, ContinuousOn (fun q : ℝ × ℝ => q.2 ^ α) (cutoffBondi D r a u r₀) :=
    fun α => continuousOn_snd.rpow_const fun q hq => Or.inl (hq0 q hq)
  have hp_pos : ∀ α : ℝ, ∀ q ∈ cutoffBondi D r a u r₀, q.2 ^ α ≠ 0 := fun α q hq =>
    (Real.rpow_pos_of_pos (by rcases hq with ⟨t, _, _, hy⟩; exact hr₀.trans_le hy.1) α).ne'
  refine ⟨hgc, hgamc, hgbc, hXc', hwc', hpsc, hgc', hGc, ?_, ?_, ?_, ?_⟩
  · exact (hgc.mul (hgc'.pow 2)).div (hp_pow (1 + σ)) (hp_pos (1 + σ))
  · exact ((continuousOn_const.mul hgc).div (continuousOn_const.mul (hp_pow (2 + σ)))
      fun q hq => mul_ne_zero (by norm_num) (hp_pos (2 + σ) q hq)).mul
      ((continuousOn_const.mul hpsc).mul hgc')
  · exact (((hgc'.mul hGc).div (hp_pow σ) (hp_pos σ)).add
      (((continuousOn_const.mul hgbc).mul (hgc'.pow 2)).div (hp_pow σ) (hp_pos σ))).add
      (((((continuousOn_const.mul hgamc).mul (hp_pow (2 - σ))).mul (hXc'.pow 2)).mul hpsc).mul hgc')
  · exact (hgc'.pow 2).mul (hp_pow (-σ))

end WeightedGeneratorTransport

end CriticalCollapse.Mgh1o297
