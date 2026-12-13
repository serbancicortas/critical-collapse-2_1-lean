module

public import CriticalCollapse.Proofs.MiscSmall.BoxRadius
public import CriticalCollapse.Proofs.CentreGauge2.Trapped
public import CriticalCollapse.Model.CentralSingularBoundary
public import CriticalCollapse.Proofs.BpTsc.SegmentCalculus
public import CriticalCollapse.Proofs.BpMon4.RadiusWave
public import CriticalCollapse.Proofs.Energy2.EnergyIdentity

@[expose] public section
namespace CriticalCollapse.SmallA150
open Set Filter Topology

/-- Graph node BP-B0E (BRANCH-POSITIVE L775-L797, §2.9): for a development `D` with
`b_Γ(D) = (v_*,v_*)`, `v_* < 2 r_in`, `D ⊆ {u < v_*}`, `[0,v_*) × {v_*} ⊆ D`,
`r(u,v_*) → 0` as `u → v_*⁻`, no trapped point of `D ∩ {v ≤ v_*}`, and trapped points of
`D` accumulating at `b_Γ`, the central singular boundary `𝓑₀(D)` is empty.
(`Λ < 0` is the standing sign of the trapped-surface sections; here `s = v_*`.) -/
theorem bpB0e {k : ℕ} {Λ R s : ℝ} {φd : ℝ → ℝ}
    {D : Set (ℝ × ℝ)} {Ω r φ : ℝ × ℝ → ℝ}
    (hd : IsDevelopment k Λ R φd D Ω r φ) (hΛ : Λ < 0)
    (hb : centerEndpoint D = {(s, s)}) (_hs2 : s < 2 * R)
    (_hDu : ∀ p ∈ D, p.1 < s)
    (_hseg : ∀ u ∈ Ico 0 s, (u, s) ∈ D)
    (hr0 : Tendsto (fun u => r (u, s)) (𝓝[<] s) (𝓝 0))
    (hnotrap : ∀ p ∈ D, p.2 ≤ s → ¬ partialV D r p < 0)
    (hacc : (s, s) ∈ closure (CentreGauge2.trappedRegion D r)) :
    centralSingularBoundary D = ∅ := by
  have hbmem : (s, s) ∈ centerEndpoint D := by rw [hb]; rfl
  apply eq_empty_iff_forall_notMem.mpr
  rintro ⟨a, t⟩ ⟨hcl, b, hbm, hab, hbt⟩
  rw [hb] at hbm
  have hbeq : b = (s, s) := hbm
  subst hbeq
  change a = s at hab
  subst hab
  change a < t at hbt
  have ht : (a, t) ∈ closure D := hcl
  obtain ⟨q, hqT, hqlim⟩ := mem_closure_iff_seq_limit.mp hacc
  have hq : ∀ n, q n ∈ D := fun n => (hqT n).1
  have htrap : ∀ n, partialV D r (q n) < 0 := fun n => (hqT n).2
  have hvs : ∀ n, a < (q n).2 := fun n => by
    by_contra h
    exact hnotrap _ (hq n) (not_lt.mp h) (htrap n)
  obtain ⟨hbox, hfut, -, hlim⟩ := MiscSmall.bpB0e_rToZeroOnBox hd hΛ hbmem ht q hq htrap hvs
    hqlim hr0
  -- choose the radii v' < v'' in (s,t) and the index K
  set v' := a + (t - a) / 3 with hv'
  set v'' := a + 2 * (t - a) / 3 with hv''
  have hv'I : v' ∈ Ioo a t := ⟨by simp only [hv']; linarith, by simp only [hv']; linarith⟩
  have hv''I : v'' ∈ Ioo a t := ⟨by simp only [hv'']; linarith, by simp only [hv'']; linarith⟩
  have hv'v'' : v' < v'' := by simp only [hv', hv'']; linarith
  have hseqv : Tendsto (fun n => (q n).2) atTop (𝓝 a) :=
    continuous_snd.continuousAt.tendsto.comp hqlim
  obtain ⟨K, hvK⟩ := (hseqv.eventually (eventually_lt_nhds (show a < v' from hv'I.1))).exists
  have huK0 : 0 ≤ (q K).1 := (hd.2.1 (hq K)).1
  have huKs : (q K).1 < a := _hDu _ (hq K)
  have hD := hd.2.2.2.2.2.1.2.1
  have hr1 : ContDiffOn ℝ 1 r D := (BpTsc.solution_two hd).2.2.2.1.of_le (by norm_num)
  have hdvc := BpTsc.dvRadius_regular hd
  have hboxv : ∀ u ∈ Ico (q K).1 a, ∀ v ∈ Icc v' v'', (u, v) ∈ D := fun u hu v hv =>
    hbox ⟨⟨huK0.trans hu.1, hu.2⟩, (hv'I.1.le.trans hv.1), hv.2.trans_lt hv''I.2⟩
  have hf0 : ∀ v ∈ Icc v' v'', partialV D r ((q K).1, v) < 0 := fun v hv =>
    hfut K ((q K).1, v) ⟨⟨huK0, huKs⟩, hv'I.1.le.trans hv.1, hv.2.trans_lt hv''I.2⟩
      ⟨le_rfl, (hvK.trans_le hv.1).le⟩
  have hcont : ContinuousOn (fun v => partialV D r ((q K).1, v)) (Icc v' v'') :=
    hdvc.continuousOn.comp (continuous_const.prodMk continuous_id).continuousOn
      (fun v hv => hboxv _ ⟨le_rfl, huKs⟩ v hv)
  obtain ⟨v0, hv0, hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr hv'v''.le) hcont.neg
  set c := -partialV D r ((q K).1, v0) with hcdef
  have hc : 0 < c := by have := hf0 v0 hv0; simp only [hcdef]; linarith
  have hfc : ∀ v ∈ Icc v' v'', partialV D r ((q K).1, v) ≤ -c := fun v hv => by
    have h2 : -partialV D r ((q K).1, v0) ≤ -partialV D r ((q K).1, v) := hmin hv
    simp only [hcdef]
    linarith
  have hdec : ∀ u ∈ Ico (q K).1 a, ∀ v ∈ Icc v' v'',
      partialV D r (u, v) ≤ -c := by
    intro u hu v hv
    have := BpTsc.incoming_le hD hdvc hu.1 (v := v) (fun t ht => hboxv t ⟨ht.1, ht.2.trans_lt hu.2⟩ v hv)
      (fun t ht => (BpMon4.gt08_radiusMixedEquation hd hΛ
        (hboxv t ⟨ht.1, ht.2.trans_lt hu.2⟩ v hv)).2.1)
    exact this.trans (hfc v hv)
  have hineq : ∀ u ∈ Ico (q K).1 a, r (u, v'') ≤ r (u, v') - c * (v'' - v') := by
    intro u hu
    have hseg : ∀ t ∈ uIcc v' v'', (u, t) ∈ D := fun t ht => by
      rw [uIcc_of_le hv'v''.le] at ht
      exact hboxv u hu t ht
    have hI := Energy2.integral_partialV_segment hD hr1 hseg
    have hint : ContinuousOn (fun t => partialV D r (u, t)) (uIcc v' v'') := by
      rw [uIcc_of_le hv'v''.le]
      exact hdvc.continuousOn.comp (continuous_const.prodMk continuous_id).continuousOn
        (fun t ht => hboxv u hu t ht)
    have hle := intervalIntegral.integral_mono_on hv'v''.le
      (hint.mono (by rw [uIcc_of_le hv'v''.le])).intervalIntegrable
      (intervalIntegrable_const (μ := MeasureTheory.volume) (c := -c))
      (fun t ht => hdec u hu t ht)
    rw [hI, intervalIntegral.integral_const, smul_eq_mul] at hle
    linarith
  have hlimle := le_of_tendsto_of_tendsto (hlim v'' hv''I)
    ((hlim v' hv'I).sub_const (c * (v'' - v')))
    (eventually_of_mem (Ico_mem_nhdsLT huKs) hineq)
  have : 0 < c * (v'' - v') := mul_pos hc (by linarith)
  linarith

end CriticalCollapse.SmallA150
