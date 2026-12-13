module

public import CriticalCollapse.Proofs.BpTsc.Trapped
public import CriticalCollapse.Model.CenterEndpoint

@[expose] public section
namespace CriticalCollapse.MiscSmall
open Set Filter Topology

/-- Graph node BP-B0E#r-to-zero-on-box (BRANCH-POSITIVE L784–786):
a closure point above the centre endpoint supplies the entire past box. -/
theorem bpB0e_box_subset {k : ℕ} {Λ R s t : ℝ} {φd : ℝ → ℝ}
    {D : Set (ℝ × ℝ)} {Ω r φ : ℝ × ℝ → ℝ}
    (hd : IsDevelopment k Λ R φd D Ω r φ)
    (ht : (s,t) ∈ closure D) :
    Ico 0 s ×ˢ Ico s t ⊆ D := by
  intro p hp
  have hclosed : IsClosed {q : ℝ × ℝ | q.2 ≤ 2 * R} :=
    isClosed_le continuous_snd continuous_const
  have htR : t ≤ 2 * R :=
    (closure_minimal (fun q hq => (hd.2.1 hq).2.2) hclosed) ht
  have hn : {q : ℝ × ℝ | p.1 < q.1 ∧ p.2 < q.2} ∈ 𝓝 (s,t) :=
    (isOpen_lt continuous_const continuous_fst |>.inter
      (isOpen_lt continuous_const continuous_snd)).mem_nhds ⟨hp.1.2,hp.2.2⟩
  obtain ⟨q,hqn,hqD⟩ := mem_closure_iff_nhds.mp ht _ hn
  exact hd.2.2.2.1 q hqD p
    ⟨hp.1.1, hp.1.2.le.trans hp.2.1, hp.2.2.le.trans htR⟩
    hqn.1.le hqn.2.le

/-- Graph node BP-B0E#r-to-zero-on-box (BRANCH-POSITIVE L787–792):
a trapped point in the box gives both radius comparison inequalities,
with the exact cone-gauge coefficient one half. -/
theorem bpB0e_radius_comparison {k : ℕ} {Λ R s t u a b v : ℝ} {φd : ℝ → ℝ}
    {D : Set (ℝ × ℝ)} {Ω r φ : ℝ × ℝ → ℝ}
    (hd : IsDevelopment k Λ R φd D Ω r φ) (hΛ : Λ < 0)
    (hbox : Ico 0 s ×ˢ Ico s t ⊆ D)
    (hq : (a,b) ∈ D) (htrap : partialV D r (a,b) < 0)
    (hu : u ∈ Ico 0 s) (hau : a ≤ u) (hsb : s ≤ b)
    (hbv : b ≤ v) (hvt : v < t) :
    r (u,v) ≤ r (u,b) ∧ r (u,b) ≤ r (u,s) + (b-s)/2 := by
  have hseg : ∀ z ∈ Icc s v, (u,z) ∈ D := by
    intro z hz
    exact hbox ⟨hu, hz.1, hz.2.trans_lt hvt⟩
  have hr1 : ContDiffOn ℝ 1 r D := hd.2.2.2.2.2.1.2.2.2.1.of_le (by
    have hk := hd.2.2.2.2.2.1.1; norm_cast at hk ⊢; omega)
  have hUD := hd.2.2.2.2.2.1.2.1
  constructor
  · exact BpTsc.outgoing_le hUD hr1 hbv (fun z hz => hseg z ⟨hsb.trans hz.1,hz.2⟩)
      (fun z hz => (BpTsc.bpFut hd hΛ hq (hseg z ⟨hsb.trans hz.1,hz.2⟩)
        ⟨hau,hz.1⟩ htrap).le)
  · have hi := Energy2.integral_partialV_segment hUD hr1 (a := s) (b := b) (u := u)
      (by simpa [uIcc_of_le hsb] using
        (fun z (hz : z ∈ Icc s b) => hseg z ⟨hz.1,hz.2.trans hbv⟩))
    have hc := (DoubleNull.contDiffOn_partialV (n := 0) (by simpa using hr1) hUD).continuousOn
    have hint : IntervalIntegrable (fun z => partialV D r (u,z)) MeasureTheory.volume s b :=
      (hc.comp (continuous_const.prodMk continuous_id).continuousOn (by
        intro z hz
        rw [uIcc_of_le hsb] at hz
        exact hseg z ⟨hz.1,hz.2.trans hbv⟩)).intervalIntegrable
    have hi2 := intervalIntegral.integral_mono_on hsb hint
      (intervalIntegrable_const : IntervalIntegrable (fun _ : ℝ => (1/2 : ℝ))
        MeasureTheory.volume s b) (fun z hz => BpMon4.gt08_dvRadiusHalf hd hΛ
          (hseg z ⟨hz.1,hz.2.trans hbv⟩))
    simp only [intervalIntegral.integral_const, smul_eq_mul] at hi2
    linarith

/-- Graph node BP-B0E#r-to-zero-on-box (BRANCH-POSITIVE L791–792):
the elementary limiting step, using arbitrarily small sequence errors and
one-sided eventual radius bounds. This is independent of field equations. -/
theorem bpB0e_limit_of_comparisons {s : ℝ} {f g : ℝ → ℝ} {e : ℕ → ℝ}
    (hg : Tendsto g (𝓝[<] s) (𝓝 0)) (he : Tendsto e atTop (𝓝 0))
    (hf : ∀ᶠ u in 𝓝[<] s, 0 ≤ f u)
    (hbound : ∀ᶠ n in atTop, ∀ᶠ u in 𝓝[<] s, f u ≤ g u + e n) :
    Tendsto f (𝓝[<] s) (𝓝 0) := by
  apply tendsto_order.2
  constructor
  · intro a ha
    exact hf.mono fun u hu => ha.trans_le hu
  · intro b hb
    obtain ⟨n, hn, hbn⟩ := ((he.eventually (eventually_lt_nhds
      (show (0 : ℝ) < b/2 by linarith))).and hbound).exists
    filter_upwards [hbn, hg.eventually (eventually_lt_nhds (show (0 : ℝ) < b/2 by linarith))]
      with u hu hgu
    linarith

/-- Graph node BP-B0E#r-to-zero-on-box (BRANCH-POSITIVE L784–792):
trapped points approaching the centre endpoint force the radius to vanish
on every outgoing ray inside the past box. No quantitative constants are chosen. -/
theorem bpB0e_rToZeroOnBox {k : ℕ} {Λ R s t : ℝ} {φd : ℝ → ℝ}
    {D : Set (ℝ × ℝ)} {Ω r φ : ℝ × ℝ → ℝ}
    (hd : IsDevelopment k Λ R φd D Ω r φ) (hΛ : Λ < 0)
    (hb : (s,s) ∈ centerEndpoint D) (ht : (s,t) ∈ closure D)
    (q : ℕ → ℝ × ℝ) (hq : ∀ n, q n ∈ D)
    (htrap : ∀ n, partialV D r (q n) < 0) (hvs : ∀ n, s < (q n).2)
    (hseq : Tendsto q atTop (𝓝 (s,s)))
    (hr0 : Tendsto (fun u => r (u,s)) (𝓝[<] s) (𝓝 0)) :
    Ico 0 s ×ˢ Ico s t ⊆ D ∧
    (∀ n, ∀ p ∈ Ico 0 s ×ˢ Ico s t, q n ≤ p → partialV D r p < 0) ∧
    (∀ v ∈ Ioo s t, ∀ n, (q n).2 < v → ∀ u ∈ Ico (q n).1 s,
      r (u,v) ≤ r (u,(q n).2) ∧
      r (u,(q n).2) ≤ r (u,s) + ((q n).2-s)/2) ∧
    ∀ v ∈ Ioo s t, Tendsto (fun u => r (u,v)) (𝓝[<] s) (𝓝 0) := by
  have hs0 : 0 ≤ s := by
    have hc : IsClosed {p : ℝ × ℝ | 0 ≤ p.1} :=
      isClosed_le continuous_const continuous_fst
    exact (closure_minimal (fun p hp => (hd.2.1 hp.1).1) hc) hb.1
  have hqs : ∀ n, (q n).1 < s := by
    intro n
    by_contra hn
    have hmem : (s,s) ∈ D := hd.2.2.2.1 (q n) (hq n) (s,s)
      ⟨hs0,le_rfl,(hvs n).le.trans (hd.2.1 (hq n)).2.2⟩
      (le_of_not_gt hn) (hvs n).le
    exact hb.2 ⟨hmem,rfl⟩
  have hs : 0 < s := (hd.2.1 (hq 0)).1.trans_lt (hqs 0)
  have hbox := bpB0e_box_subset hd ht
  have hcmp : ∀ v ∈ Ioo s t, ∀ n, (q n).2 < v → ∀ u ∈ Ico (q n).1 s,
      r (u,v) ≤ r (u,(q n).2) ∧
      r (u,(q n).2) ≤ r (u,s) + ((q n).2-s)/2 := by
    intro v hv n hnv u hu
    exact bpB0e_radius_comparison hd hΛ hbox (hq n) (htrap n)
      ⟨(hd.2.1 (hq n)).1.trans hu.1,hu.2⟩ hu.1 (hvs n).le hnv.le hv.2
  refine ⟨hbox, fun n p hp hnp => BpTsc.bpFut hd hΛ (hq n) (hbox hp) hnp (htrap n),
    hcmp, ?_⟩
  intro v hv
  have hseqv : Tendsto (fun n => (q n).2) atTop (𝓝 s) :=
    continuous_snd.continuousAt.tendsto.comp hseq
  apply bpB0e_limit_of_comparisons hr0
    (e := fun n => ((q n).2-s)/2)
    (by simpa using (hseqv.sub_const s).div_const 2)
  · filter_upwards [(eventually_gt_nhds hs).filter_mono nhdsWithin_le_nhds,
      self_mem_nhdsWithin] with u hu hus
    exact (hd.2.2.2.2.2.2.1 (u,v) (hbox ⟨⟨hu.le,hus⟩,hv.1.le,hv.2⟩)).1
  · filter_upwards [hseqv.eventually (eventually_lt_nhds hv.1)] with n hn
    filter_upwards [(eventually_gt_nhds (hqs n)).filter_mono nhdsWithin_le_nhds,
      self_mem_nhdsWithin] with u hu hus
    exact (hcmp v hv n hn u ⟨hu.le,hus⟩).1.trans (hcmp v hv n hn u ⟨hu.le,hus⟩).2

end CriticalCollapse.MiscSmall
