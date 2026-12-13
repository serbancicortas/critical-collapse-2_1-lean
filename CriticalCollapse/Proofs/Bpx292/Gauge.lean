module

public import CriticalCollapse.Proofs.BpTsc.SegmentCalculus
public import CriticalCollapse.Proofs.Ext154.Basic

@[expose] public section
namespace CriticalCollapse.Bpx292
open Set Filter Topology

/-- The source incoming gauge `f(u) = -2 r₀(u,v_*)`,
. -/
noncomputable def incomingGauge (r0 : ℝ × ℝ → ℝ) (vStar u : ℝ) : ℝ :=
  -2 * r0 (u, vStar)

/-- The inverse of the source incoming gauge on its source domain,
 and L.764. -/
noncomputable def incomingInverse (r0 : ℝ × ℝ → ℝ) (vStar : ℝ) : ℝ → ℝ :=
  Function.invFunOn (incomingGauge r0 vStar) (Ico 0 vStar)

/-- BP-GAUGE / BP-INST coordinate input: the source gauge is strictly increasing and covers `[-vStar,0)`;
its inverse tends to the centre endpoint. These facts are derived from a
classical background development and the landed radius bounds. -/
theorem bpGauge_inverse_limit {Λ R vStar : ℝ} (hΛ : Λ < 0)
    (hv : 0 < vStar) (hvr : vStar < 2 * R) {φ₀ : ℝ → ℝ}
    {D₀ : Set (ℝ × ℝ)} {Ω0 r0 φ0Dev : ℝ × ℝ → ℝ}
    (hd0 : IsDevelopment 3 Λ R φ₀ D₀ Ω0 r0 φ0Dev)
    (hD₀Dom : D₀ = {p ∈ domainOfDependence R | p.1 < vStar}) :
    StrictMonoOn (incomingGauge r0 vStar) (Ico 0 vStar) ∧
    (∀ uBar ∈ Ico (-vStar) 0,
      incomingInverse r0 vStar uBar ∈ Ico 0 vStar ∧
      incomingGauge r0 vStar (incomingInverse r0 vStar uBar) = uBar) ∧
    Tendsto (incomingInverse r0 vStar) (𝓝[<] 0) (𝓝 vStar) := by
  have hline : ∀ u ∈ Ico 0 vStar, (u, vStar) ∈ D₀ := by
    intro u hu
    rw [hD₀Dom]
    exact ⟨⟨hu.1, hu.2.le, hvr.le⟩, hu.2⟩
  have hrad1 : ContDiffOn ℝ 1 r0 D₀ := hd0.2.2.2.2.2.1.2.2.2.1.of_le (by norm_num)
  have hcont : ContinuousOn (incomingGauge r0 vStar) (Ico 0 vStar) := by
    have hc := hrad1.comp (contDiffOn_id.prodMk contDiffOn_const) hline
    exact (contDiffOn_const.mul hc).continuousOn
  have hmono : StrictMonoOn (incomingGauge r0 vStar) (Ico 0 vStar) := by
    intro u hu u' hu' huu'
    have hh := BpTsc.incoming_lt hd0.2.2.2.2.2.1.2.1 hrad1 huu'
      (fun t ht => hline t ⟨hu.1.trans ht.1, ht.2.trans_lt hu'.2⟩)
      (fun t ht => BpMon4.gt08_duRadiusNegative hd0 hΛ
        (hline t ⟨hu.1.trans ht.1.le, ht.2.trans hu'.2⟩))
    dsimp only [incomingGauge]
    linarith
  have hneg : ∀ u ∈ Ico 0 vStar, incomingGauge r0 vStar u < 0 := by
    intro u hu
    have hh := hd0.2.2.2.2.2.2.1 _ (hline u hu)
    have hpos : 0 < r0 (u, vStar) := by
      apply lt_of_le_of_ne hh.1
      intro he
      have hc : u = vStar := hh.2.mp he.symm
      exact hu.2.ne hc
    dsimp only [incomingGauge]
    linarith
  have hzero : incomingGauge r0 vStar 0 = -vStar := by
    have hh := (hd0.2.2.2.2.2.2.2.2 (0, vStar) ⟨rfl, hv.le, hvr.le⟩).1
    dsimp only [incomingGauge]
    linarith
  have hrlim : Tendsto (fun u => r0 (u, vStar)) (𝓝[<] vStar) (𝓝 0) := by
    apply squeeze_zero' (g := fun u : ℝ => (vStar - u) / 2)
    · filter_upwards [Ioo_mem_nhdsLT hv] with u hu
      exact (BpMon4.gt08_radiusFlatBound hd0 hΛ (hline u ⟨hu.1.le, hu.2⟩)).1
    · filter_upwards [Ioo_mem_nhdsLT hv] with u hu
      exact (BpMon4.gt08_radiusFlatBound hd0 hΛ (hline u ⟨hu.1.le, hu.2⟩)).2
    · have hc : ContinuousAt (fun u : ℝ => (vStar - u) / 2) vStar := by fun_prop
      simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
  have hflim : Tendsto (incomingGauge r0 vStar) (𝓝[<] vStar) (𝓝 0) := by
    change Tendsto (fun u => -2 * r0 (u, vStar)) (𝓝[<] vStar) (𝓝 0)
    simpa only [mul_zero] using hrlim.const_mul (-2)
  have hsurj : ∀ uBar ∈ Ico (-vStar) 0, ∃ u ∈ Ico 0 vStar,
      incomingGauge r0 vStar u = uBar := by
    intro uBar huBar
    rcases huBar.1.eq_or_lt with he | he
    · exact ⟨0, ⟨le_rfl, hv⟩, hzero.trans he⟩
    · obtain ⟨t, ht, hft⟩ :=
        (eventually_and.mpr ⟨Ioo_mem_nhdsLT hv,
          hflim.eventually (Ioi_mem_nhds huBar.2)⟩).exists
      have h0t : incomingGauge r0 vStar 0 ≤ incomingGauge r0 vStar t := by
        rw [hzero]
        exact he.le.trans hft.le
      obtain ⟨u, hu, hfu⟩ := Ext154.extIvt ht.1.le
        (hcont.mono (fun u hu => ⟨hu.1, hu.2.trans_lt ht.2⟩))
        (show uBar ∈ uIcc (incomingGauge r0 vStar 0) (incomingGauge r0 vStar t) from by
          rw [uIcc_of_le h0t, hzero]
          exact ⟨huBar.1, hft.le⟩)
      exact ⟨u, ⟨hu.1, hu.2.trans_lt ht.2⟩, hfu⟩
  have hinv : ∀ uBar ∈ Ico (-vStar) 0,
      incomingInverse r0 vStar uBar ∈ Ico 0 vStar ∧
      incomingGauge r0 vStar (incomingInverse r0 vStar uBar) = uBar :=
    fun uBar huBar => Function.invFunOn_pos (hsurj uBar huBar)
  refine ⟨hmono, hinv, ?_⟩
  apply tendsto_order.mpr
  constructor
  · intro a ha
    by_cases ha0 : a < 0
    · filter_upwards [Ioo_mem_nhdsLT (neg_neg_of_pos hv)] with uBar huBar
      exact ha0.trans_le (hinv uBar ⟨huBar.1.le, huBar.2⟩).1.1
    · have haI : a ∈ Ico 0 vStar := ⟨not_lt.mp ha0, ha⟩
      filter_upwards [Ioo_mem_nhdsLT (neg_neg_of_pos hv),
        eventually_nhdsWithin_of_eventually_nhds (Ioi_mem_nhds (hneg a haI))] with uBar huBar hufa
      have hi := hinv uBar ⟨huBar.1.le, huBar.2⟩
      by_contra hn
      have hh := hmono.monotoneOn hi.1 haI (not_lt.mp hn)
      rw [hi.2] at hh
      exact hufa.not_ge hh
  · intro a ha
    filter_upwards [Ioo_mem_nhdsLT (neg_neg_of_pos hv)] with uBar huBar
    exact (hinv uBar ⟨huBar.1.le, huBar.2⟩).1.2.trans ha

end CriticalCollapse.Bpx292
