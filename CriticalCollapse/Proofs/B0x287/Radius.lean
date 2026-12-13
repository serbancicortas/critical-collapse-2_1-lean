module

public import CriticalCollapse.Proofs.B0x287.Covering
public import CriticalCollapse.Proofs.Mono.Monotone

@[expose] public section

namespace CriticalCollapse.B0x287

open Set Filter Topology B0 Elem

/-- The inverse V-to-v chart returns the original negative coordinate;
. -/
theorem b0vOfV_b0Vchart {n : ℕ} (hn : 4 ≤ n) {v : ℝ} (hv : v < 0) :
    b0vOfV n (b0Vchart n v) = v := by
  have hn' : (2 * (n : ℝ)) ≠ 0 := by
    have hh : (4 : ℝ) ≤ n := by exact_mod_cast hn
    positivity
  unfold b0vOfV b0Vchart
  rw [abs_neg, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg v) _), one_div,
    Real.rpow_inv_rpow (abs_nonneg v) hn', abs_of_neg hv, neg_neg]

/-- Graph node B0-RPOS, regular-background
intermediate: derive the cone lower bound by a genuine limit, then use the full
B0-EXTPOS conclusion and the frozen within-exterior derivative to propagate it.
The regularity and chart-agreement inputs are the standing B0-SOL background
properties; they are displayed here rather than hidden in a new background carrier.
B0-MONO is invoked directly from its landed source hypotheses. -/
theorem b0Rpos_fromRegularBackground {n : ℕ} (hn : 4 ≤ n) {Λ uIn V0 κ : ℝ}
    {Ωpaper rpaper r : ℝ × ℝ → ℝ} (hΛ : Λ < 0) (hV0 : 0 < V0)
    (hrpaper : ContDiffOn ℝ 2 rpaper (b0D uIn))
    (hΩpaper : ∀ p ∈ b0D uIn, 0 < Ωpaper p)
    (hwave : ∀ p ∈ b0D uIn,
      2 * partialU (b0D uIn) (partialV (b0D uIn) rpaper) p = Λ * Ωpaper p * rpaper p)
    (hΓr : ∀ u ∈ Ico uIn 0, rpaper (u,u) = 0)
    (hΓv : ∀ u ∈ Ico uIn 0, partialV (b0D uIn) rpaper (u,u) = 1 / 2)
    (hr : ContDiffOn ℝ 1 r (b0P n uIn V0))
    (hchart : ∀ p ∈ b0D uIn, r (toUV n p) = rpaper p)
    (hB0EXTPOS : ∀ p ∈ regionExt uIn V0,
      κ / 4 * |p.1| ^ (b0c n ^ 2 + 2) ≤ partialV (regionExt uIn V0) r p ∧
      0 < κ / 4 * |p.1| ^ (b0c n ^ 2 + 2)) :
    (∀ p ∈ b0P n uIn V0 \ gammaP n uIn, 0 < r p) ∧
    ∀ p ∈ regionExt uIn V0,
      r (p.1, 0) ≤ r p ∧ |p.1| / 2 ≤ r (p.1, 0) ∧ 0 < |p.1| / 2 := by
  have hm := b0Mono hΛ hrpaper hΩpaper hwave hΓr hΓv
  have hExt : regionExt uIn V0 ⊆ b0P n uIn V0 := fun p hp =>
    ⟨hp.1, hp.2.1, (b0Vchart_neg (n := n) hp.2.1).le.trans hp.2.2.1, hp.2.2.2⟩
  have hboundary : ∀ u ∈ Ico uIn 0, |u| / 2 ≤ r (u,0) := by
    intro u hu
    have hVG : b0VGamma n u < 0 := b0Vchart_neg hu.2
    have hmaps : MapsTo (fun V : ℝ => (u,V)) (Icc (b0VGamma n u) V0) (b0P n uIn V0) :=
      fun V hV => ⟨hu.1, hu.2, hV.1, hV.2⟩
    have hslice := hr.continuousOn.comp (continuous_const.prodMk continuous_id).continuousOn hmaps
    have hrlim : Tendsto (fun V : ℝ => r (u,V)) (𝓝[<] 0) (𝓝 (r (u,0))) :=
      (hslice.continuousAt (Icc_mem_nhds hVG hV0)).tendsto.mono_left nhdsWithin_le_nhds
    have hnR : (0 : ℝ) < 2 * (n : ℝ) := by
      have hh : (4 : ℝ) ≤ n := by exact_mod_cast hn
      linarith
    have hvC : Continuous (b0vOfV n) :=
      ((continuous_abs.rpow_const (fun _ => Or.inr hnR.le))).neg
    have hvzero : b0vOfV n 0 = 0 := by simp [b0vOfV, Real.zero_rpow hnR.ne']
    have hvlim : Tendsto (fun V : ℝ => (b0vOfV n V - u) / 2)
        (𝓝[<] 0) (𝓝 (-u / 2)) := by
      simpa only [hvzero, zero_sub] using
        (((hvC.tendsto 0).mono_left nhdsWithin_le_nhds).sub_const u).div_const 2
    have hle : -u / 2 ≤ r (u,0) := le_of_tendsto_of_tendsto hvlim hrlim (by
      filter_upwards [Ioo_mem_nhdsLT hVG] with V hV
      have hpImage : (u,V) ∈ toUV n '' b0D uIn := by
        rw [toUV_image_b0D (by omega)]
        exact ⟨hu.1, hu.2, hV.1.le, hV.2⟩
      obtain ⟨q, hq, heq⟩ := hpImage
      have hq1 : q.1 = u := congrArg Prod.fst heq
      have hq2 : q.2 = b0vOfV n V := by
        have hh : b0Vchart n q.2 = V := congrArg Prod.snd heq
        rw [← hh, b0vOfV_b0Vchart hn hq.2.2]
      have hh := (hm q hq).2.2
      rw [← hchart q hq, heq, hq1, hq2] at hh
      exact hh)
    simpa only [abs_of_neg hu.2] using hle
  have hext : ∀ p ∈ regionExt uIn V0,
      r (p.1,0) ≤ r p ∧ |p.1| / 2 ≤ r (p.1,0) ∧ 0 < |p.1| / 2 := by
    intro p hp
    have hmaps : MapsTo (fun V : ℝ => (p.1,V)) (Icc 0 V0) (regionExt uIn V0) :=
      fun V hV => ⟨hp.1, hp.2.1, hV.1, hV.2⟩
    have hrd := (hr.mono hExt).differentiableOn one_ne_zero
    have hmono : MonotoneOn (fun V : ℝ => r (p.1,V)) (Icc 0 V0) := by
      apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 V0)
        ((hr.mono hExt).continuousOn.comp (continuous_const.prodMk continuous_id).continuousOn hmaps)
        (f' := fun V => partialV (regionExt uIn V0) r (p.1,V))
      · intro V hV
        rw [interior_Icc] at hV ⊢
        exact hasDerivWithinAt_vslice (hrd _ (hmaps (Ioo_subset_Icc_self hV)))
          (hmaps.mono_left Ioo_subset_Icc_self)
      · intro V hV
        rw [interior_Icc] at hV
        have hh := hB0EXTPOS (p.1,V) (hmaps (Ioo_subset_Icc_self hV))
        exact (hh.2.trans_le hh.1).le
    exact ⟨hmono ⟨le_rfl, hV0.le⟩ ⟨hp.2.2.1, hp.2.2.2⟩ hp.2.2.1,
      hboundary _ ⟨hp.1, hp.2.1⟩, div_pos (abs_pos.mpr hp.2.1.ne) (by norm_num)⟩
  refine ⟨?_, hext⟩
  intro p hp
  by_cases hV : p.2 < 0
  · have hpImage : p ∈ toUV n '' b0D uIn := by
      rw [toUV_image_b0D (by omega)]
      exact ⟨hp.1.1, hp.1.2.1, hp.1.2.2.1, hV⟩
    obtain ⟨q, hq, rfl⟩ := hpImage
    have hne : q.1 ≠ q.2 := by
      intro he
      apply hp.2
      exact ⟨hq.1, hq.2.1.trans_lt hq.2.2, by simp [toUV, b0VGamma, he]⟩
    have hlt : q.1 < q.2 := lt_of_le_of_ne hq.2.1 hne
    rw [hchart q hq]
    exact (div_pos (sub_pos.mpr hlt) (by norm_num)).trans_le (hm q hq).2.2
  · have he := hext p ⟨hp.1.1, hp.1.2.1, le_of_not_gt hV, hp.1.2.2.2⟩
    exact he.2.2.trans_le (he.2.1.trans he.1)

end CriticalCollapse.B0x287
