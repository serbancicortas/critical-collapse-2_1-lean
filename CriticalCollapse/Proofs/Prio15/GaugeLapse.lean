module

public import CriticalCollapse.Proofs.Prio15.PowerChart

@[expose] public section

namespace CriticalCollapse.Prio15
open Set Filter Topology B0 Elem DoubleNull

/-- Analytic helper for Graph node GT-35:
the positive derivative of H on the compact cone has a uniform positive
lower bound, with within derivatives at both cone endpoints. -/
theorem gt35_coneDerivative_lowerBound {n : ℕ} {a b : ℝ}
    (ha : a < 0) (hb : 0 < b) {H : ℝ → ℝ}
    (hH : ContDiffOn ℝ 4 H (Icc (b0VGamma n a) b))
    (hpos : ∀ V ∈ Icc (b0VGamma n a) b,
      0 < derivWithin H (Icc (b0VGamma n a) b) V) :
    ∃ m > 0, ∀ V ∈ Icc (b0VGamma n a) b,
      m ≤ derivWithin H (Icc (b0VGamma n a) b) V := by
  exact isCompact_Icc.exists_forall_le'
    (hH.continuousOn_derivWithin
      (uniqueDiffOn_Icc ((b0Vchart_neg (n := n) ha).trans hb)) (by norm_num)) hpos

/-- Analytic helper for Graph node GT-35:
the model lapse tends to zero even for a varying outgoing coordinate.
The source bound is pointwise on the actual mixed-chart domain; no finite
source-lapse limit along a fixed ray is assumed. This is an analytic
implication, not a full predecessor or a complete GT-35 declaration. -/
theorem gt35_modelLapse_varyingV {ι : Type*} {l : Filter ι} {u V : ι → ℝ}
    {n : ℕ} (hn : 4 ≤ n) {a b q C : ℝ} (ha : a < 0) (hb : 0 < b) (hq : 0 < q)
    {H : ℝ → ℝ} {Ω : ℝ × ℝ → ℝ}
    (hH : ContDiffOn ℝ 4 H (Icc (b0VGamma n a) b))
    (hpos : ∀ W ∈ Icc (b0VGamma n a) b,
      0 < derivWithin H (Icc (b0VGamma n a) b) W)
    (hΩ : ∀ p ∈ b0P n a b, |Ω p| ≤ C * |p.1| ^ q)
    (hu : Tendsto u l (𝓝[<] 0))
    (hmem : ∀ᶠ i in l, (u i, V i) ∈ b0P n a b) :
    Tendsto (fun i => Ω (u i, V i) /
      (derivWithin (fun s => H (b0VGamma n s)) (Ico a 0) (u i) *
        derivWithin H (Icc (b0VGamma n a) b) (V i))) l (𝓝 0) := by
  obtain ⟨m, hm, hml⟩ := gt35_coneDerivative_lowerBound ha hb hH hpos
  have h0J : (0 : ℝ) ∈ Icc (b0VGamma n a) b :=
    ⟨(b0Vchart_neg ha).le, hb.le⟩
  have hdf := (gt35_negativeDerivative_atTop hn ha hb hH (hpos 0 h0J)).comp hu
  have hmaps := gt35_centreChart_mapsTo (n := n) (a := a) (by omega) hb.le
  have hVmem : ∀ᶠ i in l, V i ∈ Icc (b0VGamma n a) b := by
    filter_upwards [hmem] with i hi
    exact ⟨(hmaps ⟨hi.1, hi.2.1⟩).1.trans hi.2.2.1, hi.2.2.2⟩
  have hden : Tendsto (fun i =>
      derivWithin (fun s => H (b0VGamma n s)) (Ico a 0) (u i) *
        derivWithin H (Icc (b0VGamma n a) b) (V i)) l atTop := by
    apply tendsto_atTop_mono' l _ (hdf.atTop_mul_const hm)
    filter_upwards [hVmem, hdf.eventually_ge_atTop 0] with i hi hdi
    exact mul_le_mul_of_nonneg_left (hml _ hi) hdi
  have hu0 : Tendsto u l (𝓝 0) := hu.mono_right nhdsWithin_le_nhds
  have hpow : Tendsto (fun i => C * |u i| ^ q) l (𝓝 0) := by
    have ht : Tendsto (fun i => |u i|) l (𝓝 0) := by
      convert! (continuous_abs.tendsto 0).comp hu0 using 1
      simp only [abs_zero]
    have hr := (Real.continuous_rpow_const hq.le).tendsto 0
    have h := (hr.comp ht).const_mul C
    convert! h using 1
    simp only [Real.zero_rpow hq.ne', mul_zero]
  have habs : Tendsto (fun i => |Ω (u i, V i)|) l (𝓝 0) := by
    apply squeeze_zero' (Eventually.of_forall (fun i => abs_nonneg _)) _ hpow
    filter_upwards [hmem] with i hi using hΩ _ hi
  have hOm : Tendsto (fun i => Ω (u i, V i)) l (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr (by simpa only [Real.norm_eq_abs] using habs)
  exact hOm.div_atTop hden

end CriticalCollapse.Prio15
