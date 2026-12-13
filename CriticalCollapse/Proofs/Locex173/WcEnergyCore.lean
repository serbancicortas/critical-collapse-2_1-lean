module

public import CriticalCollapse.Proofs.SmallB151.LocexWFlat
public import CriticalCollapse.Proofs.LocexLean.MovingIntegrals

/-!
In the Gronwall energy estimate for LOCEX-W (W-c), step 2, a `C²(T)` wave
`w_ρρ - w_tt = H` whose multiplier term obeys the pointwise bound
`2 w_ρ H ≤ C (w_ρ² + w_t²) + S` has `E[w](s) ≤ e^{Cs} (E[w](0) + ∫∫_{T_s} S)`.
-/

@[expose] public section

namespace CriticalCollapse.Locex173

open Set MeasureTheory Loc4 Loc4b CriticalCollapse.LocexLean CriticalCollapse.SmallB151

theorem cutoffBulk_const_mul_density {u v r C : ℝ} {w : ℝ × ℝ → ℝ} :
    cutoffBulk (fun q => C * energyDensity (energyTrapezoid u v) w q) u v 0 r =
      ∫ ρ in (0 : ℝ)..r, C * realSliceEnergy u v w ρ := by
  unfold cutoffBulk realSliceEnergy
  apply intervalIntegral.integral_congr
  intro ρ _
  dsimp only
  rw [intervalIntegral.integral_const_mul]

/-- Energy estimate from the flat identity and a pointwise multiplier bound (EXT:gronwall in
the effective form `locexE_gronwall_step`). -/
theorem energy_of_pointwise {u v : ℝ} (huv : u < v) {w H S : ℝ × ℝ → ℝ} {C : ℝ}
    (hw : ContDiffOn ℝ 2 w (energyTrapezoid u v)) (hH : ContinuousOn H (energyTrapezoid u v))
    (hS : ContinuousOn S (energyTrapezoid u v))
    (hSnn : ∀ q ∈ energyTrapezoid u v, 0 ≤ S q) (hC : 0 ≤ C)
    (hwave : ∀ q ∈ energyTrapezoid u v,
      partialU (energyTrapezoid u v) (partialU (energyTrapezoid u v) w) q -
        partialV (energyTrapezoid u v) (partialV (energyTrapezoid u v) w) q = H q)
    (hpt : ∀ q ∈ energyTrapezoid u v,
      2 * (partialU (energyTrapezoid u v) w q * H q) ≤
        C * energyDensity (energyTrapezoid u v) w q + S q)
    {s : ℝ} (hs0 : 0 ≤ s) (hs : s ≤ (v - u) / 2) :
    realSliceEnergy u v w s ≤ Real.exp (C * s) * (realSliceEnergy u v w 0 +
      ∫ ρ in (0 : ℝ)..s, ∫ t in (u + ρ)..(v - ρ), S (ρ, t)) := by
  set K := energyTrapezoid u v with hKdef
  have hδ : 0 < v - u := sub_pos.mpr huv
  have hK : UniqueDiffOn ℝ K := by
    rw [hKdef, locexE_trapezoid_eq_deltaJ]
    exact uniqueDiffOn_deltaJ u hδ
  have hmaps : ∀ r : ℝ, r ≤ (v - u) / 2 →
      MapsTo (trapezoidMap u v) (Icc (0 : ℝ) r ×ˢ Icc (0 : ℝ) 1) K := by
    intro r hr q hq
    have hqp : q ∈ Icc ((0 : ℝ), (0 : ℝ)) (r, 1) := ⟨⟨hq.1.1, hq.2.1⟩, hq.1.2, hq.2.2⟩
    obtain ⟨h1, -, h3, h4⟩ := locexE_trapezoidMap_mem hr hqp
    exact ⟨h1, h3, h4⟩
  have hwu : ContinuousOn (partialU K w) K :=
    (contDiffOn_dirD (e := (1, 0)) (n := 1) hK hw).continuousOn
  have hwv : ContinuousOn (partialV K w) K :=
    (contDiffOn_dirD (e := (0, 1)) (n := 1) hK hw).continuousOn
  have hEc : ContinuousOn (realSliceEnergy u v w) (Icc 0 s) :=
    (locexE_slice_energy_continuous huv (hw.of_le (by norm_num))).mono
      (Icc_subset_Icc le_rfl (hs.trans (le_refl _)))
  have hPc : ContinuousOn (energyDensity K w) K := (hwu.pow 2).add (hwv.pow 2)
  have hf1 : ContinuousOn (fun q => 2 * (partialU K w q * H q)) K :=
    continuousOn_const.mul (hwu.mul hH)
  have hA : ContinuousOn (fun q => C * energyDensity K w q) K := continuousOn_const.mul hPc
  have hg1 : ContinuousOn (fun q => C * energyDensity K w q + S q) K := hA.add hS
  set Hs := ∫ ρ in (0 : ℝ)..s, ∫ t in (u + ρ)..(v - ρ), S (ρ, t) with hHs
  have hGc : ContinuousOn (fun ρ => ∫ t in (u + ρ)..(v - ρ), S (ρ, t)) (Icc 0 s) :=
    locexE_moving_integral_continuous (hmaps s hs) hS
  have hGnn : ∀ ρ ∈ Icc (0 : ℝ) s, 0 ≤ ∫ t in (u + ρ)..(v - ρ), S (ρ, t) := by
    intro ρ hρ
    exact intervalIntegral.integral_nonneg (by linarith [hρ.2])
      (fun t ht => hSnn _ ⟨hρ.1, ht.1, ht.2⟩)
  have key : ∀ r ∈ Icc (0 : ℝ) s,
      realSliceEnergy u v w r ≤ (realSliceEnergy u v w 0 + Hs) +
        ∫ ρ in (0 : ℝ)..r, C * realSliceEnergy u v w ρ := by
    intro r hr
    have hrs : r ≤ (v - u) / 2 := hr.2.trans hs
    have hid := locexW_flatIdentity huv hw hwave hr.1 hrs
    have hL : 0 ≤ ∫ ρ in (0 : ℝ)..r, (partialV K w (ρ, u + ρ) + partialU K w (ρ, u + ρ)) ^ 2 :=
      intervalIntegral.integral_nonneg hr.1 (fun _ _ => sq_nonneg _)
    have hR : 0 ≤ ∫ ρ in (0 : ℝ)..r, (partialV K w (ρ, v - ρ) - partialU K w (ρ, v - ρ)) ^ 2 :=
      intervalIntegral.integral_nonneg hr.1 (fun _ _ => sq_nonneg _)
    have h2 := locexE_cutoffBulk_mono hr.1 hrs (hmaps r hrs) hf1 hg1 hpt
    rw [locexE_cutoffBulk_add hr.1 (hmaps r hrs) hA hS, cutoffBulk_two_mul,
      cutoffBulk_const_mul_density] at h2
    have hHle : cutoffBulk S u v 0 r ≤ Hs := by
      unfold cutoffBulk
      refine intervalIntegral.integral_mono_interval le_rfl hr.1 hr.2 ?_
        (hGc.intervalIntegrable_of_Icc hs0)
      exact (ae_restrict_iff' measurableSet_Ioc).mpr (Filter.Eventually.of_forall
        (fun ρ hρ => hGnn ρ ⟨hρ.1.le, hρ.2⟩))
    unfold cutoffBulk at h2 hHle
    have hE : realSliceEnergy u v w r ≤ realSliceEnergy u v w 0 +
        2 * ∫ ρ in (0 : ℝ)..r, ∫ t in (u + ρ)..(v - ρ), partialU K w (ρ, t) * H (ρ, t) := by
      linarith
    linarith
  have hg := locexE_gronwall_step (E := realSliceEnergy u v w) (ρ := s) (A := C) (E₀ := _) hEc
    hC key
  exact hg s ⟨hs0, le_rfl⟩

end CriticalCollapse.Locex173
