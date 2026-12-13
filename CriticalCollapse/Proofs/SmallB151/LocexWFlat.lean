module

public import CriticalCollapse.Proofs.LocexLean.EnergySource
public import CriticalCollapse.Proofs.LocexLean.EnergyCutoff
public import CriticalCollapse.Proofs.LocexLean.Energy

@[expose] public section

namespace CriticalCollapse.SmallB151

open Set MeasureTheory Loc4 Loc4b CriticalCollapse.LocexLean

/-- Graph node LOCEX-W (W-a): the flat multiplier identity
`∂_ρ P + ∂_t Q = 2 w_ρ (w_ρρ - w_tt) = 2 w_ρ H` for `P = w_ρ² + w_t²`, `Q = -2 w_t w_ρ`. -/
theorem locexW_multiplier {D : Set (ℝ × ℝ)} {w H : ℝ × ℝ → ℝ}
    (hD : UniqueDiffOn ℝ D) (hw : ContDiffOn ℝ 2 w D)
    {p : ℝ × ℝ} (hp : p ∈ D) (hpi : p ∈ closure (interior D))
    (heq : partialU D (partialU D w) p - partialV D (partialV D w) p = H p) :
    partialU D (energyDensity D w) p + partialV D (energyTimeFlux D w) p =
      2 * partialU D w p * H p := by
  have hu := DoubleNull.differentiableWithinAt_partialU hw hD hp
  have hv := DoubleNull.differentiableWithinAt_partialV hw hD hp
  have hu2 : DifferentiableWithinAt ℝ (fun q => partialU D w q ^ 2) D p := hu.pow 2
  have hv2 : DifferentiableWithinAt ℝ (fun q => partialV D w q ^ 2) D p := hv.pow 2
  have hprod : DifferentiableWithinAt ℝ (fun q => partialV D w q * partialU D w q) D p := hv.mul hu
  have hc := DoubleNull.partialU_partialV_comm hw hD hp hpi
  unfold energyDensity energyTimeFlux
  rw [DoubleNull.partialU_add (hD p hp) hu2 hv2,
    DoubleNull.partialU_sq (hD p hp) hu, DoubleNull.partialU_sq (hD p hp) hv,
    GT03.partialV_const_mul (-2) (hD p hp) hprod,
    DoubleNull.partialV_mul (hD p hp) hv hu, ← hc]
  linear_combination 2 * partialU D w p * heq

/-- Graph node LOCEX-W (W-a): the flat sideways energy
identity for `w ∈ C²(T)` and `H ∈ C⁰(T)` with `w_ρρ - w_tt = H` on `T`, for every
`0 ≤ s ≤ (v-u)/2`:
`E[w](s) + ∫_0^s (w_t+w_ρ)²(ρ,u+ρ)dρ + ∫_0^s (w_t-w_ρ)²(ρ,v-ρ)dρ = E[w](0) + 2∫∫_{T_s} w_ρ H`. -/
theorem locexW_flatIdentity {u v : ℝ} (huv : u < v) {w H : ℝ × ℝ → ℝ}
    (hw : ContDiffOn ℝ 2 w (energyTrapezoid u v))
    (hwave : ∀ q ∈ energyTrapezoid u v,
      partialU (energyTrapezoid u v) (partialU (energyTrapezoid u v) w) q -
        partialV (energyTrapezoid u v) (partialV (energyTrapezoid u v) w) q = H q)
    {s : ℝ} (hs0 : 0 ≤ s) (hs : s ≤ (v - u) / 2) :
    realSliceEnergy u v w s +
      (∫ ρ in (0 : ℝ)..s, (partialV (energyTrapezoid u v) w (ρ, u + ρ) +
        partialU (energyTrapezoid u v) w (ρ, u + ρ)) ^ 2) +
      (∫ ρ in (0 : ℝ)..s, (partialV (energyTrapezoid u v) w (ρ, v - ρ) -
        partialU (energyTrapezoid u v) w (ρ, v - ρ)) ^ 2) =
    realSliceEnergy u v w 0 +
      2 * ∫ ρ in (0 : ℝ)..s, ∫ t in (u + ρ)..(v - ρ),
        partialU (energyTrapezoid u v) w (ρ, t) * H (ρ, t) := by
  set K := energyTrapezoid u v with hKdef
  rcases hs0.eq_or_lt with h0 | hspos
  · subst h0
    simp
  have hδ : 0 < v - u := sub_pos.mpr huv
  have hK : UniqueDiffOn ℝ K := by
    rw [hKdef, locexE_trapezoid_eq_deltaJ]
    exact uniqueDiffOn_deltaJ u hδ
  have hcl : K ⊆ closure (interior K) := by
    rw [hKdef, locexE_trapezoid_eq_deltaJ]
    exact subset_closure_interior_deltaJ u hδ
  have hm : MapsTo (trapezoidMap u v) (Icc (0 : ℝ) s ×ˢ Icc (0 : ℝ) 1) K := by
    intro q hq
    have hqp : q ∈ Icc ((0 : ℝ), (0 : ℝ)) (s, 1) := ⟨⟨hq.1.1, hq.2.1⟩, hq.1.2, hq.2.2⟩
    obtain ⟨h1, -, h3, h4⟩ := locexE_trapezoidMap_mem hs hqp
    exact ⟨h1, h3, h4⟩
  obtain ⟨hP, hQ⟩ := locexE_flux_regular hK hw
  have he := locexE_cutoff_flux hspos hm hP hQ
  have hl : (∫ ρ in (0 : ℝ)..s, energyDensity K w (ρ, u + ρ) - energyTimeFlux K w (ρ, u + ρ)) =
      ∫ ρ in (0 : ℝ)..s, (partialV K w (ρ, u + ρ) + partialU K w (ρ, u + ρ)) ^ 2 := by
    apply intervalIntegral.integral_congr
    intro ρ _
    exact (locexE_nullFluxes K w (ρ, u + ρ)).1
  have hr : (∫ ρ in (0 : ℝ)..s, energyDensity K w (ρ, v - ρ) + energyTimeFlux K w (ρ, v - ρ)) =
      ∫ ρ in (0 : ℝ)..s, (partialV K w (ρ, v - ρ) - partialU K w (ρ, v - ρ)) ^ 2 := by
    apply intervalIntegral.integral_congr
    intro ρ _
    exact (locexE_nullFluxes K w (ρ, v - ρ)).2
  rw [hl, hr] at he
  have hbulk : (∫ ρ in (0 : ℝ)..s, ∫ t in (u + ρ)..(v - ρ),
      partialU K (energyDensity K w) (ρ, t) + partialV K (energyTimeFlux K w) (ρ, t)) =
      2 * ∫ ρ in (0 : ℝ)..s, ∫ t in (u + ρ)..(v - ρ), partialU K w (ρ, t) * H (ρ, t) := by
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro ρ hρ
    rw [uIcc_of_le hspos.le] at hρ
    dsimp only
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro t ht
    rw [uIcc_of_le (by linarith [hρ.2])] at ht
    have hmem : (ρ, t) ∈ K := ⟨hρ.1, ht.1, ht.2⟩
    dsimp only
    rw [locexW_multiplier hK hw hmem (hcl hmem) (hwave _ hmem)]
    ring
  rw [hbulk] at he
  simpa [realSliceEnergy, hKdef] using he

theorem cutoffBulk_two_mul {f : ℝ × ℝ → ℝ} {u v r : ℝ} :
    cutoffBulk (fun q => 2 * f q) u v 0 r = 2 * cutoffBulk f u v 0 r := by
  unfold cutoffBulk
  rw [← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro ρ _
  dsimp only
  rw [← intervalIntegral.integral_const_mul]

/-- Graph node LOCEX-W (W-a): the flat energy estimate
`E[w](ρ') ≤ e^{ρ'} (E[w](0) + ∫∫_{T_{ρ'}} H²)` for `w ∈ C²(T)`, `H ∈ C⁰(T)`,
`w_ρρ - w_tt = H`, `0 ≤ ρ' ≤ (v-u)/2`. -/
theorem locexW_flatEstimate {u v : ℝ} (huv : u < v) {w H : ℝ × ℝ → ℝ}
    (hw : ContDiffOn ℝ 2 w (energyTrapezoid u v)) (hH : ContinuousOn H (energyTrapezoid u v))
    (hwave : ∀ q ∈ energyTrapezoid u v,
      partialU (energyTrapezoid u v) (partialU (energyTrapezoid u v) w) q -
        partialV (energyTrapezoid u v) (partialV (energyTrapezoid u v) w) q = H q)
    {s : ℝ} (hs0 : 0 ≤ s) (hs : s ≤ (v - u) / 2) :
    realSliceEnergy u v w s ≤ Real.exp s * (realSliceEnergy u v w 0 +
      ∫ ρ in (0 : ℝ)..s, ∫ t in (u + ρ)..(v - ρ), H (ρ, t) ^ 2) := by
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
  -- the pointwise integrands
  have hf1 : ContinuousOn (fun q => 2 * (partialU K w q * H q)) K :=
    continuousOn_const.mul (hwu.mul hH)
  have hg1 : ContinuousOn (fun q => partialU K w q ^ 2 + H q ^ 2) K := (hwu.pow 2).add (hH.pow 2)
  have hA : ContinuousOn (fun q => partialU K w q ^ 2) K := hwu.pow 2
  have hB : ContinuousOn (fun q => H q ^ 2) K := hH.pow 2
  have hPc : ContinuousOn (energyDensity K w) K := (hwu.pow 2).add (hwv.pow 2)
  have hle1 : ∀ q ∈ K, 2 * (partialU K w q * H q) ≤ partialU K w q ^ 2 + H q ^ 2 := by
    intro q _
    nlinarith [sq_nonneg (partialU K w q - H q)]
  -- Hbulk(s) is nonneg and monotone
  set Hs := ∫ ρ in (0 : ℝ)..s, ∫ t in (u + ρ)..(v - ρ), H (ρ, t) ^ 2 with hHs
  have hGc : ContinuousOn (fun ρ => ∫ t in (u + ρ)..(v - ρ), H (ρ, t) ^ 2) (Icc 0 s) :=
    locexE_moving_integral_continuous (hmaps s hs) hB
  have hGnn : ∀ ρ ∈ Icc (0 : ℝ) s, 0 ≤ ∫ t in (u + ρ)..(v - ρ), H (ρ, t) ^ 2 := by
    intro ρ hρ
    exact intervalIntegral.integral_nonneg (by linarith [hρ.2]) (fun t _ => sq_nonneg _)
  have key : ∀ r ∈ Icc (0 : ℝ) s,
      realSliceEnergy u v w r ≤ (realSliceEnergy u v w 0 + Hs) +
        ∫ ρ in (0 : ℝ)..r, 1 * realSliceEnergy u v w ρ := by
    intro r hr
    have hrs : r ≤ (v - u) / 2 := hr.2.trans hs
    have hid := locexW_flatIdentity huv hw hwave hr.1 hrs
    have hL : 0 ≤ ∫ ρ in (0 : ℝ)..r, (partialV K w (ρ, u + ρ) + partialU K w (ρ, u + ρ)) ^ 2 :=
      intervalIntegral.integral_nonneg hr.1 (fun _ _ => sq_nonneg _)
    have hR : 0 ≤ ∫ ρ in (0 : ℝ)..r, (partialV K w (ρ, v - ρ) - partialU K w (ρ, v - ρ)) ^ 2 :=
      intervalIntegral.integral_nonneg hr.1 (fun _ _ => sq_nonneg _)
    -- 2 B(r) ≤ A(r) + Hbulk(r)
    have h2 := locexE_cutoffBulk_mono hr.1 hrs (hmaps r hrs) hf1 hg1 hle1
    rw [locexE_cutoffBulk_add hr.1 (hmaps r hrs) hA hB, cutoffBulk_two_mul] at h2
    -- A(r) ≤ ∫_0^r E
    have hAle : cutoffBulk (fun q => partialU K w q ^ 2) u v 0 r ≤
        ∫ ρ in (0 : ℝ)..r, realSliceEnergy u v w ρ := by
      have hAc : ContinuousOn (fun ρ => ∫ t in (u + ρ)..(v - ρ), partialU K w (ρ, t) ^ 2)
          (Icc 0 r) := locexE_moving_integral_continuous (hmaps r hrs) hA
      have hEcr : ContinuousOn (realSliceEnergy u v w) (Icc 0 r) :=
        hEc.mono (Icc_subset_Icc le_rfl hr.2)
      unfold cutoffBulk
      apply intervalIntegral.integral_mono_on hr.1 (hAc.intervalIntegrable_of_Icc hr.1)
        (hEcr.intervalIntegrable_of_Icc hr.1)
      intro ρ hρ
      have hρs : ρ ≤ (v - u) / 2 := hρ.2.trans hrs
      have hline : ∀ g : ℝ × ℝ → ℝ, ContinuousOn g K →
          ContinuousOn (fun t => g (ρ, t)) (Icc (u + ρ) (v - ρ)) := fun g hg =>
        hg.comp (by fun_prop) (fun t ht => ⟨hρ.1, ht.1, ht.2⟩)
      have hle : u + ρ ≤ v - ρ := by linarith
      unfold realSliceEnergy
      apply intervalIntegral.integral_mono_on hle
        ((hline _ hA).intervalIntegrable_of_Icc hle)
        ((hline (energyDensity K w) hPc).intervalIntegrable_of_Icc hle)
      intro t ht
      show partialU K w (ρ, t) ^ 2 ≤ energyDensity K w (ρ, t)
      unfold energyDensity
      nlinarith [sq_nonneg (partialV K w (ρ, t))]
    -- Hbulk(r) ≤ Hbulk(s)
    have hHle : cutoffBulk (fun q => H q ^ 2) u v 0 r ≤ Hs := by
      unfold cutoffBulk
      refine intervalIntegral.integral_mono_interval le_rfl hr.1 hr.2 ?_
        (hGc.intervalIntegrable_of_Icc hs0)
      exact (ae_restrict_iff' measurableSet_Ioc).mpr (Filter.Eventually.of_forall
        (fun ρ hρ => hGnn ρ ⟨hρ.1.le, hρ.2⟩))
    unfold cutoffBulk at h2 hAle hHle
    have hE : realSliceEnergy u v w r ≤ realSliceEnergy u v w 0 +
        2 * ∫ ρ in (0 : ℝ)..r, ∫ t in (u + ρ)..(v - ρ), partialU K w (ρ, t) * H (ρ, t) := by
      linarith
    simp only [one_mul]
    linarith
  have hg := locexE_gronwall_step (E := realSliceEnergy u v w) (ρ := s) (A := 1) (E₀ := _) hEc
    zero_le_one key
  have := hg s ⟨hs0, le_rfl⟩
  simpa using this

end CriticalCollapse.SmallB151
