module

public import CriticalCollapse.Proofs.LocexLean.EnergyDomain
public import CriticalCollapse.Proofs.LocexLean.JetCalculus

@[expose] public section

namespace CriticalCollapse.LocexLean

open Set Filter MeasureTheory Topology Loc4 Loc4b

/-- Real slice energy,. Unlike the cutoff density, this
uses the C¹ scalar's within-domain derivatives on the whole closed trapezoid. -/
noncomputable def realSliceEnergy (u v : ℝ) (φ : ℝ × ℝ → ℝ) (s : ℝ) : ℝ :=
  ∫ t in (u+s)..(v-s), energyDensity (energyTrapezoid u v) φ (s,t)

/-- Graph node LOCEX-E: the source's C¹
regularity alone makes the slice energy continuous up to the centre. -/
theorem locexE_slice_energy_continuous {u v : ℝ} (huv : u < v) {φ : ℝ × ℝ → ℝ}
    (hφ : ContDiffOn ℝ 1 φ (energyTrapezoid u v)) :
    ContinuousOn (realSliceEnergy u v φ) (Icc 0 ((v-u)/2)) := by
  have hT : UniqueDiffOn ℝ (energyTrapezoid u v) := by
    rw [locexE_trapezoid_eq_deltaJ]
    exact uniqueDiffOn_deltaJ u (sub_pos.mpr huv)
  have hu : ContinuousOn (partialU (energyTrapezoid u v) φ) (energyTrapezoid u v) :=
    (contDiffOn_dirD (e := (1,0)) (n := 0) hT hφ).continuousOn
  have hv : ContinuousOn (partialV (energyTrapezoid u v) φ) (energyTrapezoid u v) :=
    (contDiffOn_dirD (e := (0,1)) (n := 0) hT hφ).continuousOn
  have hP : ContinuousOn (energyDensity (energyTrapezoid u v) φ) (energyTrapezoid u v) :=
    (hu.pow 2).add (hv.pow 2)
  have hm : MapsTo (trapezoidMap u v) (Icc 0 ((v-u)/2) ×ˢ Icc (0 : ℝ) 1)
      (energyTrapezoid u v) := by
    intro q hq
    have hqp : q ∈ Icc (0,0) ((v-u)/2,1) := ⟨⟨hq.1.1,hq.2.1⟩,hq.1.2,hq.2.2⟩
    obtain ⟨hρ,-,hlo,hhi⟩ := locexE_trapezoidMap_mem le_rfl hqp
    exact ⟨hρ,hlo,hhi⟩
  exact locexE_moving_integral_continuous hm hP

/-- Graph node LOCEX-E: the centre slice energy is
exactly the squared derivative of the prescribed datum, with within-interval derivatives. -/
theorem locexE_centre_energy {u v : ℝ} (huv : u < v) {r φ : ℝ × ℝ → ℝ} {F : ℝ → ℝ}
    (h : ScalarEnergySolution u v r φ F) :
    realSliceEnergy u v φ 0 = ∫ t in u..v, derivWithin F (Icc u v) t ^ 2 := by
  have hm : ∀ t ∈ Icc u v, ((0 : ℝ),t) ∈ energyTrapezoid u v :=
    fun t ht => ⟨le_rfl,by simpa using ht.1,by simpa using ht.2⟩
  have htime : ∀ t ∈ Icc u v, partialV (energyTrapezoid u v) φ (0,t) = derivWithin F (Icc u v) t := by
    intro t ht
    rw [← locexJet_trace_derivWithin (uniqueDiffOn_Icc huv) hm
      (h.scalar_regular.differentiableOn (by norm_num)) ht,
      derivWithin_congr h.centre_value (h.centre_value t ht)]
  unfold realSliceEnergy
  simp only [add_zero,sub_zero]
  apply intervalIntegral.integral_congr
  intro t ht
  rw [uIcc_of_le huv.le] at ht
  unfold energyDensity
  dsimp only
  rw [h.centre_radial t ht,htime t ht]
  simp

/-- Graph node LOCEX-E: the bottom slice converges
to the datum energy along the explicit monotone cutoffs 1/(n+1), from C¹(T) alone. -/
theorem locexE_bottom_limit {u v : ℝ} (huv : u < v) {r φ : ℝ × ℝ → ℝ} {F : ℝ → ℝ}
    (h : ScalarEnergySolution u v r φ F) :
    Tendsto (fun n : ℕ => realSliceEnergy u v φ (1/(n+1 : ℝ))) atTop
      (𝓝 (∫ t in u..v, derivWithin F (Icc u v) t ^ 2)) := by
  have hhalf : 0 < (v-u)/2 := by linarith
  have hE := (locexE_slice_energy_continuous huv h.scalar_regular) 0 ⟨le_rfl,hhalf.le⟩
  have hlim : Tendsto (fun n : ℕ => 1/(n+1 : ℝ)) atTop (𝓝 (0 : ℝ)) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have hmem : ∀ᶠ n : ℕ in atTop, 1/(n+1 : ℝ) ∈ Icc 0 ((v-u)/2) := by
    filter_upwards [hlim.eventually (gt_mem_nhds hhalf)] with n hn
    exact ⟨by positivity,hn.le⟩
  have ht : Tendsto (fun n : ℕ => 1/(n+1 : ℝ)) atTop (𝓝[Icc 0 ((v-u)/2)] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨hlim,hmem⟩
  simpa only [locexE_centre_energy huv h,Function.comp_def] using hE.tendsto.comp ht

/-- Graph node LOCEX-E: replacing the off-centre
partial domain by T does not change a slice's real energy at positive radius. -/
theorem locexE_slice_offCentre_eq {u v s : ℝ} (hs : 0 < s) (φ : ℝ × ℝ → ℝ) :
    (∫ t in (u+s)..(v-s), energyDensity (energyOffCentre u v) φ (s,t)) = realSliceEnergy u v φ s := by
  apply intervalIntegral.integral_congr
  intro t _
  obtain ⟨hu,hv⟩ := locexE_offCentre_partials u v φ (q := (s,t)) hs
  unfold energyDensity
  dsimp only
  rw [hu,hv]

end CriticalCollapse.LocexLean
