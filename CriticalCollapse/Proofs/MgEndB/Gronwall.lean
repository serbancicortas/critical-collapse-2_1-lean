module

public import CriticalCollapse.Proofs.Ext.Gronwall

@[expose] public section
namespace CriticalCollapse.MgEndB
open Set MeasureTheory Filter Topology

/-- Analytic step for MG-PSIp#gronwall:
retain the bulk in the estimate while applying integral Grönwall to its
continuous scalar majorant. This gives all three source energy bounds. -/
theorem psi_gronwall_energy {S B : ℝ → ℝ} {T a κ : ℝ}
    (hT : 0 ≤ T) (hκ : 0 ≤ κ) (hS : ContinuousOn S (Icc 0 T))
    (hS0 : ∀ t ∈ Icc 0 T, 0 ≤ S t)
    (hB0 : ∀ t ∈ Icc 0 T, 0 ≤ B t)
    (henergy : ∀ t ∈ Icc 0 T,
      S t + B t / 12 ≤ a + ∫ s in (0 : ℝ)..t, κ * S s) :
    ∀ t ∈ Icc 0 T,
      S t ≤ a * Real.exp (κ * t) ∧
      B t ≤ 12 * a * Real.exp (κ * t) ∧
      S t + B t ≤ 13 * a * Real.exp (κ * t) := by
  let F : ℝ → ℝ := fun t => a + ∫ s in (0 : ℝ)..t, κ * S s
  have hFc : ContinuousOn F (Icc 0 T) := continuousOn_const.add
    (Ext.continuousOn_primitive_Icc hT (hS.const_mul κ))
  have hSF : ∀ t ∈ Icc 0 T, S t ≤ F t := by
    intro t ht
    have := henergy t ht
    have := hB0 t ht
    dsimp only [F]
    linarith
  have hF : ∀ t ∈ Icc 0 T, F t ≤ a + ∫ s in (0 : ℝ)..t, κ * F s := by
    intro t ht
    dsimp only [F]
    apply add_le_add_right
    apply intervalIntegral.integral_mono_on ht.1
    · exact ((hS.const_mul κ).mono (Icc_subset_Icc_right ht.2)).intervalIntegrable_of_Icc ht.1
    · exact ((hFc.const_mul κ).mono (Icc_subset_Icc_right ht.2)).intervalIntegrable_of_Icc ht.1
    · intro s hs
      exact mul_le_mul_of_nonneg_left (hSF s ⟨hs.1,hs.2.trans ht.2⟩) hκ
  have hFe := Ext.gronwall_integral_const hFc hκ hF
  intro t ht
  have hFt : F t ≤ a * Real.exp (κ * t) := by
    simpa only [sub_zero] using hFe t ht
  have he : S t + B t / 12 ≤ a * Real.exp (κ * t) := (henergy t ht).trans hFt
  have hs := hS0 t ht
  have hb := hB0 t ht
  have hst := (hSF t ht).trans hFt
  exact ⟨hst,by linarith only [he,hs],by linarith only [he,hs,hst]⟩

/-- Analytic limit step for MG-PSIp#gronwall and MG-PSIp: cutoff errors tending to zero disappear without changing the
constant 13. Slice and bulk limits are kept separate in the hypotheses. -/
theorem psi_cutoff_energy_limit {ι : Type*} {l : Filter ι} [NeBot l]
    {S B e : ι → ℝ} {s b a κ T : ℝ}
    (hS : Tendsto S l (𝓝 s)) (hB : Tendsto B l (𝓝 b))
    (he : Tendsto e l (𝓝 0))
    (hb : ∀ᶠ i in l, S i + B i ≤ 13 * (a + e i) * Real.exp (κ * T)) :
    s + b ≤ 13 * a * Real.exp (κ * T) := by
  have hr : Tendsto (fun i => 13 * (a + e i) * Real.exp (κ * T)) l
      (𝓝 (13 * a * Real.exp (κ * T))) := by
    simpa only [add_zero] using ((tendsto_const_nhds.add he).const_mul 13).mul_const
      (Real.exp (κ * T))
  exact le_of_tendsto_of_tendsto (hS.add hB) hr hb

end CriticalCollapse.MgEndB
