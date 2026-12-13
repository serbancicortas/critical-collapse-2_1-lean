module

public import CriticalCollapse.Proofs.LocexLean.EnergyDomain

@[expose] public section

namespace CriticalCollapse.LocexLean

open Set Filter MeasureTheory Topology
open scoped ENNReal

/-- Graph node LOCEX-E: a finite nonnegative
continuous interval integral agrees with its extended nonnegative integral. -/
theorem locexE_ofReal_intervalIntegral {a b : ℝ} {f : ℝ → ℝ} (hab : a ≤ b)
    (hf : ContinuousOn f (Icc a b)) (hn : ∀ x ∈ Icc a b, 0 ≤ f x) :
    ENNReal.ofReal (∫ x in a..b, f x) = ∫⁻ x in Icc a b, ENNReal.ofReal (f x) := by
  rw [intervalIntegral.integral_of_le hab]
  have hi : IntegrableOn f (Ioc a b) volume :=
    (hf.integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self
  have hnn : 0 ≤ᵐ[volume.restrict (Ioc a b)] f := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    exact hn x (Ioc_subset_Icc_self hx)
  rw [ofReal_integral_eq_lintegral_ofReal hi hnn]
  exact setLIntegral_congr Ioc_ae_eq_Icc

/-- Graph node LOCEX-E: the real cutoff bulk
integral is exactly the iterated extended nonnegative integral; continuity and
nonnegativity are only required on the original positive-radius trapezoid. -/
theorem locexE_ofReal_cutoffBulk {u v ε s : ℝ} (hε : 0 < ε) (hεs : ε ≤ s)
    (hs : s ≤ (v-u)/2) {f : ℝ × ℝ → ℝ}
    (hf : ContinuousOn f (energyOffCentre u v)) (hn : ∀ q ∈ energyOffCentre u v, 0 ≤ f q) :
    ENNReal.ofReal (cutoffBulk f u v ε s) =
      ∫⁻ ρ in Icc ε s, ∫⁻ t in Icc (u+ρ) (v-ρ), ENNReal.ofReal (f (ρ,t)) := by
  have hm := locexE_cutoff_maps hε hs
  have hline : ∀ ρ ∈ Icc ε s, ∀ t ∈ Icc (u+ρ) (v-ρ), (ρ,t) ∈ energyOffCentre u v := by
    intro ρ hρ t ht
    have hρpos : 0 < ρ := lt_of_lt_of_le hε hρ.1
    exact ⟨⟨hρpos.le,ht.1,ht.2⟩,hρpos⟩
  have hcont : ∀ ρ ∈ Icc ε s, ContinuousOn (fun t => f (ρ,t)) (Icc (u+ρ) (v-ρ)) := by
    intro ρ hρ
    exact hf.comp (by fun_prop) (hline ρ hρ)
  have hnn : ∀ ρ ∈ Icc ε s, 0 ≤ ∫ t in (u+ρ)..(v-ρ), f (ρ,t) := by
    intro ρ hρ
    apply intervalIntegral.integral_nonneg (by linarith [hρ.2])
    intro t ht
    exact hn _ (hline ρ hρ t ht)
  unfold cutoffBulk
  rw [locexE_ofReal_intervalIntegral hεs (locexE_moving_integral_continuous hm hf) hnn]
  apply setLIntegral_congr_fun measurableSet_Icc
  intro ρ hρ
  exact locexE_ofReal_intervalIntegral (by linarith [hρ.2]) (hcont ρ hρ)
    (fun t ht => hn _ (hline ρ hρ t ht))

end CriticalCollapse.LocexLean
