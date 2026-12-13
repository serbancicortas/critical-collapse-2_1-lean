module

public import CriticalCollapse.Proofs.O2Chain.ExponentMargins
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

@[expose] public section

namespace CriticalCollapse.O2Chain

open Set MeasureTheory Filter

/-- Graph node O2-MJ (RR-O2 §4.3, T3, and §4.4): the previously
spot-checked minimum exponent e3 is exactly alpha, for every integer n>=4.
In particular its uniform lower bound is 105/64, larger than 1.6. -/
theorem o2Mj_thirdEnergyExponent
    (n : ℕ) (hn : 4 ≤ n) (c : ℝ)
    (hc : c ^ 2 = 1 - 1 / (2 * (n : ℝ))) :
    min (c ^ 2 + 5 - c ^ 2 * (c ^ 2 + 1))
        ((2 - c ^ 2 * (c ^ 2 + 1)) * (2 * (n : ℝ) - 1) - c ^ 2) =
      c ^ 2 * (c ^ 2 + 1) ∧
      105 / 64 ≤ c ^ 2 * (c ^ 2 + 1) := by
  have hq := o2J2_positiveGap n hn c hc
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (lt_of_lt_of_le (by decide : 0 < 4) hn)
  have hβ : (2 - c ^ 2 * (c ^ 2 + 1)) * (2 * (n : ℝ)) = c ^ 2 + 2 := by
    rw [hc]
    field_simp
    <;> ring
  have heq : (2 - c ^ 2 * (c ^ 2 + 1)) * (2 * (n : ℝ) - 1) - c ^ 2 =
      c ^ 2 * (c ^ 2 + 1) := by
    calc
      _ = (2 - c ^ 2 * (c ^ 2 + 1)) * (2 * (n : ℝ)) -
          (2 - c ^ 2 * (c ^ 2 + 1)) - c ^ 2 := by ring
      _ = _ := by rw [hβ]; ring
  rw [heq]
  have hsq : (c ^ 2) ^ 2 ≤ 1 := by nlinarith [sq_nonneg c]
  have hlow : 105 / 64 ≤ c ^ 2 * (c ^ 2 + 1) := by
    have hm := mul_nonneg (by linarith [hq.1] : 0 ≤ c ^ 2 - 7 / 8)
      (by linarith [hq.1] : 0 ≤ c ^ 2 + 15 / 8)
    nlinarith only [hm]
  exact ⟨min_eq_right (by nlinarith [hq.2.1]), hlow⟩

/-- Graph node O2-MJ (RR-O2 §4.3, T3/T4): the third and mixed energy
terms have explicit powers `1+delta2/2-eta` and `1+delta2/2-2eta`.
Both retain the reviewed spare gain `(2-alpha)/4` above kappa-star. -/
theorem o2Mj_energyMargins
    (n : ℕ) (hn : 4 ≤ n) (c η : ℝ)
    (hc : c ^ 2 = 1 - 1 / (2 * (n : ℝ)))
    (hη : η ≤ (2 - c ^ 2 * (c ^ 2 + 1)) / 40) :
    let α := c ^ 2 * (c ^ 2 + 1)
    let β := 2 - α
    let δ2 := (5 * (n : ℝ) - 1) / (4 * (n : ℝ) ^ 2)
    0 < δ2 ∧
      (δ2 - 2 * η + β + α) / 2 = 1 + δ2 / 2 - η ∧
      ((α + c ^ 2 - 1 - 2 * η) + (δ2 - 2 * η + β + 1 - c ^ 2)) / 2 =
        1 + δ2 / 2 - 2 * η ∧
      β / 2 + β / 4 ≤ 1 + δ2 / 2 - η ∧
      β / 2 + β / 4 ≤ 1 + δ2 / 2 - 2 * η := by
  intro α β δ2
  have hnR : (4 : ℝ) ≤ n := by exact_mod_cast hn
  have hδ : 0 < δ2 := by
    dsimp [δ2]
    exact div_pos (by linarith only [hnR]) (mul_pos (by norm_num) (sq_pos_of_pos (by linarith only [hnR])))
  have hα := (o2Mj_thirdEnergyExponent n hn c hc).2
  have hβ : β ≤ 23 / 64 := by dsimp [β, α]; linarith only [hα]
  refine ⟨hδ, ?_, ?_, ?_, ?_⟩
  · dsimp [β]; ring
  · dsimp [β]; ring
  · change η ≤ β / 40 at hη
    linarith only [hβ, hη, hδ]
  · change η ≤ β / 40 at hη
    linarith only [hβ, hη, hδ]

/-- Graph node O2-MJ (RR-O2 §4.3, T4): weighted Cauchy--Schwarz for
the genuine mixed-energy integrand. The two L2 functions are precisely
the B1 factor `f/sqrt(w)` and the B2 factor `sqrt(w)*g`; their energies
are written directly with the source weights. -/
theorem o2Mj_mixedEnergy
    {ι : Type*} [MeasurableSpace ι] {μ : Measure ι} {f g w : ι → ℝ}
    (hw : ∀ᵐ t ∂μ, 0 < w t)
    (hf : MemLp (fun t => f t / Real.sqrt (w t)) 2 μ)
    (hg : MemLp (fun t => Real.sqrt (w t) * g t) 2 μ) :
    (∫ t, |f t * g t| ∂μ) ≤
      Real.sqrt (∫ t, f t ^ 2 / w t ∂μ) * Real.sqrt (∫ t, w t * g t ^ 2 ∂μ) := by
  have hcs := integral_mul_norm_le_Lp_mul_Lq (p := 2) (q := 2)
    (by norm_num [Real.holderConjugate_iff]) (by simpa using hf) (by simpa using hg)
  have hprod : (∫ t, ‖f t / Real.sqrt (w t)‖ * ‖Real.sqrt (w t) * g t‖ ∂μ) =
      ∫ t, |f t * g t| ∂μ := by
    apply integral_congr_ae
    filter_upwards [hw] with t ht
    rw [Real.norm_eq_abs, Real.norm_eq_abs, ← abs_mul]
    congr 1
    field_simp [(Real.sqrt_pos.mpr ht).ne']
  have hfint : (∫ t, ‖f t / Real.sqrt (w t)‖ ^ (2 : ℝ) ∂μ) =
      ∫ t, f t ^ 2 / w t ∂μ := by
    apply integral_congr_ae
    filter_upwards [hw] with t ht
    rw [Real.rpow_two, Real.norm_eq_abs, sq_abs, div_pow, Real.sq_sqrt ht.le]
  have hgint : (∫ t, ‖Real.sqrt (w t) * g t‖ ^ (2 : ℝ) ∂μ) =
      ∫ t, w t * g t ^ 2 ∂μ := by
    apply integral_congr_ae
    filter_upwards [hw] with t ht
    rw [Real.rpow_two, Real.norm_eq_abs, sq_abs, mul_pow, Real.sq_sqrt ht.le]
  rw [hprod, hfint, hgint] at hcs
  simpa only [Real.sqrt_eq_rpow, one_div] using hcs

end CriticalCollapse.O2Chain
