module

public import CriticalCollapse.Proofs.DoubleNull.Calculus

@[expose] public section

namespace CriticalCollapse.O2Chain

open Set MeasureTheory

/-- Graph node O2-D2, transport helper (RR-O2 §8.2): the exact primitive of
`P₂` is `log r / 2 + 2 log ∂v r`, using within-interval derivatives. -/
theorem o2D2_logPrimitive {r d : ℝ → ℝ} {S : Set ℝ} {u ρ Λ γ : ℝ}
    (hr : HasDerivWithinAt r ρ S u)
    (hd : HasDerivWithinAt d ((Λ / 2) * γ * r u * d u) S u)
    (hrpos : 0 < r u) (hdpos : 0 < d u) :
    HasDerivWithinAt (fun t => Real.log (r t) / 2 + 2 * Real.log (d t))
      (ρ / (2 * r u) + Λ * γ * r u) S u := by
  convert ((hr.log hrpos.ne').div_const 2).add ((hd.log hdpos.ne').const_mul 2) using 1
  field_simp

/-- Graph node O2-D2, exact propagator helper (RR-O2 §8.2): integrating
the logarithmic primitive identifies the exponential kernel with the radius
square-root ratio times the square of the outgoing-radius-derivative ratio. -/
theorem o2D2_propagator
    {a b Λ : ℝ} (hab : a ≤ b) {r d ρ γ : ℝ → ℝ}
    (hr : ∀ t ∈ Icc a b, HasDerivWithinAt r (ρ t) (Icc a b) t)
    (hd : ∀ t ∈ Icc a b,
      HasDerivWithinAt d ((Λ / 2) * γ t * r t * d t) (Icc a b) t)
    (hrpos : ∀ t ∈ Icc a b, 0 < r t) (hdpos : ∀ t ∈ Icc a b, 0 < d t)
    (hint : IntervalIntegrable (fun t => ρ t / (2 * r t) + Λ * γ t * r t) volume a b) :
    Real.exp (∫ t in a..b, ρ t / (2 * r t) + Λ * γ t * r t) =
      Real.sqrt (r b / r a) * (d b / d a) ^ 2 := by
  have ha : a ∈ Icc a b := ⟨le_rfl, hab⟩
  have hb : b ∈ Icc a b := ⟨hab, le_rfl⟩
  have hp := fun t ht => o2D2_logPrimitive (hr t ht) (hd t ht) (hrpos t ht) (hdpos t ht)
  have hInt := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab
    (fun t ht => (hp t ht).continuousWithinAt)
    (fun t ht => (hp t (Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2)) hint
  have hrdiv : 0 < r b / r a := div_pos (hrpos b hb) (hrpos a ha)
  have hddiv : 0 < d b / d a := div_pos (hdpos b hb) (hdpos a ha)
  have hK : 0 < Real.sqrt (r b / r a) * (d b / d a) ^ 2 := by positivity
  rw [← Real.exp_log hK]
  congr 1
  rw [Real.log_mul (Real.sqrt_pos.mpr hrdiv).ne' (pow_pos hddiv 2).ne',
    Real.log_sqrt hrdiv.le, Real.log_pow,
    Real.log_div (hrpos b hb).ne' (hrpos a ha).ne',
    Real.log_div (hdpos b hb).ne' (hdpos a ha).ne']
  norm_num only [Nat.cast_ofNat]
  linarith

/-- Graph node O2-D2, order helper (RR-O2 §8.2): along increasing `u`,
both positive radius functions decrease, so the exact kernel is at most one. -/
theorem o2D2_propagator_le_one (r₀ r₁ d₀ d₁ : ℝ)
    (hr0 : 0 < r₀) (_hr1 : 0 ≤ r₁) (hr : r₁ ≤ r₀)
    (hd0 : 0 < d₀) (hd1 : 0 ≤ d₁) (hd : d₁ ≤ d₀) :
    0 ≤ Real.sqrt (r₁ / r₀) * (d₁ / d₀) ^ 2 ∧
      Real.sqrt (r₁ / r₀) * (d₁ / d₀) ^ 2 ≤ 1 := by
  have hrdiv : r₁ / r₀ ≤ 1 := (div_le_one hr0).mpr hr
  have hddiv : d₁ / d₀ ≤ 1 := (div_le_one hd0).mpr hd
  have hddiv0 : 0 ≤ d₁ / d₀ := div_nonneg hd1 hd0.le
  have hdsq : (d₁ / d₀) ^ 2 ≤ 1 := by nlinarith
  refine ⟨by positivity, ?_⟩
  calc
    _ ≤ 1 * 1 := mul_le_mul (Real.sqrt_le_one.mpr hrdiv) hdsq (sq_nonneg _) (by norm_num)
    _ = 1 := by ring

/-- Graph node O2-D2, Duhamel helper (RR-O2 §8.2): the terminal-value
transport at fixed `V` has the minus sign on its source integral. -/
theorem o2D2_duhamel
    {a b : ℝ} (hab : a ≤ b) {Θ H P source : ℝ → ℝ}
    (hΘ : ∀ t ∈ Icc a b,
      HasDerivWithinAt Θ (-P t * Θ t + source t) (Icc a b) t)
    (hH : ∀ t ∈ Icc a b, HasDerivWithinAt H (P t) (Icc a b) t)
    (hsource : ContinuousOn source (Icc a b)) :
    Θ a = Real.exp (H b - H a) * Θ b -
      ∫ t in a..b, Real.exp (H t - H a) * source t := by
  have hcH : ContinuousOn H (Icc a b) := fun t ht => (hH t ht).continuousWithinAt
  have heH : ContinuousOn (fun t => Real.exp (H t)) (Icc a b) :=
    Real.continuous_exp.comp_continuousOn hcH
  have hderiv : ∀ t ∈ Icc a b, HasDerivWithinAt
      (fun t => Real.exp (H t) * Θ t) (Real.exp (H t) * source t) (Icc a b) t := by
    intro t ht
    convert (hH t ht).exp.mul (hΘ t ht) using 1 <;> ring
  have hint : IntervalIntegrable (fun t => Real.exp (H t) * source t) volume a b :=
    (heH.mul hsource).intervalIntegrable_of_Icc hab
  have hInt := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab
    (fun t ht => (hderiv t ht).continuousWithinAt)
    (fun t ht => (hderiv t (Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2)) hint
  have hfactor : (∫ t in a..b, Real.exp (H t - H a) * source t) =
      Real.exp (-H a) * (∫ t in a..b, Real.exp (H t) * source t) := by
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro t _
    dsimp only
    rw [sub_eq_add_neg, Real.exp_add]
    ring
  rw [hfactor, hInt, show Real.exp (H b - H a) = Real.exp (H b) * Real.exp (-H a) by
    rw [sub_eq_add_neg, Real.exp_add]]
  have hexp : Real.exp (H a) * Real.exp (-H a) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  calc
    Θ a = Θ a * (Real.exp (H a) * Real.exp (-H a)) := by rw [hexp, mul_one]
    _ = _ := by ring

/-- Graph node O2-D2, exponent helper (RR-O2 §8.3(i)): before the explicit
small loss, the boundary exponent is exactly `n-1`. This proves the source's
numerical checks uniformly for all `n ≥ 4`, rather than only at sample values. -/
theorem o2D2_boundaryExponent (N : ℝ) (hN : 4 ≤ N) :
    let q := 1 - 1 / (2 * N)
    let β := 2 - q * (q + 1)
    0 < β ∧ 4 * N - 2 - (q ^ 2 + 5 * q / 2 + 1) / β = N - 1 := by
  have hN0 : 0 < N := by linarith
  have hq0 : 0 < 1 - 1 / (2 * N) := by
    have hh : 1 / (2 * N) < 1 := (div_lt_one (by positivity)).mpr (by linarith)
    linarith
  have hq1 : 1 - 1 / (2 * N) < 1 := by
    have : 0 < 1 / (2 * N) := by positivity
    linarith
  dsimp only
  have hβ : 0 < 2 - (1 - 1 / (2 * N)) * (1 - 1 / (2 * N) + 1) := by
    nlinarith [mul_pos (by linarith : 0 < 1 - (1 - 1 / (2 * N)))
      (by linarith : 0 < (1 - 1 / (2 * N)) + 2)]
  refine ⟨hβ, ?_⟩
  have hnum : (1 - 1 / (2 * N)) ^ 2 + 5 * (1 - 1 / (2 * N)) / 2 + 1 =
      (3 * N - 1) * (2 - (1 - 1 / (2 * N)) * (1 - 1 / (2 * N) + 1)) := by
    field_simp
    <;> ring
  rw [hnum, mul_div_cancel_right₀ _ hβ.ne']
  ring

/-- Graph node O2-D2, exponent helper (RR-O2 §8.3(i)): shrinking the allowed
loss to at most one tenth of `2-α` gives `eV ≥ 2.9` uniformly for `n ≥ 4`. -/
theorem o2D2_boundaryExponent_margin (N loss : ℝ) (hN : 4 ≤ N)
    (hloss : loss ≤ (2 - (1 - 1 / (2 * N)) * ((1 - 1 / (2 * N)) + 1)) / 10) :
    let q := 1 - 1 / (2 * N)
    let β := 2 - q * (q + 1)
    29 / 10 ≤ 4 * N - 2 - (q ^ 2 + 5 * q / 2 + 1 + loss) / β := by
  obtain ⟨hβ, hid⟩ := o2D2_boundaryExponent N hN
  dsimp only at hβ hid ⊢
  have hdiv : loss / (2 - (1 - 1 / (2 * N)) * (1 - 1 / (2 * N) + 1)) ≤ 1 / 10 :=
    (div_le_iff₀ hβ).mpr (by linarith)
  rw [add_div]
  linarith

end CriticalCollapse.O2Chain
