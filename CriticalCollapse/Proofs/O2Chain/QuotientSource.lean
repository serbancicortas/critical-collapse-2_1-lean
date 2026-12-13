module

public import CriticalCollapse.Proofs.O2Chain.BondiTransport

@[expose] public section

namespace CriticalCollapse.O2Chain

open Set

/-- Graph node O2-D2 (RR-63D-64C1 §3.2): expand the actual S2 source
into its inverse-radius, linear-scalar, and cubic-scalar terms. This is
algebraic and also respects Lean's total division at radius zero. -/
theorem o2D2_sourceExpanded (Λ : ℝ) (D : Set (ℝ × ℝ))
    (Ω2 r φ : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    bondiSecondSource Λ D Ω2 r φ p =
      (3 / 4 : ℝ) * (partialU D r p * bondiRadial D r φ p + partialU D φ p) / r p ^ 2 -
        (3 * Λ / 4) * Model2.renormLapse D Ω2 r p * bondiRadial D r φ p -
        (Λ / 2) * Model2.renormLapse D Ω2 r p * r p ^ 2 * (bondiRadial D r φ p) ^ 3 := by
  dsimp only [bondiSecondSource]
  simp only [div_eq_mul_inv, mul_inv_rev]
  norm_num
  ring

/-- Graph node O2-D2 (RR-63D-64C1 §3.2): the complete exact T_A,
T_B, T_C decomposition for the actual sources. All background and epsilon
derivatives retain their own fixed domains. The genuine cubic scaling
error -epsilon(2-epsilon)(1-epsilon) gamma r^2 theta^3 is retained. -/
theorem o2D2_quotientSourceDecomposition (Λ ε : ℝ) (D De : Set (ℝ × ℝ))
    (Ω2 r φ Ω2e re φe : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    let γ := Model2.renormLapse D Ω2 r p
    let γe := Model2.renormLapse De Ω2e re p
    let θ := bondiRadial D r φ p
    let θe := bondiRadial De re φe p
    let δθ := θe - (1 - ε) * θ
    let Q := partialU De φe p - (1 - ε) * partialU D φ p
    let nu := partialU D r p * θ + partialU D φ p
    let δnu := partialU De re p * δθ +
      (1 - ε) * θ * (partialU De re p - partialU D r p) + Q
    bondiSecondSource Λ De Ω2e re φe p - (1 - ε) * bondiSecondSource Λ D Ω2 r φ p =
      (3 / 4 : ℝ) * (δnu / re p ^ 2 + (1 - ε) * nu * ((re p ^ 2)⁻¹ - (r p ^ 2)⁻¹)) -
      (3 * Λ / 4) * (γe * δθ + (1 - ε) * θ * (γe - γ)) -
      (Λ / 2) * (γe * re p ^ 2 * (θe ^ 3 - (1 - ε) ^ 3 * θ ^ 3) +
        (1 - ε) ^ 3 * θ ^ 3 * (γe * re p ^ 2 - γ * r p ^ 2) -
        ε * (2 - ε) * (1 - ε) * γ * r p ^ 2 * θ ^ 3) := by
  dsimp only
  rw [o2D2_sourceExpanded, o2D2_sourceExpanded]
  simp only [div_eq_mul_inv]
  ring

/-- Graph node O2-D2 (RR-63D-64C1 §3.5): factoring the cubic
difference costs 3 B^2 under the two source amplitude bounds. -/
theorem o2D2_cubicDifference {a b B : ℝ} (hB : 0 ≤ B)
    (ha : |a| ≤ B) (hb : |b| ≤ B) :
    |a ^ 3 - b ^ 3| ≤ 3 * B ^ 2 * |a - b| := by
  have hfactor : a ^ 3 - b ^ 3 = (a - b) * (a ^ 2 + a * b + b ^ 2) := by ring
  have hsum : |a ^ 2 + a * b + b ^ 2| ≤ 3 * B ^ 2 := by
    calc
      _ ≤ |a ^ 2| + |a * b| + |b ^ 2| :=
        (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
      _ = |a| ^ 2 + |a| * |b| + |b| ^ 2 := by rw [abs_pow, abs_pow, abs_mul]
      _ ≤ B ^ 2 + B * B + B ^ 2 := by gcongr
      _ = _ := by ring
  rw [hfactor, abs_mul]
  calc
    _ ≤ |a - b| * (3 * B ^ 2) := mul_le_mul_of_nonneg_left hsum (abs_nonneg _)
    _ = _ := by ring

/-- Graph node O2-D2 (RR-63D-64C1 §3.2, §3.5): scaling the scalar
by 1-epsilon leaves a genuine O(epsilon) cubic error. Its bound is proved
explicitly, so the cubic term cannot be treated as a linear difference. -/
theorem o2D2_cubicScalingDefect {ε θ θe B : ℝ}
    (hε : 0 ≤ ε) (hε1 : ε ≤ 1) (hB : 0 ≤ B)
    (hθ : |θ| ≤ B) (hθe : |θe| ≤ B) :
    |θe ^ 3 - (1 - ε) * θ ^ 3| ≤
      3 * B ^ 2 * |θe - (1 - ε) * θ| + 2 * ε * B ^ 3 := by
  have hh : |1 - ε| ≤ 1 := by rw [abs_of_nonneg (by linarith)]; linarith
  have hθscaled : |(1 - ε) * θ| ≤ B := by
    rw [abs_mul]
    exact (mul_le_mul_of_nonneg_right hh (abs_nonneg θ)).trans (by simpa using hθ)
  have hdiff := o2D2_cubicDifference hB hθe hθscaled
  have h1ε : 0 ≤ 1 - ε := by linarith
  have h2ε : 0 ≤ 2 - ε := by linarith
  have hcoeff : |ε * (2 - ε) * (1 - ε)| ≤ 2 * ε := by
    rw [abs_of_nonneg (by positivity)]
    have h1 : (2 - ε) * (1 - ε) ≤ 2 := by nlinarith
    nlinarith
  have herror : |ε * (2 - ε) * (1 - ε) * θ ^ 3| ≤ 2 * ε * B ^ 3 := by
    rw [abs_mul, abs_pow]
    exact mul_le_mul hcoeff (by gcongr) (by positivity) (by positivity)
  have hid : θe ^ 3 - (1 - ε) * θ ^ 3 =
      (θe ^ 3 - ((1 - ε) * θ) ^ 3) - ε * (2 - ε) * (1 - ε) * θ ^ 3 := by ring
  rw [hid]
  exact (abs_sub _ _).trans (add_le_add hdiff herror)

end CriticalCollapse.O2Chain
