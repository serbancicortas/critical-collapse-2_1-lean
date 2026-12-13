module

public import CriticalCollapse.Proofs.O2Chain.BondiTransport

@[expose] public section

namespace CriticalCollapse.O2Chain

/-- Graph node O2-D2 (RR-O2 §8.3): compare the actual propagator to
the weight used in the source integrals. The radius comparison and
outgoing derivative ratio contribute independently. -/
theorem o2D2_kernelComparison
    {D : Set (ℝ × ℝ)} {r : ℝ × ℝ → ℝ} {u t v L H G X T Y : ℝ}
    (hL : 0 < L) (hH : 0 ≤ H) (hu : u < 0)
    (hr : L * |u| ≤ r (u, v)) (hrt : r (t, v) ≤ H * |t|)
    (hd : 0 ≤ partialV D r (t, v) / partialV D r (u, v))
    (hdu : partialV D r (t, v) / partialV D r (u, v) ≤ G * ((T + Y) / (X + Y))) :
    Real.sqrt (r (t, v) / r (u, v)) *
        (partialV D r (t, v) / partialV D r (u, v)) ^ 2 ≤
      (Real.sqrt (H / L) * G ^ 2) *
        (Real.sqrt (|t| / |u|) * ((T + Y) / (X + Y)) ^ 2) := by
  have hu0 : 0 < |u| := abs_pos.mpr hu.ne
  have hden : 0 < L * |u| := mul_pos hL hu0
  have hratio : r (t, v) / r (u, v) ≤ H / L * (|t| / |u|) := by
    calc
      _ ≤ H * |t| / r (u, v) := div_le_div_of_nonneg_right hrt (hden.trans_le hr).le
      _ ≤ H * |t| / (L * |u|) := div_le_div_of_nonneg_left (by positivity) hden hr
      _ = _ := by rw [div_mul_div_comm]
  calc
    _ ≤ Real.sqrt (H / L * (|t| / |u|)) * (G * ((T + Y) / (X + Y))) ^ 2 :=
      mul_le_mul (Real.sqrt_le_sqrt hratio) (pow_le_pow_left₀ hd hdu 2)
        (sq_nonneg _) (Real.sqrt_nonneg _)
    _ = _ := by
      rw [Real.sqrt_mul (div_nonneg hH hL.le), mul_pow]
      ring

/-- Graph node O2-D2 (RR-O2 §8.3(ii)–(iii)): the exact relative
lapse contribution to the transport coefficient and the two radius
corrections use the original within-domain derivatives. -/
theorem o2D2_coefficientSplit
    {D De : Set (ℝ × ℝ)} {Ω2 r Ω2e re : ℝ × ℝ → ℝ} {Λ : ℝ}
    {p : ℝ × ℝ} (hγ : Model2.renormLapse D Ω2 r p ≠ 0) :
    let γ := Model2.renormLapse D Ω2 r p
    let γe := Model2.renormLapse De Ω2e re p
    let a := γe / γ - 1
    bondiSecondCoefficient Λ De Ω2e re p - bondiSecondCoefficient Λ D Ω2 r p =
      (partialU De re p / (2 * re p) - partialU D r p / (2 * r p)) +
        Λ * γ * r p * a + Λ * γe * (re p - r p) := by
  intro γ γe a
  have ha : γ * a = γe - γ := by
    dsimp [a]
    field_simp [show γ ≠ 0 from hγ]
  unfold bondiSecondCoefficient
  change _ + Λ * γe * re p - (_ + Λ * γ * r p) =
    _ + Λ * γ * r p * a + Λ * γe * (re p - r p)
  rw [show Λ * γ * r p * a = Λ * r p * (γ * a) by ring, ha]
  ring

end CriticalCollapse.O2Chain
