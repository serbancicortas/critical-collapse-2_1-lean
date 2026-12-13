module

public import CriticalCollapse.Proofs.RiiOwnerB.PowerIntegrals

@[expose] public section

namespace CriticalCollapse.RiiOwnerB

open Set MeasureTheory

/-- Graph node RII-DUPHI (RII-MAIN-GAPS §5.3(b), equation (5.2)):
the A1 error energy and approximate outgoing scalar bound give the exact
finite-slice energy bound for the actual scalar. -/
theorem scalar_slice_energy {a b X N C E : ℝ} {f g : ℝ → ℝ}
    (hab : a ≤ b) (hb : b < 0) (hX : 0 < X) (hN : 1 < N) (hC : 0 ≤ C)
    (hf : ContinuousOn f (Icc a b)) (hg : ContinuousOn g (Icc a b))
    (herror : (∫ t in a..b, (f t - g t) ^ 2) ≤ E)
    (happrox : ∀ t ∈ Icc a b, |g t| ≤ C * X ^ (-(1 / 2) : ℝ) * |t| ^ (N - 1)) :
    (∫ t in a..b, f t ^ 2) ≤ 2 * E +
      2 * C ^ 2 * X ^ (-1 : ℝ) * (|a| ^ (2 * N - 1) / (2 * N - 1)) := by
  have hpow : ContinuousOn (fun t : ℝ => (-t) ^ (2 * N - 2)) (Icc a b) :=
    continuous_neg.continuousOn.rpow_const (fun t ht => Or.inl (by linarith [ht.2]))
  have i₁ := ((hf.sub hg).pow 2).intervalIntegrable_of_Icc (μ := volume) hab
  have i₂ := (hpow.intervalIntegrable_of_Icc (μ := volume) hab).const_mul
    (2 * C ^ 2 * X ^ (-1 : ℝ))
  have H := intervalIntegral.integral_mono_on hab
    ((hf.pow 2).intervalIntegrable_of_Icc hab) ((i₁.const_mul 2).add i₂) (by
      intro t ht
      have ht0 : t < 0 := ht.2.trans_lt hb
      have htpos : 0 < |t| := abs_pos.mpr ht0.ne
      have Hsq := (sq_le_sq₀ (abs_nonneg _) (by positivity)).2 (happrox t ht)
      have he : (C * X ^ (-(1 / 2) : ℝ) * |t| ^ (N - 1)) ^ 2 =
          C ^ 2 * X ^ (-1 : ℝ) * (-t) ^ (2 * N - 2) := by
        rw [mul_pow, mul_pow, pow_two (X ^ (-(1 / 2) : ℝ)), pow_two (|t| ^ (N - 1)),
          ← Real.rpow_add hX, ← Real.rpow_add htpos]
        norm_num only
        rw [abs_of_neg ht0]
        congr 2
        ring
      rw [sq_abs, he] at Hsq
      change f t ^ 2 ≤ 2 * (f t - g t) ^ 2 + 2 * C ^ 2 * X ^ (-1 : ℝ) * (-t) ^ (2 * N - 2)
      nlinarith [sq_nonneg (f t - 2 * g t)])
  rw [intervalIntegral.integral_add (i₁.const_mul 2) i₂,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at H
  have Hp := power_segment_upper (s := 2 * N - 2) hab hb (by linarith)
  have Hp' : (∫ t in a..b, (-t) ^ (2 * N - 2)) ≤ |a| ^ (2 * N - 1) / (2 * N - 1) := by
    simpa only [show 2 * N - 2 + 1 = 2 * N - 1 by ring] using Hp
  exact H.trans (add_le_add (mul_le_mul_of_nonneg_left herror (by norm_num))
    (mul_le_mul_of_nonneg_left Hp' (by positivity)))

end CriticalCollapse.RiiOwnerB
