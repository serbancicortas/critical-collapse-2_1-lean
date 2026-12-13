module

public import CriticalCollapse.Proofs.O2Chain.ThetaSourceIntegral

@[expose] public section

namespace CriticalCollapse.O2Chain

open Set

private theorem thetaEndpointMonomial
    {a x y K k b p z : ℝ} (hx : 0 < x) (hx1 : x ≤ 1)
    (hy : 0 < y) (hy1 : y ≤ 1) (hK : 0 < K)
    (ha : K * y ^ k ≤ a) (hb : 0 ≤ b)
    (hp : -(9 : ℝ) ≤ p) (hz : 1 ≤ z - k * b) :
    x ^ p * y ^ z * a ^ (-b) ≤ K ^ (-b) * (y * x ^ (-(9 : ℝ))) := by
  have haPow := Real.rpow_le_rpow_of_nonpos
    (mul_pos hK (Real.rpow_pos_of_pos hy _)) ha (neg_nonpos.mpr hb)
  rw [Real.mul_rpow hK.le (Real.rpow_nonneg hy.le _), ← Real.rpow_mul hy.le] at haPow
  calc
    _ ≤ x ^ p * y ^ z * (K ^ (-b) * y ^ (k * -b)) :=
      mul_le_mul_of_nonneg_left haPow (by positivity)
    _ = K ^ (-b) * (y ^ (z - k * b) * x ^ p) := by
      rw [show z - k * b = z + k * -b by ring, Real.rpow_add hy]
      ring
    _ ≤ _ := by
      have hyPow : y ^ (z - k * b) ≤ y := by
        simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge hy hy1 hz
      have hxPow := Real.rpow_le_rpow_of_exponent_ge hx hx1 hp
      gcongr

/-- Graph node O2-D2 (BTHETA-RERUN §5): retain the single ingoing
logarithm in the ordinary part of the a-term bound. All three remaining
moment costs are absorbed into the spare outgoing power. -/
theorem o2D2_correctedThetaIntegral_log (N q θ K : ℝ)
    (hN : 4 ≤ N) (hq : (7 / 8 : ℝ) ≤ q) (hq1 : q ≤ 1)
    (hθ : 0 < θ) (hθ1 : θ ≤ 1 / 3) (hK : 0 < K) :
    ∃ C > 0, ∀ a x y B : ℝ, 0 < a → a ≤ x → x ≤ 1 → 0 < y → y ≤ 1 →
      K * y ^ (2 * N / (q + 2)) ≤ a → 0 ≤ B →
      ∀ f : ℝ → ℝ, ContinuousOn f (Icc a x) →
      (∀ s ∈ Icc a x,
        let X := x ^ (q + 2)
        let T := s ^ (q + 2)
        let Y := y ^ (2 * N - 1)
        |f s| ≤ B * (Real.sqrt (s / x) * ((T + Y) * T / ((X + Y) ^ 2 * s)) *
          (s ^ (-(2 : ℝ)) + s ^ (-(1 / 2 : ℝ)) * y ^ (-3 * N) * min 1 ((Y / T) ^ 2) +
            (if Y < T then T⁻¹ ^ 2 * a ^ (-(1 / 2 : ℝ)) * y ^ (N - 1) *
              (s ^ (q + 1) + s ^ (-(1 / 2 : ℝ)) * y ^ (N - 1)) else 0))) *
                (1 + Real.log (1 / s))) →
      (∫ s in a..x, |f s|) ≤
        C * B * (x ^ (-(2 : ℝ)) * (1 + Real.log (1 / x)) + y * x ^ (-(9 : ℝ))) := by
  let P := 1 / (q + 1 / 2) + 1 / (q + 1 / 2) ^ 2
  let Q := 1 / (q + 3 / 2) + 1 / (q + 3 / 2) ^ 2
  let J := 2 * θ⁻¹ ^ 2
  let C := 1 + P + J * K ^ (-θ) +
    2 * Q * θ⁻¹ * K ^ (-(1 / 2 : ℝ)) + J * K ^ (-(1 / 2 : ℝ) - θ)
  have hP : 0 ≤ P := by dsimp [P]; positivity
  have hQ : 0 ≤ Q := by dsimp [Q]; positivity
  have hJ : 0 ≤ J := by dsimp [J]; positivity
  refine ⟨C, by dsimp [C]; positivity, ?_⟩
  intro a x y B ha hax hx1 hy hy1 hEndpoint hB f hf hbound
  have hx : 0 < x := ha.trans_le hax
  let ell := 1 + Real.log (1 / x)
  have hell : 0 ≤ ell := by
    have h := Real.log_nonneg ((le_div_iff₀ hx).mpr (by simpa using hx1))
    dsimp [ell]
    linarith
  have hm := o2D2_correctedThetaMomentBound ha hax hx1 hy
    (by linarith : -(1 / 2 : ℝ) < q) hθ (by linarith) hB hf hbound
  have hxA : x ^ (-(1 / 2 : ℝ)) / x ^ (q + 2) * x ^ (q + 1 / 2) =
      x ^ (-(2 : ℝ)) := by
    rw [← Real.rpow_sub hx, ← Real.rpow_add hx]
    congr 1 <;> ring
  have hxB : x ^ (-(1 / 2 : ℝ)) / (x ^ (q + 2)) ^ 2 =
      x ^ (-(2 * q + 9 / 2)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hx.le, ← Real.rpow_sub hx]
    congr 1 <;> ring
  have hxC : x ^ (-(2 * q + 9 / 2)) * x ^ (q + 3 / 2) = x ^ (-q - 3) := by
    rw [← Real.rpow_add hx]
    congr 1 <;> ring
  have haD : a ^ (-(1 / 2 : ℝ)) * a ^ (-θ) = a ^ (-(1 / 2 : ℝ) - θ) := by
    rw [← Real.rpow_add ha]
    congr 1 <;> ring
  let M := x ^ (-(2 * q + 9 / 2))
  have hRaw : (∫ s in a..x, |f s|) ≤ B *
      (P * x ^ (-(2 : ℝ)) * ell + J * (M * y ^ (N - 2) * a ^ (-θ)) +
       2 * Q * (x ^ (-q - 3) * ell * y ^ (N - 1) * a ^ (-(1 / 2 : ℝ))) +
       J * (M * y ^ (2 * N - 2) * a ^ (-(1 / 2 : ℝ) - θ))) := by
    refine hm.trans (le_of_eq ?_)
    change B * _ = _
    congr 1
    calc
      _ = P * (x ^ (-(1 / 2 : ℝ)) / x ^ (q + 2) * x ^ (q + 1 / 2)) * ell +
          J * (x ^ (-(1 / 2 : ℝ)) / (x ^ (q + 2)) ^ 2 * y ^ (N - 2) * a ^ (-θ)) +
          2 * Q * ((x ^ (-(1 / 2 : ℝ)) / (x ^ (q + 2)) ^ 2 * x ^ (q + 3 / 2)) *
            ell * y ^ (N - 1) * a ^ (-(1 / 2 : ℝ))) +
          J * (x ^ (-(1 / 2 : ℝ)) / (x ^ (q + 2)) ^ 2 *
            y ^ (2 * N - 2) * (a ^ (-(1 / 2 : ℝ)) * a ^ (-θ))) := by
        dsimp [J, P, Q, ell]
        ring
      _ = _ := by rw [hxA, hxB, hxC, haD]
  have hMargins := o2D2_correctedThetaMargins hN hq hq1 hθ1
  have hBterm := thetaEndpointMonomial hx hx1 hy hy1 hK hEndpoint hθ.le
    (show -(9 : ℝ) ≤ -(2 * q + 9 / 2) by linarith [hMargins.2.2.2.1])
    (show 1 ≤ N - 2 - (2 * N / (q + 2)) * θ by
      convert hMargins.1 using 1 <;> ring)
  have hCterm := thetaEndpointMonomial hx hx1 hy hy1 hK hEndpoint
    (show (0 : ℝ) ≤ 1 / 2 by norm_num)
    (show -(9 : ℝ) ≤ -q - 3 - θ by linarith [hMargins.2.2.2.2])
    (show 1 ≤ N - 1 - (2 * N / (q + 2)) * (1 / 2) by
      convert hMargins.2.1 using 1 <;> ring)
  have hDterm := thetaEndpointMonomial hx hx1 hy hy1 hK hEndpoint
    (show 0 ≤ 1 / 2 + θ by positivity)
    (show -(9 : ℝ) ≤ -(2 * q + 9 / 2) by linarith [hMargins.2.2.2.1])
    (show 1 ≤ 2 * N - 2 - (2 * N / (q + 2)) * (1 / 2 + θ) by
      convert hMargins.2.2.1 using 1 <;> ring)
  have hxLog : x ^ (-q - 3) * ell ≤ θ⁻¹ * x ^ (-q - 3 - θ) := by
    have hh := mul_le_mul_of_nonneg_left
      (o2C2w_logLoss x θ hx hθ (by linarith)) (by positivity : 0 ≤ x ^ (-q - 3))
    rw [show -q - 3 - θ = (-q - 3) + -θ by ring, Real.rpow_add hx]
    convert hh using 1 <;> ring
  have hCterm' :
      x ^ (-q - 3) * ell * y ^ (N - 1) * a ^ (-(1 / 2 : ℝ)) ≤
        θ⁻¹ * K ^ (-(1 / 2 : ℝ)) * (y * x ^ (-(9 : ℝ))) := by
    calc
      _ ≤ θ⁻¹ * x ^ (-q - 3 - θ) * y ^ (N - 1) * a ^ (-(1 / 2 : ℝ)) := by gcongr
      _ ≤ _ := by
        linear_combination θ⁻¹ * hCterm
  have hDterm' : M * y ^ (2 * N - 2) * a ^ (-(1 / 2 : ℝ) - θ) ≤
      K ^ (-(1 / 2 : ℝ) - θ) * (y * x ^ (-(9 : ℝ))) := by
    convert hDterm using 1 <;> congr 1 <;> ring
  let tailC := J * K ^ (-θ) + 2 * Q * θ⁻¹ * K ^ (-(1 / 2 : ℝ)) +
    J * K ^ (-(1 / 2 : ℝ) - θ)
  have htail0 : 0 ≤ tailC := by dsimp [tailC]; positivity
  have hC₁ : P ≤ C := by dsimp [C, tailC] at *; linarith only [htail0]
  have hC₂ : tailC ≤ C := by dsimp [C, tailC]; linarith
  have hSum := add_le_add (add_le_add
    (le_refl (P * x ^ (-(2 : ℝ)) * ell)) (mul_le_mul_of_nonneg_left hBterm hJ))
    (add_le_add (mul_le_mul_of_nonneg_left hCterm' (by positivity : 0 ≤ 2 * Q))
      (mul_le_mul_of_nonneg_left hDterm' hJ))
  apply hRaw.trans
  rw [mul_comm C B, mul_assoc B C]
  apply mul_le_mul_of_nonneg_left _ hB
  calc
    _ ≤ P * (x ^ (-(2 : ℝ)) * ell) + tailC * (y * x ^ (-(9 : ℝ))) := by
      dsimp only [M, tailC] at *
      linarith only [hSum]
    _ ≤ C * (x ^ (-(2 : ℝ)) * ell) + C * (y * x ^ (-(9 : ℝ))) :=
      add_le_add (mul_le_mul_of_nonneg_right hC₁ (by positivity))
        (mul_le_mul_of_nonneg_right hC₂ (by positivity))
    _ = _ := by ring

end CriticalCollapse.O2Chain
