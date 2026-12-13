module

public import CriticalCollapse.Proofs.O2Chain.Concentration
public import CriticalCollapse.Proofs.O2Chain.WeakBounds

@[expose] public section

namespace CriticalCollapse.O2Chain

open Set MeasureTheory

/-- Graph node O2-D2 (BTHETA-RERUN §0, W-all): the source damping
majorant is at most T/(X s), uniformly in both saturated regimes. -/
theorem o2D2_dampingWeight_all {X Y T s : ℝ}
    (hX : 0 < X) (hY : 0 ≤ Y) (hT : 0 ≤ T) (hTX : T ≤ X) (hs : 0 < s) :
    (T + Y) * T / ((X + Y) ^ 2 * s) ≤ T / (X * s) := by
  have hXY : 0 < X + Y := by linarith
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  have h1 := mul_le_mul_of_nonneg_left hTX hX.le
  have h2 : X * (T + Y) ≤ (X + Y) ^ 2 := by nlinarith [sq_nonneg Y]
  nlinarith [mul_nonneg (show 0 ≤ (X + Y) ^ 2 - X * (T + Y) by linarith)
    (mul_nonneg hT hs.le)]

/-- Graph node O2-D2 (BTHETA-RERUN §§2–3): the corrected BTheta-prime
minimum cancels the damping numerator globally. This single bound covers
both the saturated and non-saturated middle terms. -/
theorem o2D2_dampingWeight_min {T Y : ℝ} (hT : 0 < T) (hY : 0 ≤ Y) :
    (T + Y) * T * min 1 ((Y / T) ^ 2) ≤ 2 * Y ^ 2 := by
  by_cases hTY : T ≤ Y
  · calc
      _ ≤ (T + Y) * T * 1 := by gcongr; exact min_le_left _ _
      _ ≤ 2 * Y ^ 2 := by nlinarith [sq_nonneg (Y - T)]
  · have hYT : Y ≤ T := (not_le.mp hTY).le
    calc
      _ ≤ (T + Y) * T * (Y / T) ^ 2 := by gcongr; exact min_le_right _ _
      _ = ((T + Y) / T) * Y ^ 2 := by field_simp <;> ring
      _ ≤ 2 * Y ^ 2 := by
        apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
        exact (div_le_iff₀ hT).mpr (by linarith)

/-- Graph node O2-D2 (BTHETA-RERUN §4): on the support of the
Region-II remainder, its inverse-square T factor cancels the damping
numerator. The estimate includes the threshold point via the source's
strict indicator convention. -/
theorem o2D2_dampingWeight_remainder {T Y : ℝ} (hT : 0 < T) :
    (T + Y) * T * (if Y < T then T⁻¹ ^ 2 else 0) ≤ 2 := by
  split_ifs with h
  · have hid : (T + Y) * T * T⁻¹ ^ 2 = (T + Y) / T := by field_simp
    rw [hid]
    exact (div_le_iff₀ hT).mpr (by linarith)
  · simp

/-- Graph node O2-D2 (BTHETA-RERUN §§1,4): a positive logarithmic
moment is controlled at the upper endpoint with an explicit coefficient.
Both endpoints remain free; no terminal-interval ratio is assumed. -/
theorem o2D2_positiveLogMoment {a x p : ℝ}
    (ha : 0 < a) (hax : a ≤ x) (hx : x ≤ 1) (hp : -1 < p) :
    (∫ s in a..x, s ^ p * (1 + Real.log (1 / s))) ≤
      (1 / (p + 1) + 1 / (p + 1) ^ 2) *
        x ^ (p + 1) * (1 + Real.log (1 / x)) := by
  have hx0 : 0 < x := ha.trans_le hax
  have hp0 : 0 < p + 1 := by linarith
  have hP : ContinuousOn (fun s : ℝ => s ^ p) (Icc a x) :=
    continuousOn_id.rpow_const (fun s hs => Or.inl (ha.trans_le hs.1).ne')
  have hL : ContinuousOn (fun s : ℝ => Real.log x - Real.log s) (Icc a x) :=
    continuousOn_const.sub (continuousOn_id.log (fun s hs => (ha.trans_le hs.1).ne'))
  have hI := hP.intervalIntegrable_of_Icc (μ := volume) hax
  have hM : IntervalIntegrable (fun s => s ^ p * (Real.log x - Real.log s)) volume a x :=
    (hP.mul hL).intervalIntegrable_of_Icc hax
  have hell : 1 ≤ 1 + Real.log (1 / x) := by
    have := Real.log_nonneg ((le_div_iff₀ hx0).mpr (by simpa using hx))
    linarith
  have hpow : (∫ s in a..x, s ^ p) ≤ x ^ (p + 1) / (p + 1) := by
    rw [integral_rpow (Or.inl hp)]
    apply div_le_div_of_nonneg_right _ hp0.le
    exact sub_le_self _ (Real.rpow_nonneg ha.le _)
  have hsplit : (∫ s in a..x, s ^ p * (1 + Real.log (1 / s))) =
      (1 + Real.log (1 / x)) * (∫ s in a..x, s ^ p) +
        (∫ s in a..x, s ^ p * (Real.log x - Real.log s)) := by
    rw [← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_add (hI.const_mul _) hM]
    apply intervalIntegral.integral_congr
    intro s _
    dsimp only
    rw [one_div, Real.log_inv, one_div, Real.log_inv]
    ring
  rw [hsplit]
  calc
    _ ≤ (1 + Real.log (1 / x)) * (x ^ (p + 1) / (p + 1)) +
        (x ^ (p + 1) / (p + 1)) / (p + 1) :=
      add_le_add (mul_le_mul_of_nonneg_left hpow (by linarith))
        ((o2M2_powerLogMoment_le ha hax hp).trans
          (div_le_div_of_nonneg_right hpow hp0.le))
    _ ≤ (1 + Real.log (1 / x)) * (x ^ (p + 1) / (p + 1)) +
        ((x ^ (p + 1) / (p + 1)) / (p + 1)) * (1 + Real.log (1 / x)) := by
      exact add_le_add le_rfl (le_mul_of_one_le_right
        (show 0 ≤ (x ^ (p + 1) / (p + 1)) / (p + 1) by positivity) hell)
    _ = _ := by field_simp <;> ring

/-- Graph node O2-D2 (BTHETA-RERUN §§3–4): the scale-invariant
logarithmic moment costs at most theta^-2 a^-theta. This is the local
logarithm later paid for by the strict V-power margin. -/
theorem o2D2_inverseLogMoment {a x θ : ℝ}
    (ha : 0 < a) (hax : a ≤ x) (hθ : 0 < θ) (hθ1 : θ ≤ 1) :
    (∫ s in a..x, s⁻¹ * (1 + Real.log (1 / s))) ≤ θ⁻¹ ^ 2 * a ^ (-θ) := by
  have hP : ContinuousOn (fun s : ℝ => s ^ (-1 - θ)) (Icc a x) :=
    continuousOn_id.rpow_const (fun s hs => Or.inl (ha.trans_le hs.1).ne')
  have hF : ContinuousOn (fun s : ℝ => s⁻¹ * (1 + Real.log (1 / s))) (Icc a x) :=
    (continuousOn_id.inv₀ (fun s hs => (ha.trans_le hs.1).ne')).mul
      (continuousOn_const.add ((continuousOn_const.div continuousOn_id
        (fun s hs => (ha.trans_le hs.1).ne')).log
        (fun s hs => (one_div_pos.mpr (ha.trans_le hs.1)).ne')))
  calc
    _ ≤ ∫ s in a..x, θ⁻¹ * s ^ (-1 - θ) := by
      apply intervalIntegral.integral_mono_on hax (hF.intervalIntegrable_of_Icc hax)
        ((hP.const_mul _).intervalIntegrable_of_Icc hax)
      intro s hs
      have hs0 := ha.trans_le hs.1
      have hl := o2C2w_logLoss s θ hs0 hθ hθ1
      have h := mul_le_mul_of_nonneg_left hl (inv_nonneg.mpr hs0.le)
      rw [show -1 - θ = (-1 : ℝ) + -θ by ring, Real.rpow_add hs0, Real.rpow_neg_one]
      simpa only [one_div, mul_assoc, mul_left_comm] using h
    _ = θ⁻¹ * ((x ^ (-θ) - a ^ (-θ)) / (-θ)) := by
      rw [intervalIntegral.integral_const_mul,
        integral_rpow (Or.inr ⟨by linarith, by rw [uIcc_of_le hax]; exact fun h => (not_le.mpr ha) h.1⟩)]
      rw [show -1 - θ + 1 = -θ by ring]
    _ ≤ θ⁻¹ ^ 2 * a ^ (-θ) := by
      have h0 : 0 ≤ x ^ (-θ) := Real.rpow_nonneg (ha.trans_le hax).le _
      have heq : θ⁻¹ * ((x ^ (-θ) - a ^ (-θ)) / (-θ)) =
          θ⁻¹ ^ 2 * (a ^ (-θ) - x ^ (-θ)) := by field_simp <;> ring
      rw [heq]
      gcongr
      exact sub_le_self _ h0

/-- Graph node O2-D2 (BTHETA-RERUN §§1–4): the complete corrected
BTheta-prime envelope, including its saturated Region-II remainder, has
three globally valid damping bounds. A, B and R are its three summands;
this is a numerical product lemma, not a named predecessor input. -/
theorem o2D2_correctedThetaWeight {X Y T s A B R : ℝ}
    (hX : 0 < X) (hY : 0 ≤ Y) (hT : 0 < T) (hTX : T ≤ X) (hs : 0 < s)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hR : 0 ≤ R) :
    ((T + Y) * T / ((X + Y) ^ 2 * s)) *
      (A + B * min 1 ((Y / T) ^ 2) + (if Y < T then T⁻¹ ^ 2 * R else 0)) ≤
      (T / (X * s)) * A + (2 * Y ^ 2 / (X ^ 2 * s)) * B +
        (2 / (X ^ 2 * s)) * R := by
  let W := (T + Y) * T / ((X + Y) ^ 2 * s)
  have hXY : 0 < X + Y := by linarith
  have hW : 0 ≤ W := by dsimp [W]; positivity
  have hden : X ^ 2 * s ≤ (X + Y) ^ 2 * s := by gcongr; linarith
  have hmid : W * min 1 ((Y / T) ^ 2) ≤ 2 * Y ^ 2 / (X ^ 2 * s) := by
    calc
      _ = ((T + Y) * T * min 1 ((Y / T) ^ 2)) / ((X + Y) ^ 2 * s) := by dsimp [W]; ring
      _ ≤ 2 * Y ^ 2 / ((X + Y) ^ 2 * s) :=
        div_le_div_of_nonneg_right (o2D2_dampingWeight_min hT hY) (by positivity)
      _ ≤ _ := div_le_div_of_nonneg_left (by positivity) (by positivity) hden
  have hrem : W * (if Y < T then T⁻¹ ^ 2 else 0) ≤ 2 / (X ^ 2 * s) := by
    calc
      _ = ((T + Y) * T * (if Y < T then T⁻¹ ^ 2 else 0)) /
          ((X + Y) ^ 2 * s) := by dsimp [W]; ring
      _ ≤ 2 / ((X + Y) ^ 2 * s) :=
        div_le_div_of_nonneg_right (o2D2_dampingWeight_remainder hT) (by positivity)
      _ ≤ _ := div_le_div_of_nonneg_left (by norm_num) (by positivity) hden
  have hid : (if Y < T then T⁻¹ ^ 2 * R else 0) =
      (if Y < T then T⁻¹ ^ 2 else 0) * R := by split_ifs <;> ring
  rw [hid]
  calc
    _ = (W * A) + (W * min 1 ((Y / T) ^ 2)) * B +
        (W * (if Y < T then T⁻¹ ^ 2 else 0)) * R := by ring
    _ ≤ _ := add_le_add (add_le_add
      (mul_le_mul_of_nonneg_right (o2D2_dampingWeight_all hX hY hT.le hTX hs) hA)
      (mul_le_mul_of_nonneg_right hmid hB)) (mul_le_mul_of_nonneg_right hrem hR)

end CriticalCollapse.O2Chain
