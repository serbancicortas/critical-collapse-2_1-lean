module

public import CriticalCollapse.Proofs.MiscBGB.FirstStripScalarEnergy
public import CriticalCollapse.Proofs.MiscBGB.FirstStripIntegration

@[expose] public section
namespace CriticalCollapse.MiscBGB
open Set MeasureTheory intervalIntegral

/-- First-strip scalar transport (II-F-CLOSE §4.4, H₂ and H₃).
A logarithmic coefficient times a nonnegative monomial is integrated
using the outer endpoint of the actual strip segment. -/
theorem firstStrip_log_monomial {w b ell U Z H beta d j q : ℝ}
    {k : ℕ} (hw : 0 < w) (hwb : w ≤ b) (hb : b ≤ 1)
    (hU : 0 < U) (hU1 : U ≤ 1) (hZ : 0 ≤ Z)
    (hell : 0 ≤ ell) (hWidth : b ≤ Z * U ^ beta)
    (hLog : ell + 1 - Real.log b ≤ H * U ^ (-d))
    (hExp : q ≤ j + beta * ((k : ℝ) + 1) - d) :
    U ^ j * (∫ t in w..b, t ^ k * (ell - Real.log t)) ≤
      Z ^ (k + 1) * H * U ^ q := by
  have hb0 := hw.trans_le hwb
  have hLog0 : 0 ≤ ell + 1 - Real.log b := by
    linarith only [hell, Real.log_nonpos hb0.le hb]
  have hH : 0 ≤ H := nonneg_of_mul_nonneg_left (hLog0.trans hLog) (by positivity)
  have hi := firstStrip_weighted_log_integral k hw hwb hb hell (X := 0) le_rfl
  simp only [zero_add, zero_mul] at hi
  have hp : U ^ j * b ^ (k + 1) ≤ Z ^ (k + 1) * U ^ (q + d) := by
    have hk : 0 ≤ (k : ℝ) + 1 := by positivity
    have hv : |b| ≤ Z * U ^ beta := by simpa only [abs_of_pos hb0] using hWidth
    have hh := strip_monomial_bound hU hU1 hZ hv hk
      (show q + d ≤ j + beta * ((k : ℝ) + 1) by linarith only [hExp])
    simpa only [abs_of_pos hb0, ← Nat.cast_add_one, Real.rpow_natCast] using hh
  calc
    _ ≤ U ^ j * (b ^ (k + 1) * (ell + 1 - Real.log b)) :=
      mul_le_mul_of_nonneg_left hi (by positivity)
    _ = U ^ j * b ^ (k + 1) * (ell + 1 - Real.log b) := by ring
    _ ≤ Z ^ (k + 1) * U ^ (q + d) * (H * U ^ (-d)) := by gcongr
    _ = _ := by
      rw [show Z ^ (k + 1) * U ^ (q + d) * (H * U ^ (-d)) =
        Z ^ (k + 1) * H * (U ^ (q + d) * U ^ (-d)) by ring,
        ← Real.rpow_add hU, show q + d + -d = q by ring]

/-- First-strip scalar transport (II-F-CLOSE §4.4, H₂ and H₃).
The two background scalar profiles and both radius-error profiles
integrate at the Q exponent. The logarithm is controlled by the width
at the matching curve, uniformly down to the inner endpoint. -/
theorem iifPhi_Q_coefficient_integrals {n : ℕ} (hn : 4 ≤ n)
    {w b U a theta Z H : ℝ}
    (ha : a = 1 - 1 / (2 * (n : ℝ)))
    (hw : 0 < w) (hwb : w ≤ b) (hb : b ≤ 1)
    (hU : 0 < U) (hU1 : U ≤ 1) (ht : 0 ≤ theta) (hZ : 0 ≤ Z)
    (hWidth : b ≤ Z * U ^ ((a + 2) / (2 * (n : ℝ))))
    (hLog : (1 + Real.log (1 / U)) + 1 - Real.log b ≤ H * U ^ (-theta)) :
    U ^ (-(3 : ℝ) / 2) * (∫ t in w..b, t ^ (n - 1) *
        (1 + Real.log (1 / U) - Real.log t)) ≤ Z ^ n * H * U ^ ((a - 1) / 2 - 2 * theta) ∧
    U ^ a * (∫ t in w..b, 1 + Real.log (1 / U) - Real.log t) ≤
        Z * H * U ^ ((a - 1) / 2 - 2 * theta) ∧
    U ^ (-2 : ℝ) * (∫ t in w..b, t ^ (2 * n - 1) *
        (1 + Real.log (1 / U) - Real.log t)) ≤
        Z ^ (2 * n) * H * U ^ ((a - 1) / 2 - 2 * theta) := by
  let beta := (a + 2) / (2 * (n : ℝ))
  let q := (a - 1) / 2 - 2 * theta
  let ell := 1 + Real.log (1 / U)
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hell : 0 ≤ ell := by
    have hh := Real.log_nonneg ((one_le_div hU).2 hU1)
    dsimp [ell]
    linarith only [hh]
  have hn1 : n - 1 + 1 = n := by omega
  have h2n : 2 * n - 1 + 1 = 2 * n := by omega
  have hBeta : 0 ≤ beta := by
    have ⟨ha0, _, hb0, _⟩ := strip_exponent_margins hn
    dsimp [beta]
    rw [ha]
    exact hb0.le
  have ha0 : 7 / 8 ≤ a := by
    rw [ha]
    exact (strip_exponent_margins hn).1
  have hHalf : beta * (n : ℝ) = (a + 2) / 2 := by
    dsimp [beta]
    field_simp
  have hFirst : q ≤ -(3:ℝ)/2 + beta * (((n - 1 : ℕ) : ℝ) + 1) - theta := by
    rw [← Nat.cast_add_one, hn1, hHalf]
    dsimp [q]
    linarith only [ht]
  have hSecond : q ≤ a + beta * (((0 : ℕ) : ℝ) + 1) - theta := by
    simp only [Nat.cast_zero, zero_add, mul_one]
    dsimp [q]
    linarith only [ht, ha0, hBeta]
  have hThird : q ≤ -2 + beta * (((2 * n - 1 : ℕ) : ℝ) + 1) - theta := by
    rw [← Nat.cast_add_one, h2n, Nat.cast_mul, Nat.cast_ofNat, mul_left_comm, hHalf]
    dsimp [q]
    linarith only [ht, ha0]
  refine ⟨?_, ?_, ?_⟩
  · simpa only [hn1] using firstStrip_log_monomial hw hwb hb hU hU1 hZ hell hWidth hLog hFirst
  · simpa only [pow_zero, one_mul, zero_add, pow_one] using
      firstStrip_log_monomial hw hwb hb hU hU1 hZ hell hWidth hLog hSecond
  · simpa only [h2n] using firstStrip_log_monomial hw hwb hb hU hU1 hZ hell hWidth hLog hThird

/-- First-strip scalar transport (II-F-CLOSE §4.4, matching datum).
The D1u exponent beats the horizontal flux exponent by the remaining
width margin. -/
theorem iifPhi_Q_curve_datum {a U theta eps C Q : ℝ}
    (hU : 0 < U) (hU1 : U ≤ 1) (he : 0 ≤ eps) (hC : 0 ≤ C)
    (hm : 2 * theta ≤ 2 - a * (a + 1))
    (hQ : |Q| ≤ C * eps * U ^ (1 - a * (a + 1) + (a + 1) / 2 - 4 * theta)) :
    |Q| ≤ C * eps * U ^ ((a - 1) / 2 - 2 * theta) :=
  hQ.trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_ge hU hU1 (by linarith only [hm])) (mul_nonneg hC he))

/-- First-strip scalar transport (II-F-CLOSE §4.4, equation (4.4.1)).
On the reflected outgoing segment, combine the matching datum, the
B1 energy contribution and both logarithmic coefficient-error terms.
The derivative here is the derivative of the normalized integrating
factor applied to Q. -/
theorem iifPhi_Q_horizontal_variation {n : ℕ} (hn : 4 ≤ n)
    {w b U a theta eps Z H M D K L : ℝ} {F dF P : ℝ → ℝ}
    (ha : a = 1 - 1 / (2 * (n : ℝ)))
    (hw : 0 < w) (hwb : w ≤ b) (hb : b ≤ 1)
    (hU : 0 < U) (hU1 : U ≤ 1) (ht : 0 ≤ theta) (he : 0 ≤ eps)
    (hZ : 0 ≤ Z) (hM : 0 ≤ M) (hK : 0 ≤ K) (hL : 0 ≤ L)
    (hWidth : b ≤ Z * U ^ ((a + 2) / (2 * (n : ℝ))))
    (hLog : (1 + Real.log (1 / U)) + 1 - Real.log b ≤ H * U ^ (-theta))
    (hF : ContinuousOn F (Icc w b))
    (hDF : ∀ t ∈ Ioo w b, HasDerivWithinAt F (dF t) (Ioi t) t)
    (hInt : IntervalIntegrable dF volume w b)
    (hP : ContinuousOn P (Icc w b))
    (hFlux : (∫ t in w..b, (P t)^2) ≤ M*eps^2*U^(a*(a+1)+a-1-4*theta))
    (hData : |F b| ≤ D * eps * U ^ ((a - 1) / 2 - 2 * theta))
    (hForce : ∀ t ∈ Icc w b,
      |dF t| ≤ (L * U⁻¹) * |P t| + K * eps *
        (U ^ (-(3 : ℝ) / 2) * t ^ (n - 1) + 2 * U ^ a +
          U ^ (-2 : ℝ) * t ^ (2 * n - 1)) * (1 + Real.log (1 / U) - Real.log t)) :
    |F w| ≤ (D + L * (Real.sqrt Z * Real.sqrt M) +
      K * (Z ^ n * H + 2 * (Z * H) + Z ^ (2 * n) * H)) *
        eps * U ^ ((a - 1) / 2 - 2 * theta) := by
  let q := (a - 1) / 2 - 2 * theta
  let logWeight := fun t : ℝ => 1 + Real.log (1 / U) - Real.log t
  let s₁ := fun t : ℝ => U ^ (-(3 : ℝ) / 2) * (t ^ (n - 1) * logWeight t)
  let s₂ := fun t : ℝ => U ^ a * logWeight t
  let s₃ := fun t : ℝ => U ^ (-2 : ℝ) * (t ^ (2 * n - 1) * logWeight t)
  have hLogCont : ContinuousOn logWeight (Icc w b) :=
    continuousOn_const.sub (Real.continuousOn_log.mono
      (fun t ht' => ne_of_gt (hw.trans_le ht'.1)))
  have hiP : IntervalIntegrable (fun t => |P t|) volume w b :=
    hP.abs.intervalIntegrable_of_Icc hwb
  have hi₁ : IntervalIntegrable s₁ volume w b :=
    (continuousOn_const.mul ((continuousOn_id.pow _).mul hLogCont)).intervalIntegrable_of_Icc hwb
  have hi₂ : IntervalIntegrable s₂ volume w b :=
    (continuousOn_const.mul hLogCont).intervalIntegrable_of_Icc hwb
  have hi₃ : IntervalIntegrable s₃ volume w b :=
    (continuousOn_const.mul ((continuousOn_id.pow _).mul hLogCont)).intervalIntegrable_of_Icc hwb
  let bulk := fun t : ℝ => s₁ t + 2 * s₂ t + s₃ t
  have hiBulk : IntervalIntegrable bulk volume w b := (hi₁.add (hi₂.const_mul 2)).add hi₃
  have hWidth' : b - w ≤ Z * U ^ ((a + 2) / (2 * (n : ℝ))) :=
    (sub_le_self _ hw.le).trans hWidth
  have hEnergy := iifPhi_Q_energy_term ha hU he hZ hM hwb hP hWidth' hFlux
  obtain ⟨h₁, h₂, h₃⟩ := iifPhi_Q_coefficient_integrals hn ha hw hwb hb hU hU1 ht hZ hWidth hLog
  have hBulk : (∫ t in w..b, bulk t) ≤
      (Z ^ n * H + 2 * (Z * H) + Z ^ (2 * n) * H) * U ^ q := by
    simp only [bulk, s₁, s₂, s₃, logWeight] at hi₁ hi₂ hi₃ ⊢
    rw [integral_add (hi₁.add (hi₂.const_mul 2)) hi₃, integral_add hi₁ (hi₂.const_mul 2)]
    simp only [intervalIntegral.integral_const_mul]
    dsimp [q]
    linarith only [h₁, h₂, h₃]
  have hBound : (∫ t in w..b, |dF t|) ≤
      L * (U⁻¹ * ∫ t in w..b, |P t|) + K * eps * ∫ t in w..b, bulk t := by
    calc
      _ ≤ ∫ t in w..b, (L * U⁻¹) * |P t| + (K * eps) * bulk t := by
        apply integral_mono_on hwb hInt.abs
          ((hiP.const_mul _).add (hiBulk.const_mul _))
        intro t ht'
        convert hForce t ht' using 1
        dsimp [bulk, s₁, s₂, s₃, logWeight]
        ring
      _ = _ := by
        rw [integral_add (hiP.const_mul _) (hiBulk.const_mul _)]
        simp only [intervalIntegral.integral_const_mul]
        ring
  have hvar := variation_le_integral hwb hF hDF hInt
  have htri := abs_add_le (F w - F b) (F b)
  rw [sub_add_cancel, abs_sub_comm] at htri
  have hE := mul_le_mul_of_nonneg_left hEnergy hL
  have hB := mul_le_mul_of_nonneg_left hBulk (mul_nonneg hK he)
  dsimp [q] at hB
  nlinarith only [hData, hvar, htri, hBound, hE, hB]

end CriticalCollapse.MiscBGB
