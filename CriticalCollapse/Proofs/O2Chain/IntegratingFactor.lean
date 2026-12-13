module

public import CriticalCollapse.Proofs.DoubleNull.Calculus

@[expose] public section

namespace CriticalCollapse.O2Chain

open Set MeasureTheory

/-- Graph node O2-ID, ODE helper (RR-O2 §2, O2-ID3): multiplying the
linear equation by its integrating factor gives `Y' = -q exp(-P)`.
`P` is the primitive of `p` vanishing at the curve endpoint. -/
theorem o2Id_integratingFactor_derivative {y P : ℝ → ℝ} {p q t : ℝ}
    {S : Set ℝ} (hy : HasDerivWithinAt y (p * y t - q) S t)
    (hP : HasDerivWithinAt P p S t) :
    HasDerivWithinAt (fun u => y u * Real.exp (-P u))
      (-q * Real.exp (-P t)) S t := by
  convert hy.mul hP.neg.exp using 1 <;> simp only [Pi.neg_apply] <;> ring

/-- Graph node O2-ID, ODE helper (RR-O2 §2, O2-ID2): the exact terminal
value solution of the reciprocal linear equation, including the curve endpoint.
All derivatives are within the closed ingoing interval. -/
theorem o2Id_linearRepresentation
    {a b : ℝ} (hab : a ≤ b) {y P p q : ℝ → ℝ}
    (hy : ∀ t ∈ Icc a b, HasDerivWithinAt y (p t * y t - q t) (Icc a b) t)
    (hP : ∀ t ∈ Icc a b, HasDerivWithinAt P (p t) (Icc a b) t)
    (hq : ContinuousOn q (Icc a b)) (hyb : y b = 1) (hPb : P b = 0) :
    y a = Real.exp (P a) * (1 + ∫ t in a..b, q t * Real.exp (-P t)) := by
  have hPc : ContinuousOn P (Icc a b) := fun t ht => (hP t ht).continuousWithinAt
  have hY : ∀ t ∈ Icc a b, HasDerivWithinAt
      (fun u => y u * Real.exp (-P u)) (-q t * Real.exp (-P t)) (Icc a b) t :=
    fun t ht => o2Id_integratingFactor_derivative (hy t ht) (hP t ht)
  have hint : IntervalIntegrable (fun t => -q t * Real.exp (-P t)) volume a b :=
    (hq.neg.mul (Real.continuous_exp.comp_continuousOn hPc.neg)).intervalIntegrable_of_Icc hab
  have hInt := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab
    (fun t ht => (hY t ht).continuousWithinAt)
    (fun t ht => (hY t (Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2)) hint
  simp only [hyb, hPb, neg_zero, Real.exp_zero, one_mul] at hInt
  have hneg : (∫ t in a..b, -q t * Real.exp (-P t)) =
      -(∫ t in a..b, q t * Real.exp (-P t)) := by
    simp only [neg_mul, intervalIntegral.integral_neg]
  rw [hneg] at hInt
  have he : Real.exp (P a) * Real.exp (-P a) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have hYeq : y a * Real.exp (-P a) = 1 + ∫ t in a..b, q t * Real.exp (-P t) := by
    linarith
  calc
    y a = Real.exp (P a) * (y a * Real.exp (-P a)) := by
      calc
        y a = y a * (Real.exp (P a) * Real.exp (-P a)) := by rw [he, mul_one]
        _ = _ := by ring
    _ = _ := by rw [hYeq]

/-- Graph node O2-ID, ODE helper (RR-O2 §2, O2-ID3): the logarithmic
antiderivative integrates the entire `q ξ` term exactly. No absolute-value
estimate on the potentially nonsummable coefficient is used. -/
theorem o2Id_logIntegral
    {a b : ℝ} (hab : a ≤ b) {y P p q : ℝ → ℝ}
    (hy : ∀ t ∈ Icc a b, HasDerivWithinAt y (p t * y t - q t) (Icc a b) t)
    (hP : ∀ t ∈ Icc a b, HasDerivWithinAt P (p t) (Icc a b) t)
    (hq : ContinuousOn q (Icc a b)) (hypos : ∀ t ∈ Icc a b, 0 < y t)
    (hyb : y b = 1) (hPb : P b = 0) :
    (∫ t in a..b, q t / y t) =
      Real.log (1 + ∫ t in a..b, q t * Real.exp (-P t)) := by
  have hyc : ContinuousOn y (Icc a b) := fun t ht => (hy t ht).continuousWithinAt
  have hPc : ContinuousOn P (Icc a b) := fun t ht => (hP t ht).continuousWithinAt
  have hlog : ∀ t ∈ Icc a b, HasDerivWithinAt
      (fun u => Real.log (y u * Real.exp (-P u))) (-q t / y t) (Icc a b) t := by
    intro t ht
    have h := (o2Id_integratingFactor_derivative (hy t ht) (hP t ht)).log
      (mul_pos (hypos t ht) (Real.exp_pos _)).ne'
    convert h using 1
    field_simp
  have hint : IntervalIntegrable (fun t => -q t / y t) volume a b :=
    (hq.neg.div hyc (fun t ht => (hypos t ht).ne')).intervalIntegrable_of_Icc hab
  have hInt := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab
    (fun t ht => (hlog t ht).continuousWithinAt)
    (fun t ht => (hlog t (Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2)) hint
  simp only [hyb, hPb, neg_zero, Real.exp_zero, one_mul, Real.log_one, zero_sub] at hInt
  have hneg : (∫ t in a..b, -q t / y t) = -(∫ t in a..b, q t / y t) := by
    simp only [neg_div, intervalIntegral.integral_neg]
  rw [hneg] at hInt
  have hrepr := o2Id_linearRepresentation hab hy hP hq hyb hPb
  have hYeq : y a * Real.exp (-P a) = 1 + ∫ t in a..b, q t * Real.exp (-P t) := by
    rw [hrepr, mul_right_comm, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
  rw [hYeq] at hInt
  linarith

end CriticalCollapse.O2Chain
