module

public import CriticalCollapse.Proofs.DoubleNull.Calculus

@[expose] public section

namespace CriticalCollapse.O2Chain

open Set

/-- Graph node O2-ID, algebraic helper (RR-O2 §0): the perturbation of `c²`. -/
theorem o2Id_parameterDifference (c ε : ℝ) :
    c ^ 2 - ((1 - ε) * c) ^ 2 = ε * (2 - ε) * c ^ 2 := by ring

/-- Graph node O2-ID, algebraic helper (RR-O2 §3.1): the printed background exponent. -/
theorem o2Id_backgroundExponent (c ε : ℝ) (hε : ε ≠ 1) :
    c ^ 2 * (((1 - ε) * c) ^ 2 + 2) =
      (((1 - ε) * c) ^ 2 +
        ((1 - ε) * c) ^ 2 * (((1 - ε) * c) ^ 2 + 1)) / (1 - ε) ^ 2 := by
  have h : 1 - ε ≠ 0 := sub_ne_zero.mpr (Ne.symm hε)
  field_simp
  <;> ring

/-- Graph node O2-ID, chart helper (RR-O2 §0, O2-0): the chart multiplier
has positive logarithmic sign. Here `a` is `nε/n` and `b` is `∂V rε`. -/
theorem o2Id_chartLog (a b d L : ℝ) (ha : 0 < a) (hb : 0 < b) :
    Real.log (a * Real.exp L * b) - Real.log d =
      Real.log a + L + (Real.log b - Real.log d) := by
  rw [Real.log_mul (mul_pos ha (Real.exp_pos L)).ne' hb.ne',
    Real.log_mul ha.ne' (Real.exp_ne_zero L), Real.log_exp]
  ring

/-- Graph node O2-ID, sign helper (RR-O2 §0): `L` is nonnegative in the strip. -/
theorem o2Id_logLoss_nonneg (c ε v : ℝ) (hε : 0 ≤ ε) (hε2 : ε ≤ 2)
    (hv : 0 < |v|) (hv1 : |v| ≤ 1) :
    0 ≤ ε * (2 - ε) * c ^ 2 * Real.log (1 / |v|) := by
  apply mul_nonneg (by positivity)
  apply Real.log_nonneg
  exact (le_div_iff₀ hv).mpr (by simpa using hv1)

/-- Graph node O2-ID, ODE helper (RR-O2 §2, O2-ID2): reciprocal linearization
of the exact Riccati equation; this is an identity of scalar coefficients. -/
theorem o2Id_reciprocalEquation (ξ ξ' k q I : ℝ) (hξ : ξ ≠ 0)
    (hODE : ξ' = ξ * (-k + q * (ξ - 1) + I)) :
    -ξ' / ξ ^ 2 = (k - I + q) * ξ⁻¹ - q := by
  rw [hODE]
  field_simp
  <;> ring

/-- Graph node O2-J2, algebraic helper (RR-O2 §3.1, O2-4): subtracting the
printed brackets cancels the constant leading term exactly. -/
theorem o2J2_bracket (c ε v Aε A δ : ℝ)
    (hδ : δ = Aε - (1 - ε) ^ 2 * A) :
    (Aε - ((1 - ε) * c) ^ 2 / |v|) - (A - c ^ 2 / |v|) =
      δ - ε * (2 - ε) * (A - c ^ 2 / |v|) := by
  rw [hδ]
  ring

/-- Graph node O2-J2, within-domain helper (RR-O2 §0, §3.1): differentiation
of the source-defined logarithmic lapse difference uses the frozen `partialV`. -/
theorem o2J2_logDifference {D : Set (ℝ × ℝ)} {γ γe : ℝ × ℝ → ℝ}
    {p : ℝ × ℝ} (ε : ℝ) (hD : UniqueDiffWithinAt ℝ D p)
    (hγ : DifferentiableWithinAt ℝ (fun q => Real.log (γ q)) D p)
    (hγe : DifferentiableWithinAt ℝ (fun q => Real.log (γe q)) D p) :
    partialV D (fun q => Real.log (γe q) -
      (ε * (2 - ε) * Real.log 2 + (1 - ε) ^ 2 * Real.log (γ q))) p =
      partialV D (fun q => Real.log (γe q)) p -
        (1 - ε) ^ 2 * partialV D (fun q => Real.log (γ q)) p := by
  have hd : DifferentiableWithinAt ℝ
      (fun q => ε * (2 - ε) * Real.log 2 + (1 - ε) ^ 2 * Real.log (γ q)) D p :=
    (hγ.const_mul ((1 - ε) ^ 2)).const_add (ε * (2 - ε) * Real.log 2)
  rw [DoubleNull.partialV_sub hD hγe hd]
  simp [partialV, fderivWithin_fun_add hD (differentiableWithinAt_const (c := ε * (2 - ε) * Real.log 2)) (hγ.const_mul _),
    fderivWithin_const_mul hD hγ]

/-- Graph node O2-RI-L1, algebraic helper (RR-O2 §3.4, D-ell): the exact
quotient split separates radius errors from the scaled scalar derivative error. -/
theorem o2RiL1_quotientSplit (Aε A fε f ε : ℝ) :
    Aε * fε ^ 2 - (1 - ε) ^ 2 * A * f ^ 2 =
      (Aε - A) * fε ^ 2 + A * (fε - (1 - ε) * f) * (fε + (1 - ε) * f) := by
  ring

/-- Graph node O2-RI-L1, exponent helper (RR-O2 §3.4): the integrated
radius power is exactly cubic and the first quotient error has the claimed loss. -/
theorem o2RiL1_exponents (q θ : ℝ) :
    (2 + q + 4 * θ) + (1 - q - 4 * θ) = 3 ∧
    2 - (q + 1) * (q + 4 * θ) = 2 - q * (q + 1) - 4 * (q + 1) * θ := by
  constructor <;> ring

/-- Graph node O2-RI-L1, exponent helper (RR-O2 §3.4): both scalar-error
powers exceed the integrable target for `7/8 ≤ c² < 1`. -/
theorem o2RiL1_scalarPowers (q : ℝ) (hq0 : 0 < q) (hq : q ≤ 1) :
    1 ≤ (5 - q - 2 * q ^ 2) / 2 ∧
    1 ≤ 3 / 2 + (q * (q + 1)) / (2 * q) - q * (q + 1) + (q + 2) / 2 := by
  have hq2 : q ^ 2 ≤ 1 := by nlinarith [sq_nonneg (1 - q)]
  have hdiv : q * (q + 1) / (2 * q) = (q + 1) / 2 := by
    field_simp
  rw [hdiv]
  constructor <;> nlinarith

/-- Graph node O2-M2, cancellation helper (RR-O2 §5.3): the large chart
loss `L` cancels before any absolute value estimate is taken. -/
theorem o2M2_exactCancellation (x L ρ : ℝ) (hx : 0 ≤ x) :
    L + Real.log ((1 + x * Real.exp (-L + ρ)) / (1 + x)) =
      ρ + (Real.log (1 - x / (1 + x) + x / (1 + x) * Real.exp (-L + ρ)) -
        (-L + ρ)) := by
  have hx1 : 1 + x ≠ 0 := ne_of_gt (by linarith)
  have heq : (1 + x * Real.exp (-L + ρ)) / (1 + x) =
      1 - x / (1 + x) + x / (1 + x) * Real.exp (-L + ρ) := by
    field_simp
    <;> ring
  rw [heq]
  ring

/-- Graph node O2-A3, exponent helper (RR-O2 §6.5): the two exact
denominators carrying the saturated lapse correction. -/
theorem o2A3_saturatedDenominators (q qe : ℝ) :
    2 - qe * (qe + 1) + qe * (qe + 2) = 2 + qe ∧
    2 - q * (qe + 1) + q * (qe + 2) = 2 + q := by
  constructor <;> ring

/-- Graph node O2-A3, algebraic helper (RR-O2 §6.5): the exact saturated
relative lapse correction, without an estimate of its limiting coefficient. -/
theorem o2A3_saturatedCorrection (c ε : ℝ) :
    (((1 - ε) * c) ^ 2 + 2) / (c ^ 2 + 2) - 1 =
      -(ε * (2 - ε) * c ^ 2) / (c ^ 2 + 2) := by
  have h : c ^ 2 + 2 ≠ 0 := ne_of_gt (by positivity)
  field_simp
  <;> ring

/-- Graph node O2-ID, boundary diagnostic (RR-O2 §2, O2-ID3): each source
`x` vanishes at the terminal point, so the quotient form needs an interior scope. -/
theorem o2Id_boundaryQuotient (f fe : ℝ → ℝ) (b k ke s : ℝ) :
    ((|b| ^ (-ke)) * (∫ t in b..b, fe t)) /
      ((|b| ^ (-k)) * (∫ t in b..b, f t)) ≠ Real.exp s := by
  simp only [intervalIntegral.integral_same, mul_zero, div_zero]
  exact (Real.exp_pos s).ne

end CriticalCollapse.O2Chain
