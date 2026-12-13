module

public import CriticalCollapse.Proofs.Cont180.BondiTransport
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section
namespace CriticalCollapse.RiEps
open Set DoubleNull

/-- Graph node RIE-G01 (RIEPS-CLOSE §4.3, RR-P3(ii)): absorb the logarithm
into the exact power loss, retaining the reciprocal loss parameter. -/
theorem one_add_log_le_rpow {X t : ℝ} (hX : 1 ≤ X) (ht : 0 < t) (ht1 : t ≤ 1) :
    1 + Real.log X ≤ t⁻¹ * X^t := by
  have hx : 0 < X := by linarith
  have h := Real.add_one_le_exp (Real.log X * t)
  rw [← div_eq_inv_mul]
  apply (le_div_iff₀ ht).2
  rw [Real.rpow_def_of_pos hx]
  nlinarith

/-- Graph node RIE-G01 (RIEPS-CLOSE §4.3, RR-P3(iv)): a uniformly bounded
logarithmic error gives an exponential error with an explicit constant. -/
theorem exp_sub_one_le_of_abs_le {x M : ℝ} (hx : |x| ≤ M) :
    |Real.exp x - 1| ≤ Real.exp M * |x| := by
  have hM : 0 ≤ M := (abs_nonneg x).trans hx
  have hE : 1 ≤ Real.exp M := Real.one_le_exp_iff.mpr hM
  by_cases h : 0 ≤ x
  · have hex : 1 ≤ Real.exp x := Real.one_le_exp_iff.mpr h
    have heM : Real.exp x ≤ Real.exp M := Real.exp_le_exp.mpr ((le_abs_self x).trans hx)
    have hh := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-x)) (Real.exp_pos x).le
    rw [Real.exp_neg, inv_mul_cancel₀ (Real.exp_ne_zero x)] at hh
    rw [abs_of_nonneg h, abs_of_nonneg (by linarith : 0 ≤ Real.exp x - 1)]
    nlinarith [mul_le_mul_of_nonneg_right heM h]
  · have hn : x < 0 := lt_of_not_ge h
    have hex : Real.exp x ≤ 1 := Real.exp_le_one_iff.mpr hn.le
    rw [abs_of_neg hn, abs_of_nonpos (by linarith : Real.exp x - 1 ≤ 0)]
    nlinarith [Real.add_one_le_exp x, mul_le_mul_of_nonneg_right hE (neg_nonneg.mpr hn.le)]

/-- Graph node RIE-G01 (RIEPS-CLOSE §4.3, equation 4.1): the exact
conversion identity, including the nontrivial epsilon-dependent power. -/
theorem gamma_log_conversion {g ge eps : ℝ} (hg : 0 < g) (he : 0 < ge) :
    let deltaEll := Real.log ge - (eps*(2-eps)*Real.log 2 + (1-eps)^2*Real.log g)
    Real.log ge - Real.log g = deltaEll - eps*(2-eps)*Real.log (g/2) ∧
    ge - g = g * (Real.exp (Real.log ge - Real.log g) - 1) := by
  dsimp only
  constructor
  · rw [Real.log_div hg.ne' (by norm_num : (2 : ℝ) ≠ 0)]
    ring
  · rw [Real.exp_sub, Real.exp_log he, Real.exp_log hg]
    field_simp

/-- Graph node RIE-G01 (RIEPS-CLOSE §4.3, differentiated equation 4.1):
the outgoing derivative of the exponential conversion, using only the
frozen within-domain derivatives and pointwise differentiability. -/
theorem gamma_log_conversion_partialV {D : Set (ℝ × ℝ)} {g ge : ℝ × ℝ → ℝ}
    {p : ℝ × ℝ} (hD : UniqueDiffWithinAt ℝ D p)
    (dg : DifferentiableWithinAt ℝ g D p) (de : DifferentiableWithinAt ℝ ge D p)
    (hg : 0 < g p) (he : 0 < ge p) :
    let Xi := fun q => Real.log (ge q) - Real.log (g q)
    partialV D (fun q => ge q - g q) p =
      partialV D g p * (Real.exp (Xi p) - 1) + g p * Real.exp (Xi p) * partialV D Xi p := by
  dsimp only
  rw [partialV_sub hD de dg,
    partialV_sub hD (de.log he.ne') (dg.log hg.ne'),
    GT03.partialV_log hD de he.ne', GT03.partialV_log hD dg hg.ne',
    Real.exp_sub, Real.exp_log he, Real.exp_log hg]
  field_simp
  ring

/-- Graph node RIE-G01 (RIEPS-CLOSE §4.3): analytic conversion step for
orders zero and one. B and M are uniform constants furnished by the
predecessors; this auxiliary lemma does not instantiate those predecessors.
The source application takes t=4 theta. -/
theorem gammaDifference_zero_one_of_logBounds
    {D : Set (ℝ × ℝ)} {g ge : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (hD : UniqueDiffWithinAt ℝ D p)
    (dg : DifferentiableWithinAt ℝ g D p) (de : DifferentiableWithinAt ℝ ge D p)
    (hg : 0 < g p) (he : 0 < ge p)
    {X V s t eps B M : ℝ} (hX : 1 ≤ X) (hV : 0 < V)
    (ht : 0 < t) (ht1 : t ≤ 1) (heps : 0 ≤ eps) (hB : 0 ≤ B)
    (hgamma : |g p| ≤ B * X^s)
    (hgammav : |partialV D g p| ≤ B * X^s / V)
    (hXi : |Real.log (ge p) - Real.log (g p)| ≤ B * eps * (1 + Real.log X))
    (hXiM : |Real.log (ge p) - Real.log (g p)| ≤ M)
    (hXiv : |partialV D (fun q => Real.log (ge q) - Real.log (g q)) p| ≤ B * eps / V) :
    |ge p - g p| ≤ B^2 * Real.exp M * eps * t⁻¹ * X^(s+t) ∧
    |partialV D (fun q => ge q - g q) p| ≤
      2 * B^2 * Real.exp M * eps * t⁻¹ * V⁻¹ * X^(s+t) := by
  have hx : 0 < X := by linarith
  have hl := one_add_log_le_rpow hX ht ht1
  have hXt : 1 ≤ X^t := Real.one_le_rpow hX ht.le
  have hti : 1 ≤ t⁻¹ := (one_le_inv₀ ht).2 ht1
  have hfac : 1 ≤ t⁻¹ * X^t := by
    calc
      1 = (1 : ℝ) * 1 := by ring
      _ ≤ t⁻¹ * X^t := mul_le_mul hti hXt (by norm_num) (by positivity)
  have hE := exp_sub_one_le_of_abs_le hXiM
  have hE' : |Real.exp (Real.log (ge p) - Real.log (g p)) - 1| ≤
      Real.exp M * B * eps * t⁻¹ * X^t := by
    calc
      _ ≤ Real.exp M * (B * eps * (1 + Real.log X)) :=
        hE.trans (mul_le_mul_of_nonneg_left hXi (Real.exp_pos M).le)
      _ ≤ Real.exp M * (B * eps * (t⁻¹ * X^t)) := by gcongr
      _ = _ := by ring
  have hEM : Real.exp (Real.log (ge p) - Real.log (g p)) ≤ Real.exp M :=
    Real.exp_le_exp.mpr ((le_abs_self _).trans hXiM)
  have h0 : |ge p - g p| ≤ B^2 * Real.exp M * eps * t⁻¹ * X^(s+t) := by
    rw [(gamma_log_conversion (eps := eps) hg he).2, abs_mul]
    calc
      _ ≤ (B * X^s) * (Real.exp M * B * eps * t⁻¹ * X^t) :=
        mul_le_mul hgamma hE' (abs_nonneg _) (by positivity)
      _ = _ := by rw [Real.rpow_add hx]; ring
  refine ⟨h0, ?_⟩
  rw [gamma_log_conversion_partialV hD dg de hg he]
  calc
    _ ≤ |partialV D g p| * |Real.exp (Real.log (ge p) - Real.log (g p)) - 1| +
        |g p| * Real.exp (Real.log (ge p) - Real.log (g p)) *
        |partialV D (fun q => Real.log (ge q) - Real.log (g q)) p| := by
      simpa only [abs_mul, abs_of_pos (Real.exp_pos _)] using abs_add_le
        (partialV D g p * (Real.exp (Real.log (ge p) - Real.log (g p)) - 1))
        (g p * Real.exp (Real.log (ge p) - Real.log (g p)) *
          partialV D (fun q => Real.log (ge q) - Real.log (g q)) p)
    _ ≤ (B * X^s / V) * (Real.exp M * B * eps * t⁻¹ * X^t) +
        (B * X^s) * Real.exp M * (B * eps / V) := by gcongr
    _ ≤ (B * X^s / V) * (Real.exp M * B * eps * t⁻¹ * X^t) +
        ((B * X^s) * Real.exp M * (B * eps / V)) * (t⁻¹ * X^t) := by
      exact add_le_add le_rfl (le_mul_of_one_le_right (by positivity) hfac)
    _ = _ := by rw [Real.rpow_add hx]; ring

end CriticalCollapse.RiEps
