module

public import Mathlib
public import CriticalCollapse.Proofs.Elem.B0Par

@[expose] public section
namespace CriticalCollapse.MiscBGA
open Set MeasureTheory Elem

/-- Helper for Graph node BG-CEPS-JQ: the
integrability margin is at least 1/n, uniformly in epsilon. -/
theorem bgCepsJq_exponentMargin (n : ℕ) (hn : 4 ≤ n) :
    (n : ℝ)⁻¹ ≤ 2 - b0alpha n := by
  have hn4 : (4 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  rw [(b0Par_two_sub_alpha n hn).1]
  rw [le_div_iff₀ (by positivity : 0 < 4 * (n : ℝ) ^ 2)]
  have he : (n : ℝ)⁻¹ * (4 * (n : ℝ) ^ 2) = 4 * (n : ℝ) := by
    field_simp
  rw [he]
  linarith

/-- Helper for Graph node BG-CEPS-JQ, term J2:
the factor |v_C| cancels against the relative B1 denominator. -/
theorem bgCepsJq_J2_pointwise {dlog c2 ce2 v U C alpha : ℝ}
    (hv : 0 < v) (hU : 0 < U) (hC : 0 ≤ C)
    (hce0 : 0 ≤ ce2) (hce1 : ce2 ≤ 1)
    (hB1 : |dlog - c2 / v| ≤ C * U ^ (2 - alpha) / v) :
    |(2 + ce2) * (v / U) * (dlog - c2 / v)| ≤ 3 * C * U ^ (1 - alpha) := by
  have hcoef : 0 ≤ (2 + ce2) * (v / U) := by positivity
  rw [abs_mul, abs_of_nonneg hcoef]
  calc
    _ ≤ (2 + ce2) * (v / U) * (C * U ^ (2 - alpha) / v) :=
      mul_le_mul_of_nonneg_left hB1 hcoef
    _ = (2 + ce2) * C * U ^ (1 - alpha) := by
      rw [show 2 - alpha = (1 - alpha) + 1 by ring,
        Real.rpow_add hU, Real.rpow_one]
      field_simp
    _ ≤ 3 * C * U ^ (1 - alpha) := by gcongr; linarith

/-- Helper for Graph node BG-CEPS-JQ: exact
positive-coordinate power integration bounds an arbitrary integrable source.
This supplies the J2 and Q integrations once their actual pointwise
majorants have been extracted from the full predecessor contracts. -/
theorem bgCepsJq_powerIntegral {f : ℝ → ℝ} {a b beta C : ℝ}
    (ha : 0 < a) (hab : a ≤ b) (hb : 0 < beta) (hC : 0 ≤ C)
    (hf : IntervalIntegrable f volume a b)
    (hbound : ∀ s ∈ Icc a b, |f s| ≤ C * s ^ (beta - 1)) :
    |∫ s in a..b, f s| ≤ C * b ^ beta / beta := by
  have hbpos : 0 < b := ha.trans_le hab
  have hrpow : IntervalIntegrable (fun s : ℝ => s ^ (beta - 1)) volume a b :=
    intervalIntegral.intervalIntegrable_rpow' (by linarith)
  have hmaj : IntervalIntegrable (fun s : ℝ => C * s ^ (beta - 1)) volume a b :=
    hrpow.const_mul C
  have hmono := intervalIntegral.integral_mono_on hab hf.abs hmaj hbound
  have heq : (∫ s in a..b, C * s ^ (beta - 1)) = C * ((b ^ beta - a ^ beta) / beta) := by
    rw [intervalIntegral.integral_const_mul, integral_rpow (Or.inl (by linarith))]
    ring_nf
  have hnonneg : 0 ≤ C * a ^ beta / beta := by positivity
  calc
    _ ≤ ∫ s in a..b, |f s| := by
      exact intervalIntegral.abs_integral_le_integral_abs hab
    _ ≤ C * ((b ^ beta - a ^ beta) / beta) := by simpa only [heq] using hmono
    _ ≤ C * b ^ beta / beta := by
      have hpow := Real.rpow_nonneg ha.le beta
      have hx : C * (b ^ beta - a ^ beta) ≤ C * b ^ beta := by nlinarith
      simpa only [mul_div_assoc] using (div_le_div_of_nonneg_right hx hb.le)

/-- Helper for Graph node BG-CEPS-JQ, J2:
the actual cancellation integrates to the precise 3C/(2-alpha) bound.
The other J1,J3,Q sources and their common uniform constant are separate. -/
theorem bgCepsJq_J2_integral (n : ℕ) (hn : 4 ≤ n)
    {a b C ce2 c2 : ℝ} {dlog v : ℝ → ℝ}
    (ha : 0 < a) (hab : a ≤ b) (hC : 0 ≤ C)
    (hce0 : 0 ≤ ce2) (hce1 : ce2 ≤ 1)
    (hv : ∀ s ∈ Icc a b, 0 < v s)
    (hB1 : ∀ s ∈ Icc a b,
      |dlog s - c2 / v s| ≤ C * s ^ (2 - b0alpha n) / v s)
    (hf : IntervalIntegrable
      (fun s => (2 + ce2) * (v s / s) * (dlog s - c2 / v s)) volume a b) :
    |∫ s in a..b, (2 + ce2) * (v s / s) * (dlog s - c2 / v s)| ≤
      3 * C * b ^ (2 - b0alpha n) / (2 - b0alpha n) := by
  apply bgCepsJq_powerIntegral ha hab (b0Par_two_sub_alpha n hn).2.1
    (by positivity) hf
  intro s hs
  simpa only [show 2 - b0alpha n - 1 = 1 - b0alpha n by ring] using
    bgCepsJq_J2_pointwise (hv s hs) (ha.trans_le hs.1) hC hce0 hce1 (hB1 s hs)

end CriticalCollapse.MiscBGA
