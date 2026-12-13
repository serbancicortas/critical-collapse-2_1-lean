module

public import CriticalCollapse.Proofs.O2Chain.Algebra

@[expose] public section

namespace CriticalCollapse.O2Chain

open Set

/-- Graph nodes O2-M2 and O2-C2w, analytic helper (RR-O2 §5.1, §7.1):
the exponential is Lipschitz on a fixed logarithmic range. -/
theorem o2M2_expDifference (s S : ℝ) (hS : 0 ≤ S) (hs : |s| ≤ S) :
    |Real.exp s - 1| ≤ Real.exp S * |s| := by
  have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := Real.exp) (f' := Real.exp) (s := Icc (-S) S)
    (fun t _ => (Real.hasDerivAt_exp t).hasDerivWithinAt)
    (fun t ht => by simpa only [Real.norm_eq_abs, Real.abs_exp] using Real.exp_le_exp.mpr ht.2)
    (convex_Icc (-S) S) (show (0 : ℝ) ∈ Icc (-S) S by constructor <;> linarith)
    (show s ∈ Icc (-S) S from abs_le.mp hs)
  simpa only [Real.exp_zero, Real.norm_eq_abs, sub_zero] using h

/-- Graph node O2-M2, analytic helper (RR-O2 §5.2, Lemma RR-G): the
logarithmic remainder is suppressed by the unsaturated weight `1-w`. -/
theorem o2M2_rrG (w s S : ℝ) (hw : w ∈ Icc 0 1) (hS : 0 ≤ S) (hs : |s| ≤ S) :
    |Real.log (1 - w + w * Real.exp s) - s| ≤
      (1 - w) * Real.exp (2 * S) * |s| := by
  let d : ℝ → ℝ := fun t => 1 - t + t * Real.exp s
  have hd (t : ℝ) (ht : t ∈ Icc 0 1) : Real.exp (-S) ≤ d t := by
    have he : Real.exp (-S) ≤ Real.exp s := Real.exp_le_exp.mpr (abs_le.mp hs).1
    have h1 : Real.exp (-S) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    have hh1 := mul_le_mul_of_nonneg_left h1 (sub_nonneg.mpr ht.2)
    have hh2 := mul_le_mul_of_nonneg_left he ht.1
    dsimp [d]
    nlinarith
  have hdpos (t : ℝ) (ht : t ∈ Icc 0 1) : 0 < d t := (Real.exp_pos (-S)).trans_le (hd t ht)
  have hderiv (t : ℝ) (ht : t ∈ Icc 0 1) :
      HasDerivWithinAt (fun t => Real.log (d t) - s)
        ((Real.exp s - 1) / d t) (Icc 0 1) t := by
    have hd' : HasDerivAt d (Real.exp s - 1) t := by
      convert ((hasDerivAt_const t 1).sub (hasDerivAt_id t)).add
        ((hasDerivAt_id t).mul_const (Real.exp s)) using 1
      · funext z
        simp [d]
      · simp
        ring
    exact ((hd'.log (hdpos t ht).ne').sub_const s).hasDerivWithinAt
  have hbound (t : ℝ) (ht : t ∈ Icc 0 1) :
      ‖(Real.exp s - 1) / d t‖ ≤ Real.exp (2 * S) * |s| := by
    rw [Real.norm_eq_abs, abs_div, abs_of_pos (hdpos t ht), div_le_iff₀ (hdpos t ht)]
    calc
      |Real.exp s - 1| ≤ Real.exp S * |s| := o2M2_expDifference s S hS hs
      _ = (Real.exp (2 * S) * |s|) * Real.exp (-S) := by
        rw [mul_right_comm, ← Real.exp_add, show 2 * S + -S = S by ring]
      _ ≤ (Real.exp (2 * S) * |s|) * d t :=
        mul_le_mul_of_nonneg_left (hd t ht) (by positivity)
  have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hderiv hbound
    (convex_Icc (0 : ℝ) 1) (show (1 : ℝ) ∈ Icc 0 1 by norm_num) hw
  have hd1 : d 1 = Real.exp s := by simp [d]
  simp only [hd1, Real.log_exp, sub_self, sub_zero, Real.norm_eq_abs] at h
  rw [abs_of_nonpos (by linarith [hw.2] : w - 1 ≤ 0)] at h
  nlinarith only [h]

/-- Graph node O2-M2, estimate assembly helper (RR-O2 §5.3): after exact
cancellation, only `ρ` and the weighted loss `(1-w)L` have to be bounded. -/
theorem o2M2_cancelledBound (x L ρ S A B : ℝ) (hx : 0 ≤ x) (hL : 0 ≤ L)
    (hS : 0 ≤ S) (hs : |-L + ρ| ≤ S) (hρ : |ρ| ≤ A)
    (hweighted : (1 - x / (1 + x)) * L ≤ B) :
    |L + Real.log ((1 + x * Real.exp (-L + ρ)) / (1 + x))| ≤
      A + Real.exp (2 * S) * (B + A) := by
  have hx1 : 0 < 1 + x := by linarith
  have hw0 : 0 ≤ x / (1 + x) := div_nonneg hx hx1.le
  have hw1 : x / (1 + x) ≤ 1 := (div_le_one hx1).mpr (by linarith)
  have hG := o2M2_rrG (x / (1 + x)) (-L + ρ) S ⟨hw0, hw1⟩ hS hs
  rw [o2M2_exactCancellation x L ρ hx]
  calc
    _ ≤ |ρ| + |Real.log (1 - x / (1 + x) + x / (1 + x) * Real.exp (-L + ρ)) -
        (-L + ρ)| := abs_add_le _ _
    _ ≤ A + (1 - x / (1 + x)) * Real.exp (2 * S) * |-L + ρ| := add_le_add hρ hG
    _ ≤ A + (1 - x / (1 + x)) * Real.exp (2 * S) * (L + |ρ|) := by
      gcongr
      simpa only [abs_neg, abs_of_nonneg hL] using abs_add_le (-L) ρ
    _ ≤ A + Real.exp (2 * S) * (B + A) := by
      have hwρ : (1 - x / (1 + x)) * |ρ| ≤ A := by
        calc
          _ ≤ 1 * |ρ| := mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
          _ ≤ A := by simpa using hρ
      nlinarith [Real.exp_pos (2 * S)]

end CriticalCollapse.O2Chain
