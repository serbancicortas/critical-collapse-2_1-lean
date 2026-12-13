module

public import CriticalCollapse.Proofs.Rrx294.ApproximateFields

@[expose] public section
namespace CriticalCollapse.RrChainC
open Rrx294

private theorem relativeDifference {x y t : ℝ}
    (hx : 0 < x) (hy : 0 < y) (hsmall : |Real.log (x/y)| ≤ 1)
    (hlog : |Real.log (x/y)| ≤ t) :
    |x-y| ≤ 2*t*y := by
  have he := (Real.abs_exp_sub_one_le hsmall).trans (mul_le_mul_of_nonneg_left hlog (by norm_num))
  rw [Real.exp_log (div_pos hx hy)] at he
  have heq : x-y = (x/y-1)*y := by field_simp
  rw [heq,abs_mul,abs_of_pos hy]
  exact mul_le_mul_of_nonneg_right he hy.le

/-- Graph node STRIP2-B (STRIP2-CLOSE §2.1): the logarithmic
bootstrap improvements imply the two printed dispersion bounds.
The reciprocal gamma uses the negative gamma logarithm, and the
upper comparison for each approximate field supplies the same
literal radius weight. -/
theorem strip2B_printedDispersion {Λ b uEnd z B M m : ℝ}
    {p : ℝ × ℝ} {γ rV : ℝ} {gEnd rVEnd : ℝ → ℝ}
    (hp : 0 < |p.1|) (hγ : 0 < γ) (hrV : 0 < rV) (hM : 0 ≤ M) :
    let ga := stripGammaA Λ b uEnd gEnd p
    let rVa := stripDvRA Λ b uEnd gEnd rVEnd p
    let Q := |p.2|^m+|p.1|^(b+2)
    0 < ga → 0 < rVa →
    |p.1|^b/ga ≤ B*Q → rVa ≤ B*Q →
    |Real.log (γ/ga)| ≤ 1 → |Real.log (rV/rVa)| ≤ 1 →
    |Real.log (γ/ga)| ≤ M*|p.1|^z → |Real.log (rV/rVa)| ≤ M*|p.1|^z →
    abs (|p.1|^b/γ - stripInvGammaWeight Λ b uEnd gEnd p) ≤ 2*B*M*|p.1|^z*Q ∧
    |rV-rVa| ≤ 2*B*M*|p.1|^z*Q := by
  intro ga rVa Q hga hrVa hw hrv hγsmall hrsmall hγlog hrlog
  let P := |p.1|^b
  have hP : 0 < P := Real.rpow_pos_of_pos hp _
  have hgaEq : P/ga = stripInvGammaWeight Λ b uEnd gEnd p := by
    change P/(P/stripInvGammaWeight Λ b uEnd gEnd p) = _
    exact div_div_cancel₀ hP.ne'
  have hrel : Real.log ((P/γ)/(P/ga)) = -Real.log (γ/ga) := by
    rw [Real.log_div (div_pos hP hγ).ne' (div_pos hP hga).ne',
      Real.log_div hP.ne' hγ.ne',Real.log_div hP.ne' hga.ne',
      Real.log_div hγ.ne' hga.ne']
    ring
  have hcoef : 0 ≤ 2*(M*|p.1|^z) := by positivity
  have finish {x y : ℝ} (h : x ≤ 2*(M*|p.1|^z)*y) (hy : y ≤ B*Q) :
      x ≤ 2*B*M*|p.1|^z*Q :=
    h.trans ((mul_le_mul_of_nonneg_left hy hcoef).trans_eq (by ring))
  constructor
  · rw [← hgaEq]
    apply finish _ hw
    exact relativeDifference (div_pos hP hγ) (div_pos hP hga)
      (by rw [hrel,abs_neg]; exact hγsmall) (by rw [hrel,abs_neg]; exact hγlog)
  · exact finish (relativeDifference hrV hrVa hrsmall hrlog) hrv

end CriticalCollapse.RrChainC
