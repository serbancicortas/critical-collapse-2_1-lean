module

public import CriticalCollapse.Proofs.Rrx294.Parameters
public import CriticalCollapse.Proofs.Rrx294.ParameterCurve

@[expose] public section
namespace CriticalCollapse.RrChainA
open Set Elem NCData Rrx294

/-- Graph node RR-P, P4(i) (P63-65-RERUNS L114–126, correction C6):
the actual epsilon curve coefficient is positive. -/
theorem rrP_curveCoefficient_pos {c Λ eps : ℝ} (hΛ : Λ < 0) :
    0 < curveCoeffEps c Λ eps := by
  unfold curveCoeffEps
  exact mul_pos (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 4) _)
    (Real.rpow_pos_of_pos (abs_pos.mpr hΛ.ne) _)

/-- Graph node RR-P, corrected P4(i) (P63-65-RERUNS L114–126,
review C6): the corrected cutoff 1/(16(1+ell_Lambda)) gives a uniform
coefficient ratio. The bound stated here is stronger than the reviewed
2^(+-0.65) bound; no incorrect old cutoff is used. -/
theorem rrP_curveCoefficientRatio {c Λ eps : ℝ} (hΛ : Λ < 0)
    (hc0 : (7/8 : ℝ) ≤ c^2) (hc1 : c^2 < 1)
    (he0 : 0 ≤ eps) (he1 : eps ≤ 1/16)
    (hecut : eps ≤ 1/(16*(1+|Real.log (|Λ|) / Real.log 4|))) :
    (2 : ℝ)^(-(1/2 : ℝ)) ≤ curveCoeffEps c Λ eps / curveCoeffEps c Λ 0 ∧
    curveCoeffEps c Λ eps / curveCoeffEps c Λ 0 ≤ (2 : ℝ)^((1/2 : ℝ)) := by
  have hp := rrP_parameterShifts hc0 hc1 he0 he1
  have hx : 0 < c^2 := by linarith
  have hy : 0 < (cEps c eps)^2 := by linarith [hp.2.2.2.1]
  have hK := rrP_curveCoefficient_pos (c := c) (eps := eps) hΛ
  have hK0 := rrP_curveCoefficient_pos (c := c) (eps := 0) hΛ
  have hL : 0 < |Λ| := abs_pos.mpr hΛ.ne
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog4 : Real.log 4 = 2*Real.log 2 := by
    rw [show (4 : ℝ) = 2^2 by norm_num,Real.log_pow]
    norm_num
  have hlog4p : 0 < Real.log 4 := Real.log_pos (by norm_num)
  have hbase : (cEps c 0)^2 = c^2 := by simp [cEps]
  have hzinv : 0 ≤ 1/(cEps c eps)^2-1/c^2 := by
    exact sub_nonneg.mpr (one_div_le_one_div_of_le hy hp.2.2.2.2.1)
  have hinv : 1/(cEps c eps)^2-1/c^2 ≤ 4*eps := by
    have heq : 1/(cEps c eps)^2-1/c^2 =
        (c^2-(cEps c eps)^2)/(c^2*(cEps c eps)^2) := by
      field_simp [sq_pos_iff.mp hx, sq_pos_iff.mp hy]
    rw [heq,div_le_iff₀ (mul_pos hx hy)]
    have hprod : (1/2 : ℝ) ≤ c^2*(cEps c eps)^2 := by
      nlinarith only [hc0,hp.2.2.2.1]
    nlinarith only [hp.2.2.1,mul_nonneg he0 (show 0 ≤ c^2*(cEps c eps)^2-1/2 by linarith)]
  have hz0 : zEps c 0 = -2-1/(2*c^2) := by simp [zEps,cEps]
  have hz : |zEps c eps-zEps c 0| ≤ 2*eps := by
    rw [abs_sub_comm,hz0,abs_of_nonneg hp.2.2.2.2.2.2.2.1]
    exact hp.2.2.2.2.2.2.2.2
  have hlogK : Real.log (curveCoeffEps c Λ eps / curveCoeffEps c Λ 0) =
      (zEps c eps-zEps c 0)*Real.log 4 +
        (1/(cEps c eps)^2-1/c^2)*Real.log |Λ| := by
    rw [Real.log_div hK.ne' hK0.ne']
    change Real.log ((4 : ℝ)^(zEps c eps)*|Λ|^(1/(cEps c eps)^2)) -
      Real.log ((4 : ℝ)^(zEps c 0)*|Λ|^(1/(cEps c 0)^2)) = _
    rw [Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity),
      Real.log_rpow (by norm_num : (0 : ℝ) < 4),
      Real.log_rpow (by norm_num : (0 : ℝ) < 4),
      Real.log_rpow hL,Real.log_rpow hL,hbase]
    ring
  have hlogs : |Real.log (|Λ|)| = |Real.log (|Λ|) / Real.log 4| *Real.log 4 := by
    rw [abs_div,abs_of_pos hlog4p]
    field_simp
  have hbound : |Real.log (curveCoeffEps c Λ eps / curveCoeffEps c Λ 0)| ≤
      (1/2 : ℝ)*Real.log 2 := by
    rw [hlogK]
    calc
      _ ≤ |(zEps c eps-zEps c 0)*Real.log 4| +
          |(1/(cEps c eps)^2-1/c^2)*Real.log (|Λ|)| := abs_add_le _ _
      _ ≤ 2*eps*Real.log 4+4*eps*|Real.log (|Λ|)| := by
        rw [abs_mul,abs_mul,abs_of_pos hlog4p,abs_of_nonneg hzinv]
        exact add_le_add (mul_le_mul_of_nonneg_right hz hlog4p.le)
          (mul_le_mul_of_nonneg_right hinv (abs_nonneg _))
      _ ≤ 4*eps*(1+|Real.log (|Λ|) / Real.log 4|)*Real.log 4 := by
        rw [hlogs]
        nlinarith only [mul_nonneg he0 hlog4p.le]
      _ ≤ (1/4 : ℝ)*Real.log 4 := by
        apply mul_le_mul_of_nonneg_right _ hlog4p.le
        have hh := (le_div_iff₀ (by positivity : 0 < 16*(1+|Real.log (|Λ|) / Real.log 4|))).mp hecut
        nlinarith only [hh]
      _ = _ := by rw [hlog4]; ring
  constructor
  · apply (Real.log_le_log_iff (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) _)
      (div_pos hK hK0)).mp
    rw [Real.log_rpow (by norm_num)]
    linarith [(abs_le.mp hbound).1]
  · apply (Real.log_le_log_iff (div_pos hK hK0)
      (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) _)).mp
    rw [Real.log_rpow (by norm_num)]
    exact (abs_le.mp hbound).2

end CriticalCollapse.RrChainA
