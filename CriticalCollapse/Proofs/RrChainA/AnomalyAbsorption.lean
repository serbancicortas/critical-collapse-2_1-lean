module

public import CriticalCollapse.Proofs.RrChainA.RegionGeometry
public import CriticalCollapse.Proofs.RrChainA.TableActual
public import CriticalCollapse.Proofs.Rrx294.SmallCutoff

@[expose] public section
namespace CriticalCollapse.RrChainA
open Set NCData Elem Rrx294

/-- Graph node RR-F1-L1, anomaly/crude ratio (RR-F1-DOWNSTREAM
L59–62): the actual lower curve weight absorbs the first- and second-anomaly
cross terms with precisely the source exponent 2-alpha. The perturbed
curve exponent is retained throughout the comparison. -/
theorem rrF1L1_curveAbsorption {T W K x y : ℝ}
    (hT : 0 < T) (hT1 : T ≤ 1) (hK : 0 < K)
    (hx : 0 ≤ x) (hy : y ≤ x) (hcurve : K*T^(y+2) ≤ W) :
    T^(x+2)*W^(-x) ≤ K^(-x)*T^(2-x*(x+1)) := by
  have hp := Real.rpow_le_rpow_of_nonpos
    (mul_pos hK (Real.rpow_pos_of_pos hT _)) hcurve (neg_nonpos.mpr hx)
  rw [Real.mul_rpow hK.le (Real.rpow_nonneg hT.le _),← Real.rpow_mul hT.le] at hp
  have he : T^(x+2)*(K^(-x)*T^((y+2)*(-x))) =
      K^(-x)*T^(x+2+(y+2)*(-x)) := by
    calc
      _ = K^(-x)*(T^(x+2)*T^((y+2)*(-x))) := by ring
      _ = _ := by rw [← Real.rpow_add hT]
  calc
    _ ≤ T^(x+2)*(K^(-x)*T^((y+2)*(-x))) :=
      mul_le_mul_of_nonneg_left hp (Real.rpow_nonneg hT.le _)
    _ = K^(-x)*T^(x+2+(y+2)*(-x)) := he
    _ ≤ K^(-x)*T^(2-x*(x+1)) := by
      apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg hK.le _)
      apply Real.rpow_le_rpow_of_exponent_ge hT hT1
      nlinarith only [mul_nonneg hx (sub_nonneg.mpr hy)]

/-- Graph node RR-F1-L1, anomaly/crude ratio (RR-F1-DOWNSTREAM
L59–62): on every actual closed epsilon-region point, the cross-term
coefficient is bounded uniformly before the cone, epsilon or fields are
chosen. This proves the geometric ratio absorption without assuming any
lapse derivative or replacing the perturbed curve by the background curve. -/
theorem rrF1L1_actualAbsorptionWeight {n : ℕ} {Λ : ℝ} (hn : 4 ≤ n) (hΛ : Λ < 0) :
    ∃ C > 0, ∀ c eps uIn : ℝ,
      c^2 = (2*(n : ℝ)-1)/(2*(n : ℝ)) → 0 < eps → eps ≤ 1/16 →
      ∀ p ∈ regionIEps uIn (uEps eps) c Λ eps,
      eps*|uEps eps|^(c^2+2)*|p.2|^(-c^2) ≤
        C*eps*|uEps eps|^(2-c^2*(c^2+1)) ∧
      C*eps*|uEps eps|^(2-c^2*(c^2+1)) ≤ C*eps := by
  obtain ⟨Klo,hKlo,Khi,_hKhi,HK⟩ := rrP_uniformCurveCoefficient hn hΛ
  let C := max 1 Klo⁻¹
  have hC : 0 < C := zero_lt_one.trans_le (le_max_left _ _)
  refine ⟨C,hC,?_⟩
  intro c eps uIn hc he0 he1 p hp
  obtain ⟨hc0,hc1⟩ := rrP_sourceParameterBounds hn hc
  have hsh := rrP_parameterShifts hc0 hc1 he0.le he1
  have hce : cEps c eps ≠ 0 := sq_pos_iff.mp (by linarith only [hsh.2.2.2.1])
  have hK := rrP_curveCoefficient_pos (c := c) (eps := eps) hΛ
  have ha : uEps eps < 0 := uEps_neg he0
  have hu : p.1 < 0 := hp.2.1.trans_lt ha
  have hv : p.2 < 0 := hp.2.2.2.trans_lt (vCurveEps_neg c Λ eps p.1 hΛ hce hu)
  have hT : 0 < |uEps eps| := abs_pos.mpr ha.ne
  have hT1 : |uEps eps| ≤ 1 := by
    rw [abs_uEps]
    exact Real.rpow_le_one_of_one_le_of_nonpos (by norm_num)
      (neg_nonpos.mpr (one_div_pos.mpr he0).le)
  have hTU : |uEps eps| ≤ |p.1| := by
    rw [abs_of_neg ha,abs_of_neg hu]
    linarith only [hp.2.1]
  have hcurve : curveCoeffEps c Λ eps*|uEps eps|^((cEps c eps)^2+2) ≤ |p.2| := by
    have hm := mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow hT.le hTU (by positivity : 0 ≤ (cEps c eps)^2+2)) hK.le
    have hh := hp.2.2.2
    rw [rrP_curveFormula hce] at hh
    rw [abs_of_neg hv]
    exact hm.trans (by linarith only [hh])
  have hKpow : (curveCoeffEps c Λ eps)^(-c^2) ≤ C := by
    by_cases hK1 : 1 ≤ curveCoeffEps c Λ eps
    · exact (Real.rpow_le_one_of_one_le_of_nonpos hK1 (by nlinarith)).trans (le_max_left _ _)
    · have hh := Real.rpow_le_rpow_of_exponent_ge hK (lt_of_not_ge hK1).le
        (show -1 ≤ -c^2 by linarith only [hc1])
      rw [Real.rpow_neg_one] at hh
      exact hh.trans ((inv_le_inv₀ hK hKlo).2 (HK c eps hc he0.le he1).1 |>.trans (le_max_right _ _))
  have hweight := rrF1L1_curveAbsorption hT hT1 hK (sq_nonneg c) hsh.2.2.2.2.1 hcurve
  have hbound := hweight.trans
    (mul_le_mul_of_nonneg_right hKpow (Real.rpow_nonneg hT.le _))
  have hpos : 0 ≤ 2-c^2*(c^2+1) := by
    nlinarith only [mul_nonneg (show 0 ≤ 1-c^2 by linarith only [hc1])
      (show 0 ≤ c^2+2 by positivity)]
  have hpow := Real.rpow_le_one hT.le hT1 hpos
  constructor
  · simpa only [mul_assoc,mul_comm,mul_left_comm] using mul_le_mul_of_nonneg_left hbound he0.le
  · simpa only [mul_one] using mul_le_mul_of_nonneg_left hpow (mul_nonneg hC.le he0.le)

end CriticalCollapse.RrChainA
