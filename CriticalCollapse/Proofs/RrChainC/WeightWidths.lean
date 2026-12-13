module

public import CriticalCollapse.Proofs.RrChainA.TableActual
public import CriticalCollapse.Proofs.RrChainC.WeightGeometry

@[expose] public section
namespace CriticalCollapse.RrChainC
open Set Elem NCData Rrx294 RrChainA

/-- Graph node RR-64-B-W (RR-64-B §§3.1, 4.2): the actual first
strip has uniform logarithmic u and v widths. Both cutoffs are chosen
before c, epsilon, the incoming cone and the strip point. In particular
the v width holds on Region II, rather than being borrowed from a lemma
whose domain is Region I. -/
theorem rr64bW_firstStripWidths {n : ℕ} {Λ : ℝ} (hn : 4 ≤ n) (hΛ : Λ < 0) :
    ∃ U > 0, U ≤ 1 ∧ ∃ epsB > 0, epsB ≤ 1/16 ∧
      ∀ c eps uIn : ℝ, c^2 = (2*(n : ℝ)-1)/(2*(n : ℝ)) →
      0 < eps → eps ≤ epsB → -U ≤ uIn →
      ∀ p ∈ regionIIEps uIn (uEps eps) c Λ eps,
        p.2 ≤ epsilonSeam c Λ eps →
        p.1 < 0 ∧ p.2 < 0 ∧ |uEps eps| ≤ |p.1| ∧
        |p.1| ≤ 1 ∧ |p.2| ≤ 1 ∧
        eps*|Real.log (|p.1|)| ≤ Real.log 2 ∧
        eps*|Real.log (|p.2|)| ≤ 4*Real.log 2 := by
  obtain ⟨Klo,hKlo,Khi,hKhi,HK⟩ := rrP_uniformCurveCoefficient hn hΛ
  let U := min 1 (1/(Khi+1))
  let epsB := min (1/16) (Real.log 2/(1+|Real.log Klo|))
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨U,lt_min zero_lt_one (by positivity),min_le_left _ _,
    epsB,lt_min (by norm_num) (div_pos hlog2 (by positivity)),min_le_left _ _,?_⟩
  intro c eps uIn hc heps heB huIn p hp hpEnd
  have he1 : eps ≤ 1/16 := heB.trans (min_le_left _ _)
  have hcp := rrP_sourceParameterBounds hn hc
  have hpar := rrP_parameterShifts hcp.1 hcp.2 heps.le he1
  have hce : cEps c eps ≠ 0 := by
    apply sq_pos_iff.mp
    linarith [hpar.2.2.2.1]
  have hK := (HK c eps hc heps.le he1)
  have hua := uEps_neg heps
  have hu : p.1 < 0 := hp.2.1.trans_lt hua
  have hv : p.2 < 0 := hpEnd.trans_lt (vCurveEps_neg c Λ eps _ hΛ hce hua)
  have hU0 : 0 < |p.1| := abs_pos.mpr hu.ne
  have hV0 : 0 < |p.2| := abs_pos.mpr hv.ne
  have hT0 : 0 < |uEps eps| := abs_pos.mpr hua.ne
  have hTU : |uEps eps| ≤ |p.1| := by
    rw [abs_of_neg hua,abs_of_neg hu]
    linarith only [hp.2.1]
  have hUU : |p.1| ≤ U := by
    rw [abs_of_neg hu]
    linarith only [hp.1,huIn]
  have hU1 : |p.1| ≤ 1 := hUU.trans (min_le_left _ _)
  have hT1 : |uEps eps| ≤ 1 := hTU.trans hU1
  have hUq : |p.1|^((cEps c eps)^2+2) ≤ |p.1| := by
    simpa only [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_ge hU0 hU1
        (show (1 : ℝ) ≤ (cEps c eps)^2+2 by nlinarith only [sq_nonneg (cEps c eps)])
  have hVupper : |p.2| ≤ curveCoeffEps c Λ eps*|p.1|^((cEps c eps)^2+2) := by
    have hh := hp.2.2.1
    rw [rrP_curveFormula hce] at hh
    rw [abs_of_neg hv]
    linarith only [hh]
  have hV1 : |p.2| ≤ 1 := by
    calc
      _ ≤ _ := hVupper
      _ ≤ Khi*|p.1| := mul_le_mul hK.2 hUq (by positivity) hKhi.le
      _ ≤ Khi*(1/(Khi+1)) := mul_le_mul_of_nonneg_left
        (hUU.trans (min_le_right _ _)) hKhi.le
      _ ≤ 1 := by rw [mul_one_div,div_le_iff₀ (by positivity)]; linarith
  have hTq : |uEps eps|^(3 : ℝ) ≤ |uEps eps|^((cEps c eps)^2+2) :=
    Real.rpow_le_rpow_of_exponent_ge hT0 hT1
      (by linarith [hpar.2.2.2.2.1,hcp.2])
  have hVlower : Klo*|uEps eps|^(3 : ℝ) ≤ |p.2| := by
    have hh := hpEnd
    dsimp only [epsilonSeam] at hh
    rw [rrP_curveFormula hce] at hh
    rw [abs_of_neg hv]
    exact (mul_le_mul hK.1 hTq (by positivity)
      (hKlo.le.trans hK.1)).trans (by linarith only [hh])
  have heLog : eps*|Real.log Klo| ≤ Real.log 2 := by
    have hh := (le_div_iff₀ (by positivity : 0 < 1+|Real.log Klo|)).mp
      (heB.trans (min_le_right _ _))
    linarith only [hh,heps]
  have hlogT : Real.log |uEps eps| = -(1/eps)*Real.log 2 := by
    rw [abs_uEps,Real.log_rpow (by norm_num)]
  have hlogV := Real.log_le_log (mul_pos hKlo (Real.rpow_pos_of_pos hT0 _)) hVlower
  rw [Real.log_mul hKlo.ne' (Real.rpow_pos_of_pos hT0 _).ne',
    Real.log_rpow hT0,hlogT] at hlogV
  have hmult := mul_le_mul_of_nonneg_left hlogV heps.le
  have hid : eps*(3*(-(1/eps)*Real.log 2)) = -3*Real.log 2 := by field_simp
  have hleft : -Real.log 2 ≤ eps*Real.log Klo := by
    nlinarith only [heLog, mul_le_mul_of_nonneg_left (neg_abs_le (Real.log Klo)) heps.le]
  refine ⟨hu,hv,hTU,hU1,hV1,rrP_logWidth heps hTU hU1,?_⟩
  rw [abs_of_nonpos (Real.log_nonpos hV0.le hV1)]
  nlinarith only [hmult,hid,hleft]

end CriticalCollapse.RrChainC
