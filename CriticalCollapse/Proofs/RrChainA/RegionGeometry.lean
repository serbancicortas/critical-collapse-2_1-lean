module

public import CriticalCollapse.Proofs.Rrx294.ParameterCurve

@[expose] public section
namespace CriticalCollapse.RrChainA
open Set Elem NCData Rrx294

/-- Graph node RR-P, P4 (P63-65-RERUNS L114–126): the source
separating curve has precisely the polynomial exponent c_epsilon^2+2. -/
theorem rrP_curveFormula {c Λ eps : ℝ} (hc : cEps c eps ≠ 0) (u : ℝ) :
    vCurveEps c Λ eps u = -(curveCoeffEps c Λ eps * |u|^((cEps c eps)^2+2)) := by
  have hr : alphaEps c eps / (cEps c eps)^2 = (cEps c eps)^2+1 := by
    unfold alphaEps
    field_simp
  unfold vCurveEps curveCoeffEps
  rw [hr]
  ring_nf

/-- Graph node RR-P, P4(v),(vi) (P63-65-RERUNS L114–126): on the
actual closed epsilon region, the u and v coordinates have uniform logarithmic
widths. The epsilon threshold is chosen before c,uIn,epsilon and the point.
The proof uses the actual curve and its compact coefficient bounds. -/
theorem rrP_regionWidths {n : ℕ} {Λ : ℝ} (hn : 4 ≤ n) (hΛ : Λ < 0) :
    ∃ epsB > 0, epsB ≤ 1/16 ∧ ∀ c eps uIn : ℝ,
      c^2 = (2*(n : ℝ)-1)/(2*(n : ℝ)) → 0 < eps → eps ≤ epsB → -1 ≤ uIn →
      ∀ p ∈ regionIEps uIn (uEps eps) c Λ eps,
        p.1 < 0 ∧ p.2 < 0 ∧ |uEps eps| ≤ |p.1| ∧ |p.2| ≤ |p.1| ∧ |p.1| ≤ 1 ∧
        eps*|Real.log (|p.1|)| ≤ Real.log 2 ∧
        eps*|Real.log (|p.2|)| ≤ 4*Real.log 2 ∧
        eps*Real.log (|p.1|/|p.2|) ≤ 4*Real.log 2 := by
  obtain ⟨Klo,hKlo,Khi,hKhi,HK⟩ := rrP_uniformCurveCoefficient hn hΛ
  let epsB := min (1/16) (Real.log 2/(1+|Real.log Klo|))
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hB : 0 < epsB := lt_min (by norm_num) (div_pos hlog2 (by positivity))
  refine ⟨epsB,hB,min_le_left _ _,?_⟩
  intro c eps uIn hc heps heB huIn p hp
  have he1 : eps ≤ 1/16 := heB.trans (min_le_left _ _)
  have hparam := Ria279.r63b3srcClipped_epsParameters8 hn hΛ hc heps.le he1
  have hpar := (Riabc272.riaBc_campaign_compact (by omega : 2 ≤ n) hΛ).2 hparam
  have hce : cEps c eps ≠ 0 := by
    intro heq
    have hh := hpar.1
    simp only [heq] at hh
    norm_num at hh
  have hK : 0 < curveCoeffEps c Λ eps := hKlo.trans_le (HK c eps hc heps.le he1).1
  have hua : uEps eps < 0 := uEps_neg heps
  have hu : p.1 < 0 := hp.2.1.trans_lt hua
  have hv : p.2 < 0 := hp.2.2.2.trans_lt (vCurveEps_neg c Λ eps p.1 hΛ hce hu)
  have hU0 : 0 < |p.1| := abs_pos.mpr hu.ne
  have hV0 : 0 < |p.2| := abs_pos.mpr hv.ne
  have ha0 : 0 < |uEps eps| := abs_pos.mpr hua.ne
  have haU : |uEps eps| ≤ |p.1| := by
    rw [abs_of_neg hua,abs_of_neg hu]
    linarith [hp.2.1]
  have hVU : |p.2| ≤ |p.1| := by
    rw [abs_of_neg hv,abs_of_neg hu]
    linarith [hp.2.2.1]
  have hU1 : |p.1| ≤ 1 := by
    rw [abs_of_neg hu]
    linarith [hp.1]
  have ha1 : |uEps eps| ≤ 1 := haU.trans hU1
  have hV1 : |p.2| ≤ 1 := hVU.trans hU1
  have hpow : |uEps eps|^(3 : ℝ) ≤ |p.1|^((cEps c eps)^2+2) := by
    calc
      _ ≤ |uEps eps|^((cEps c eps)^2+2) :=
        Real.rpow_le_rpow_of_exponent_ge ha0 ha1 (by linarith [hpar.2.1])
      _ ≤ _ := Real.rpow_le_rpow ha0.le haU (by positivity)
  have hVlower : Klo*|uEps eps|^(3 : ℝ) ≤ |p.2| := by
    have hpv := hp.2.2.2
    rw [rrP_curveFormula hce] at hpv
    have hKlower := (HK c eps hc heps.le he1).1
    rw [abs_of_neg hv]
    exact (mul_le_mul hKlower hpow (by positivity) hK.le).trans (by linarith only [hpv])
  have heLog : eps*|Real.log Klo| ≤ Real.log 2 := by
    have hh : eps ≤ Real.log 2/(1+|Real.log Klo|) := heB.trans (min_le_right _ _)
    have hhm := (le_div_iff₀ (by positivity : 0 < 1+|Real.log Klo|)).mp hh
    linarith
  have hlogA : Real.log |uEps eps| = -(1/eps)*Real.log 2 := by
    rw [abs_uEps,Real.log_rpow (by norm_num)]
  have hlogV := Real.log_le_log (mul_pos hKlo (Real.rpow_pos_of_pos ha0 _)) hVlower
  rw [Real.log_mul hKlo.ne' (Real.rpow_pos_of_pos ha0 _).ne',
    Real.log_rpow ha0,hlogA] at hlogV
  have hmult := mul_le_mul_of_nonneg_left hlogV heps.le
  have hid : eps*(3*(-(1/eps)*Real.log 2)) = -3*Real.log 2 := by
    field_simp
  have hVwidth : eps*|Real.log (|p.2|)| ≤ 4*Real.log 2 := by
    rw [abs_of_nonpos (Real.log_nonpos hV0.le hV1)]
    have hleft : -Real.log 2 ≤ eps*Real.log Klo := by
      nlinarith [neg_abs_le (Real.log Klo)]
    nlinarith only [hmult,hid,hleft]
  refine ⟨hu,hv,haU,hVU,hU1,rrP_logWidth heps haU hU1,hVwidth,?_⟩
  rw [Real.log_div hU0.ne' hV0.ne']
  have hUlog := Real.log_nonpos hU0.le hU1
  have hVlog := Real.log_nonpos hV0.le hV1
  rw [abs_of_nonpos hVlog] at hVwidth
  nlinarith only [hVwidth,mul_nonpos_of_nonneg_of_nonpos heps.le hUlog]

end CriticalCollapse.RrChainA
