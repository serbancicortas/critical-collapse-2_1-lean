module

public import CriticalCollapse.Proofs.RrChainA.CurveComparison
public import CriticalCollapse.Proofs.RrChainA.RegionGeometry

@[expose] public section
namespace CriticalCollapse.RrChainA
open Set Elem NCData Rrx294 Ri211

/-- Graph node RR-P, P4(ii) at the outgoing endpoint
(P63-65-RERUNS L114–126, correction C6): the epsilon separating curve
has at least twice the background magnitude at u_epsilon. -/
theorem rrP_endpointCurveComparison {c Λ eps : ℝ} (hΛ : Λ < 0)
    (hc0 : (7/8 : ℝ) ≤ c^2) (hc1 : c^2 < 1)
    (he0 : 0 < eps) (he1 : eps ≤ 1/16)
    (hecut : eps ≤ 1/(16*(1+|Real.log (|Λ|) / Real.log 4|))) :
    2*(curveCoeffEps c Λ 0*|uEps eps|^(c^2+2)) ≤
      curveCoeffEps c Λ eps*|uEps eps|^((cEps c eps)^2+2) := by
  have hshift := (rrP_parameterShifts hc0 hc1 he0.le he1).1
  have hK0 := rrP_curveCoefficient_pos (c := c) (eps := 0) hΛ
  have hratio := (rrP_curveCoefficientRatio hΛ hc0 hc1 he0.le he1 hecut).1
  have hK : (2 : ℝ)^(-(1/2 : ℝ))*curveCoeffEps c Λ 0 ≤ curveCoeffEps c Λ eps :=
    (le_div_iff₀ hK0).mp hratio
  have hpow : |uEps eps|^((cEps c eps)^2+2) =
      |uEps eps|^(c^2+2)*(2 : ℝ)^(c^2*(2-eps)) := by
    rw [abs_uEps,← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
      ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
    congr 1
    field_simp
    nlinarith only [hshift]
  rw [hpow]
  have hex : (1 : ℝ) ≤ -(1/2 : ℝ)+c^2*(2-eps) := by
    have hmul := mul_le_mul_of_nonneg_right hc0 (show 0 ≤ 2-eps by linarith)
    nlinarith only [hmul,he1]
  have htwo : (2 : ℝ) ≤ (2 : ℝ)^(-(1/2 : ℝ))*(2 : ℝ)^(c^2*(2-eps)) := by
    rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
    simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hex
  calc
    _ ≤ ((2 : ℝ)^(-(1/2 : ℝ))*(2 : ℝ)^(c^2*(2-eps)))*
        (curveCoeffEps c Λ 0*|uEps eps|^(c^2+2)) :=
      mul_le_mul_of_nonneg_right htwo (by positivity)
    _ ≤ _ := by
      have hh := mul_le_mul_of_nonneg_right hK
        (show 0 ≤ |uEps eps|^(c^2+2)*(2 : ℝ)^(c^2*(2-eps)) by positivity)
      nlinarith only [hh]

/-- Graph node RR-P, P4(iv) (P63-65-RERUNS L114–126): every actual
outgoing boundary evaluation of a point above the seam lies in the original
background Region I, under the corrected explicit coefficient cutoff. -/
theorem rrP_boundaryInclusion {c Λ eps uIn : ℝ} (hΛ : Λ < 0)
    (hc0 : (7/8 : ℝ) ≤ c^2) (hc1 : c^2 < 1)
    (he0 : 0 < eps) (he1 : eps ≤ 1/16)
    (hecut : eps ≤ 1/(16*(1+|Real.log (|Λ|) / Real.log 4|)))
    {p : ℝ × ℝ} (hp : p ∈ regionIEps uIn (uEps eps) c Λ eps)
    (hvp : uEps eps ≤ p.2) :
    (uEps eps,p.2) ∈ regionK (c^2) (curveCoeffEps c Λ 0) uIn := by
  have hua : uEps eps < 0 := uEps_neg he0
  have hu : p.1 < 0 := hp.2.1.trans_lt hua
  have hpar := rrP_parameterShifts hc0 hc1 he0.le he1
  have hce : cEps c eps ≠ 0 := sq_pos_iff.mp (by linarith [hpar.2.2.2.1])
  have hK := rrP_curveCoefficient_pos (c := c) (eps := eps) hΛ
  have hmono : |uEps eps|^((cEps c eps)^2+2) ≤ |p.1|^((cEps c eps)^2+2) := by
    apply Real.rpow_le_rpow (abs_nonneg _)
    · rw [abs_of_neg hua,abs_of_neg hu]
      linarith [hp.2.1]
    · positivity
  have hvbound := hp.2.2.2
  rw [rrP_curveFormula hce] at hvbound
  have hcurve := rrP_endpointCurveComparison hΛ hc0 hc1 he0 he1 hecut
  refine ⟨hp.1.trans hp.2.1,hua,hvp,?_⟩
  have hpositive : 0 ≤ curveCoeffEps c Λ 0*|uEps eps|^(c^2+2) := by
    have := rrP_curveCoefficient_pos (c := c) (eps := 0) hΛ
    positivity
  have hh := mul_le_mul_of_nonneg_left hmono hK.le
  change p.2 ≤ -(curveCoeffEps c Λ 0*|uEps eps|^(c^2+2))
  linarith only [hvbound,hh,hcurve,hpositive]

/-- Graph node RR-P, P4(iii) (P63-65-RERUNS L114–126): the
actual epsilon region is contained in the background Region I with the
source coefficient divided by four, namely the z-1 region. -/
theorem rrP_enlargedRegionInclusion {c Λ eps uIn : ℝ} (hΛ : Λ < 0)
    (hc0 : (7/8 : ℝ) ≤ c^2) (hc1 : c^2 < 1)
    (he0 : 0 < eps) (he1 : eps ≤ 1/16) (huIn : -1 ≤ uIn)
    (hecut : eps ≤ 1/(16*(1+|Real.log (|Λ|) / Real.log 4|))) :
    regionIEps uIn (uEps eps) c Λ eps ⊆
      regionK (c^2) (curveCoeffEps c Λ 0/4) uIn := by
  intro p hp
  have hua := uEps_neg he0
  have hu : p.1 < 0 := hp.2.1.trans_lt hua
  have hU0 : 0 < |p.1| := abs_pos.mpr hu.ne
  have hU1 : |p.1| ≤ 1 := by
    rw [abs_of_neg hu]
    linarith [hp.1]
  have hpar := rrP_parameterShifts hc0 hc1 he0.le he1
  have hce : cEps c eps ≠ 0 := sq_pos_iff.mp (by linarith [hpar.2.2.2.1])
  have hK := rrP_curveCoefficient_pos (c := c) (eps := 0) hΛ
  have hratio := (rrP_curveCoefficientRatio hΛ hc0 hc1 he0.le he1 hecut).1
  have habs : (1/4 : ℝ) ≤ (2 : ℝ)^(-(1/2 : ℝ)) := by
    have hh := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
      (show (-2 : ℝ) ≤ -(1/2 : ℝ) by norm_num)
    norm_num at hh ⊢
    exact hh
  have hKlow : curveCoeffEps c Λ 0/4 ≤ curveCoeffEps c Λ eps := by
    have hh := (le_div_iff₀ hK).mp (habs.trans hratio)
    linarith only [hh]
  have hpow : |p.1|^(c^2+2) ≤ |p.1|^((cEps c eps)^2+2) :=
    Real.rpow_le_rpow_of_exponent_ge hU0 hU1 (by linarith [hpar.2.2.2.2.1])
  have hprod := mul_le_mul hKlow hpow (by positivity)
    (le_of_lt (rrP_curveCoefficient_pos (c := c) (eps := eps) hΛ))
  have hv := hp.2.2.2
  rw [rrP_curveFormula hce] at hv
  exact ⟨hp.1,hu,hp.2.2.1,by linarith only [hv,hprod]⟩

end CriticalCollapse.RrChainA
