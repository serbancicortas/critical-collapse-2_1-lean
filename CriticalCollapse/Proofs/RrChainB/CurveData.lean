module

public import CriticalCollapse.Proofs.RrChainA.CurveInclusions
public import CriticalCollapse.Proofs.RiiX2.RealMGeometry

@[expose] public section
namespace CriticalCollapse.RrChainB
open Set NCData Elem

/-- Graph node RR-64-A (RR-64A-CLOSE §2.0): the actual matching-curve
point belongs to both epsilon regions. Its ordering follows from the
source's permitted cutoff and includes both endpoints of the u interval. -/
theorem rr64A_curveMembership {c Λ eps uIn uEnd : ℝ} (hΛ : Λ < 0)
    (hc : cEps c eps ≠ 0) (huIn : uIn < 0) (huEnd : uEnd < 0)
    (hsmall : |uIn| < (curveCoeffEps c Λ eps)^(-(1/((cEps c eps)^2+1)))) :
    ∀ u ∈ Icc uIn uEnd,
      (u,vCurveEps c Λ eps u) ∈ regionIEps uIn uEnd c Λ eps ∧
      (u,vCurveEps c Λ eps u) ∈ regionIIEps uIn uEnd c Λ eps := by
  intro u hu
  have ho := vCurveEps_gt_u_onInterval hΛ hc huIn huEnd hsmall u hu
  have hn := vCurveEps_neg c Λ eps u hΛ hc (hu.2.trans_lt huEnd)
  exact ⟨⟨hu.1,hu.2,ho.le,le_rfl⟩,⟨hu.1,hu.2,le_rfl,hn.le⟩⟩

/-- Graph node RR-64-A (RR-64A-CLOSE §2.0, X2/X6): the curve
exponent identities hold for a real similarity index, with no integrality
assumption on m. -/
theorem rr64A_realExponentIdentities {x m : ℝ} (hx : x < 1)
    (hm : m = 1/(2*(1-x))) :
    2*m*(1-x) = 1 ∧
      (x+2)/(2*m) = 2-x*(x+1) ∧
      (2-x*(x+1))*m = (x+2)/2 ∧
      (2-x*(x+1))*(2*m-1) = x*(x+1)+x := by
  have hn : 1-x ≠ 0 := (sub_pos.mpr hx).ne'
  subst m
  constructor
  · field_simp
  constructor
  · field_simp
    ring
  constructor
  · field_simp
    ring
  · field_simp
    ring

/-- Graph node RR-64-A (RR-64A-CLOSE §2.0, X4/X5/X7): the curve
errors have the uniform 3/16 margin and the exact remainder exponents,
throughout the source compact range c_epsilon squared in [3/4,1). -/
theorem rr64A_curveMargins {x : ℝ} (hx0 : (3/4 : ℝ) ≤ x) (hx1 : x ≤ 1) :
    3/16 ≤ (x+1)/2-(2-x*(x+1)) ∧
      1 ≤ 5/2-x/2-x^2 ∧ 5/2-x/2-x^2 ≤ 25/16 ∧
      1/2 ≤ 5/2-x-x^2 := by
  have hsqlo : (3/4 : ℝ)^2 ≤ x^2 := by nlinarith only [sq_nonneg (x-3/4),hx0]
  have hsqhi : x^2 ≤ 1 := by nlinarith only [mul_nonneg (by linarith : 0 ≤ 1-x) (by linarith : 0 ≤ 1+x)]
  constructor
  · nlinarith only [hsqlo,hx0]
  constructor
  · nlinarith only [hsqhi,hx1]
  constructor <;> nlinarith only [hsqlo,hsqhi,hx0,hx1]

/-- Graph node RR-64-A (RR-64A-CLOSE §2.0, X3): the exact monomial
conversion at Y=K U^(x+2), used in the curve scalar and lapse estimates. -/
theorem rr64A_curveMonomial {U K x a b : ℝ} (hU : 0 < U) (hK : 0 < K) :
    U^a*(K*U^(x+2))^b = K^b*U^(a+b*(x+2)) := by
  rw [Real.mul_rpow hK.le (Real.rpow_nonneg hU.le _),← Real.rpow_mul hU.le]
  rw [mul_left_comm,← Real.rpow_add hU]
  congr 2
  ring

/-- Graph node RR-64-B1 (RR-64-B §1.3): the two energy exponents
and the scalar asymptotic comparison retain their signs for real m. -/
theorem rr64B1_realEnergyExponents {m x : ℝ} (hm : (15/4 : ℝ) ≤ m)
    (hx0 : (3/4 : ℝ) ≤ x) (hx1 : x ≤ 1) :
    2 < 2+(4*m-1)/(8*m^2) ∧
      0 < (5*m-1)/(4*m^2) ∧
      3/16 ≤ (x-1)/2-(1-x*(x+1)) := by
  have hm0 : 0 < m := by linarith
  have h1 : 0 < (4*m-1)/(8*m^2) := div_pos (by linarith) (by positivity)
  have h2 : 0 < (5*m-1)/(4*m^2) := div_pos (by linarith) (by positivity)
  have h3 := (rr64A_curveMargins hx0 hx1).1
  exact ⟨by linarith only [h1],h2,by nlinarith only [h3]⟩

end CriticalCollapse.RrChainB
