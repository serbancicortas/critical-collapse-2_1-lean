module

public import CriticalCollapse.Proofs.RiEps.BondiDifferences

@[expose] public section
namespace CriticalCollapse.RiEps

/-- Graph node RIE-B01 (RIEPS-CLOSE §5.4): all six order-one paired
Bondi inequalities, with a single explicit coefficient. The variables are
the values and null derivatives at a common double-null point. The
hypotheses here are the numerical source estimates, rather than full
predecessor exports; this is the algebraic part of the node. In particular
the I4 numerator keeps its second-order radius zero at the centre. -/
theorem bondiOrderOneDifferences_algebra
    {g ge gv gev p pe q qe a ae b be r re U V X s theta eps delta B : ℝ}
    (hB : 1 ≤ B) (hLambda : ℝ)
    (hp : 1/4 ≤ p) (hpe : 1/4 ≤ pe)
    (hr : 0 ≤ r) (hrU : r ≤ U) (hre : |re| ≤ 3*r)
    (hU : 0 < U) (hU1 : U ≤ 1) (hV : 0 < V)
    (hX : 1 ≤ X) (hXV : X = U/V)
    (ht : 0 < theta) (ht1 : theta ≤ 1) (he0 : 0 ≤ eps) (he1 : eps ≤ 1)
    (hscale : r^2*X^(s+theta) ≤ B)
    (hg : |g| ≤ B*X^s) (hgv : |gv| ≤ B*V⁻¹*X^s)
    (hgdiff : |ge-g| ≤ B*theta⁻¹*eps*X^(s+4*theta))
    (hgvdiff : |gev-gv| ≤ B*theta⁻¹*eps*V⁻¹*X^(s+4*theta))
    (hpdiff : |pe-p| ≤ B*eps*r^2*X^(s+theta))
    (hqdiff : |qe-q| ≤ B*eps*r*U)
    (hrdiff : |re-r| ≤ B*eps*r^2*U)
    (ha : |a| ≤ B*U^(-(1:ℝ)/2)*V^(-(1:ℝ)/2))
    (hadiff : |ae-(1-eps)*a| ≤
      B*eps*theta⁻¹*r^2*U^(-(1:ℝ)/2)*V^(-(1:ℝ)/2)*X^(s+theta))
    (hbdiff : |be-(1-eps)*b| ≤ B*eps*U^(delta-4*theta)) :
    let C := 64*(1+|hLambda|)*(1+B)^3*theta⁻¹
    |ge-g| ≤ C*eps*X^(s+4*theta) ∧
    |gev/pe-gv/p| ≤ C*eps*V⁻¹*X^(s+4*theta) ∧
    |(-2*qe)-(-2*q)| ≤ C*eps*r*U^(1-4*theta) ∧
    |(-hLambda*ge*re)-(-hLambda*g*r)| ≤ C*eps*r*X^(s+4*theta) ∧
    |ae/pe-(1-eps)*(a/p)| ≤ C*eps*r*X^(s+(1:ℝ)/2+4*theta) ∧
    |be-(1-eps)*b| ≤ C*eps*U^(delta-4*theta) := by
  let K := 64*(1+|hLambda|)*(1+B)^3
  have hB0 : 0 ≤ B := by linarith
  have hti : 1 ≤ theta⁻¹ := (one_le_inv₀ ht).2 ht1
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hbase : 64*(1+B)^3 ≤ K := by
    dsimp [K]
    nlinarith only [mul_nonneg (abs_nonneg hLambda)
      (show 0 ≤ 64*(1+B)^3 by positivity)]
  have hB2 := sq_nonneg B
  have hB3 : 0 ≤ B^3 := by positivity
  have hKB : B ≤ K := (by nlinarith only [hB0,hB2,hB3] : B ≤ 64*(1+B)^3).trans hbase
  have hKq : 2*B ≤ K := (by nlinarith only [hB0,hB2,hB3] : 2*B ≤ 64*(1+B)^3).trans hbase
  have hKg : 4*B+16*B^3 ≤ K :=
    (by nlinarith only [hB0,hB2,hB3] : 4*B+16*B^3 ≤ 64*(1+B)^3).trans hbase
  have hKs : 4*B+16*B^2 ≤ K :=
    (by nlinarith only [hB0,hB2,hB3] : 4*B+16*B^2 ≤ 64*(1+B)^3).trans hbase
  have hKl : |hLambda| *(3*B+B^2) ≤ K := by
    calc
      _ ≤ |hLambda| *(64*(1+B)^3) := mul_le_mul_of_nonneg_left
        (by nlinarith only [hB0,hB2,hB3]) (abs_nonneg hLambda)
      _ ≤ K := by dsimp [K]; nlinarith only [show 0 ≤ 64*(1+B)^3 by positivity]
  have hpower : X^s ≤ X^(s+4*theta) :=
    Real.rpow_le_rpow_of_exponent_le hX (by linarith)
  have hrU1 : r*U ≤ 1 := by nlinarith
  have hUweight : U ≤ U^(1-4*theta) := by
    simpa using Real.rpow_le_rpow_of_exponent_ge hU hU1 (show 1-4*theta ≤ 1 by linarith)
  change |ge-g| ≤ K*theta⁻¹*eps*X^(s+4*theta) ∧ _
  refine ⟨hgdiff.trans (by gcongr), ?_, ?_, ?_, ?_, ?_⟩
  · have h := (bondiQuotientDifference (a := gv) (ae := gev) hp hpe).2
    calc
      _ ≤ 4*|gev-gv|+16*|gv| *|pe-p| := h
      _ ≤ 4*(B*theta⁻¹*eps*V⁻¹*X^(s+4*theta))+
          16*(B*V⁻¹*X^s)*(B*eps*r^2*X^(s+theta)) := by gcongr
      _ = 4*(B*theta⁻¹*eps*V⁻¹*X^(s+4*theta))+
          16*B^2*eps*V⁻¹*X^s*(r^2*X^(s+theta)) := by ring
      _ ≤ 4*(B*theta⁻¹*eps*V⁻¹*X^(s+4*theta))+
          16*B^2*eps*V⁻¹*X^(s+4*theta)*B*theta⁻¹ := by
        apply add_le_add le_rfl
        calc
          _ ≤ 16*B^2*eps*V⁻¹*X^(s+4*theta)*B := by gcongr
          _ ≤ _ := le_mul_of_one_le_right (by positivity) hti
      _ = (4*B+16*B^3)*theta⁻¹*eps*V⁻¹*X^(s+4*theta) := by ring
      _ ≤ _ := by gcongr
  · have heq : (-2*qe)-(-2*q) = -2*(qe-q) := by ring
    rw [heq, abs_mul]
    norm_num only [abs_neg, show |(2 : ℝ)| = 2 by norm_num]
    calc
      2*|qe-q| ≤ 2*(B*eps*r*U) := by gcongr
      _ ≤ 2*(B*eps*r*U^(1-4*theta))*theta⁻¹ := by
        calc
          _ ≤ 2*(B*eps*r*U^(1-4*theta)) := by gcongr
          _ ≤ _ := le_mul_of_one_le_right (by positivity) hti
      _ = 2*B*theta⁻¹*eps*r*U^(1-4*theta) := by ring
      _ ≤ _ := by gcongr
  · have heq : (-hLambda*ge*re)-(-hLambda*g*r) =
        -hLambda*((ge-g)*re+g*(re-r)) := by ring
    rw [heq, abs_mul, abs_neg]
    calc
      _ ≤ |hLambda| *(|ge-g| *|re|+|g| *|re-r|) := by
        gcongr
        exact (abs_add_le _ _).trans (by rw [abs_mul, abs_mul])
      _ ≤ |hLambda| *((B*theta⁻¹*eps*X^(s+4*theta))*(3*r)+
          (B*X^s)*(B*eps*r^2*U)) := by gcongr
      _ = |hLambda| *(3*B*theta⁻¹*eps*r*X^(s+4*theta)+
          B^2*eps*r*X^s*(r*U)) := by ring
      _ ≤ |hLambda| *(3*B*theta⁻¹*eps*r*X^(s+4*theta)+
          B^2*eps*r*X^(s+4*theta)*1*theta⁻¹) := by
        apply mul_le_mul_of_nonneg_left _ (abs_nonneg hLambda)
        apply add_le_add le_rfl
        calc
          _ ≤ B^2*eps*r*X^(s+4*theta)*1 := by gcongr
          _ ≤ _ := le_mul_of_one_le_right (by positivity) hti
      _ = (|hLambda| *(3*B+B^2))*theta⁻¹*eps*r*X^(s+4*theta) := by ring
      _ ≤ _ := by gcongr
  · have h := bondiScalarFirstDifference_weighted hp hpe hr hrU hU hV hX hXV ht ht1
      he0 he1 hB0 hB0 ha hadiff hpdiff
    exact h.trans (by
      change (4*B+16*B^2)*eps*theta⁻¹*r*X^(s+1/2+4*theta) ≤ _
      calc
        _ = (4*B+16*B^2)*theta⁻¹*eps*r*X^(s+1/2+4*theta) := by ring
        _ ≤ _ := by gcongr)
  · exact hbdiff.trans (by
      calc
        _ ≤ K*eps*U^(delta-4*theta) := by gcongr
        _ ≤ K*theta⁻¹*eps*U^(delta-4*theta) := by
          have hKK : K ≤ K*theta⁻¹ := by simpa using mul_le_mul_of_nonneg_left hti hK
          gcongr)

end CriticalCollapse.RiEps
