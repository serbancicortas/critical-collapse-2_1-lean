module

public import CriticalCollapse.Proofs.RrChainD.ScalarThirdSourceBound
public import CriticalCollapse.Proofs.RrChainD.ScalarThirdPolynomial
public import CriticalCollapse.Proofs.RrChainD.ScalarThirdIntegrals
public import CriticalCollapse.Proofs.RrChainD.ScalarThirdIntegrability
public import CriticalCollapse.Proofs.RrChainD.ScalarThirdDomination

@[expose] public section
namespace CriticalCollapse.RrChainD
open Set Rrx294 DoubleNull MeasureTheory

/-- Graph node STRIP2-G (STRIP2-CLOSE section 4.5): the actual
reduced source has the complete sixteen-monomial majorant, using only
the earlier scalar and radius rows on the same closed strip. -/
theorem strip2G_scalarThirdWeightedSource {Λ uIn uEnd wEnd a m C : ℝ}
    {Ω r φ : ℝ × ℝ → ℝ}
    (hu : uIn < uEnd) (hEnd : uEnd < 0) (hw : wEnd < 0)
    (hsol : IsDoubleNullSolution 3 Λ (strip2 uIn uEnd wEnd) Ω r φ)
    (ha : (3 : ℝ)/4 ≤ a) (hm : 4 ≤ m) (hC : 1 ≤ C)
    (hrpos : ∀ p ∈ strip2 uIn uEnd wEnd, 0 < r p)
    (hRadius : ∀ p ∈ strip2 uIn uEnd wEnd, |p.1| ≤ C*r p)
    (hRu : ∀ p ∈ strip2 uIn uEnd wEnd, |partialU (strip2 uIn uEnd wEnd) r p| ≤ C)
    (hRv : ∀ p ∈ strip2 uIn uEnd wEnd,
      |partialV (strip2 uIn uEnd wEnd) r p| ≤ C*(|p.1|^(a+2)+|p.2|^(2*m-1)))
    (hRvv : ∀ p ∈ strip2 uIn uEnd wEnd,
      |partialV (strip2 uIn uEnd wEnd) (partialV (strip2 uIn uEnd wEnd) r) p| ≤
        C*(|p.1|^(2*a+3)+|p.1|^(a+2)*|p.2|^(m-1-m/(a+2))+|p.2|^(2*m-2)))
    (hRvvv : ∀ p ∈ strip2 uIn uEnd wEnd,
      |partialV (strip2 uIn uEnd wEnd) (partialV (strip2 uIn uEnd wEnd) (partialV (strip2 uIn uEnd wEnd) r)) p| ≤
        C*(|p.1|^(3*a+4)+|p.1|^(a+2)*|p.2|^(m-2-m/(a+2))+|p.2|^(2*m-3)))
    (hFu : ∀ p ∈ strip2 uIn uEnd wEnd,
      |partialU (strip2 uIn uEnd wEnd) φ p| ≤ C*|p.1|^(-1 : ℝ))
    (hFv : ∀ p ∈ strip2 uIn uEnd wEnd,
      |partialV (strip2 uIn uEnd wEnd) φ p| ≤ C*(|p.1|^(a+1)+|p.2|^(m-1)*|p.1|^(-(1 : ℝ)/2)))
    (hFvv : ∀ p ∈ strip2 uIn uEnd wEnd,
      |partialV (strip2 uIn uEnd wEnd) (partialV (strip2 uIn uEnd wEnd) φ) p| ≤
        C*(|p.1|^(2*a+2)+|p.2|^(m-2)*|p.1|^(-(1 : ℝ)/2)))
    (hOmega : ∀ p ∈ strip2 uIn uEnd wEnd, |Ω p| ≤ C*|p.1|^a)
 :
    ∀ p ∈ strip2 uIn uEnd wEnd,
      |partialV (strip2 uIn uEnd wEnd) (partialV (strip2 uIn uEnd wEnd)
        (fun q => -(partialV (strip2 uIn uEnd wEnd) r q*partialU (strip2 uIn uEnd wEnd) φ q)/(2*Real.sqrt (r q)))) p| ≤
      (2*(1+|Λ|)*C^9)*(
      7*|p.1|^(3*a+(5 : ℝ)/2)+
      |p.2|^(m-(m/(a+2))-2)*|p.1|^(a+(1 : ℝ)/2)+
      |p.2|^(2*m-3)*|p.1|^(-(3 : ℝ)/2)+
      3*|p.2|^(m-1)*|p.1|^(2*a+1)+
      2*|p.2|^(m-(m/(a+2))-1)*|p.1|^(2*a+(3 : ℝ)/2)+
      |p.2|^(2*m-(m/(a+2))-2)*|p.1|^(a)+
      2*|p.2|^(2*m-2)*|p.1|^(a-(1 : ℝ)/2)+
      2*|p.2|^(3*m-3)*|p.1|^(-2 : ℝ)+
      8*|p.2|^(2*m-1)*|p.1|^(2*a+(1 : ℝ)/2)+
      3*|p.2|^(3*m-2)*|p.1|^(a-1)+
      |p.2|^(m-2)*|p.1|^(a)+
      |p.2|^(3*m-(m/(a+2))-2)*|p.1|^(a-(1 : ℝ)/2)+
      |p.2|^(4*m-3)*|p.1|^(-(5 : ℝ)/2)+
      4*|p.2|^(4*m-2)*|p.1|^(a-(3 : ℝ)/2)+
      |p.2|^(5*m-3)*|p.1|^(-3 : ℝ)+
      |p.2|^(6*m-3)*|p.1|^(-(7 : ℝ)/2)) := by
  let D := strip2 uIn uEnd wEnd
  let U := partialU D
  let V := partialV D
  let g := fun q => -(V r q*U φ q)/(2*Real.sqrt (r q))
  let F := V (V g)
  let P := fun p : ℝ × ℝ =>
      7*|p.1|^(3*a+(5 : ℝ)/2)+
      |p.2|^(m-(m/(a+2))-2)*|p.1|^(a+(1 : ℝ)/2)+
      |p.2|^(2*m-3)*|p.1|^(-(3 : ℝ)/2)+
      3*|p.2|^(m-1)*|p.1|^(2*a+1)+
      2*|p.2|^(m-(m/(a+2))-1)*|p.1|^(2*a+(3 : ℝ)/2)+
      |p.2|^(2*m-(m/(a+2))-2)*|p.1|^(a)+
      2*|p.2|^(2*m-2)*|p.1|^(a-(1 : ℝ)/2)+
      2*|p.2|^(3*m-3)*|p.1|^(-2 : ℝ)+
      8*|p.2|^(2*m-1)*|p.1|^(2*a+(1 : ℝ)/2)+
      3*|p.2|^(3*m-2)*|p.1|^(a-1)+
      |p.2|^(m-2)*|p.1|^(a)+
      |p.2|^(3*m-(m/(a+2))-2)*|p.1|^(a-(1 : ℝ)/2)+
      |p.2|^(4*m-3)*|p.1|^(-(5 : ℝ)/2)+
      4*|p.2|^(4*m-2)*|p.1|^(a-(3 : ℝ)/2)+
      |p.2|^(5*m-3)*|p.1|^(-3 : ℝ)+
      |p.2|^(6*m-3)*|p.1|^(-(7 : ℝ)/2)
  intro p hp
  have hUp : 0 < |p.1| := abs_pos.mpr (hp.2.1.trans_lt hEnd).ne
  have H := strip2G_scalarThirdSourceBound hu hw hsol hrpos hp hUp
    (by positivity) (by positivity) (by positivity) (by positivity) (by positivity) (by positivity) hC
    (hRadius p hp) (hRu p hp) (hRv p hp) (hRvv p hp) (hRvvv p hp)
    (hFu p hp) (hFv p hp) (hFvv p hp) (hOmega p hp)
  dsimp only at H
  have HO : (|p.1|^(a+2)+|p.2|^(2*m-1))*|p.1|^a*
      (|p.1|^(a+1)+|p.2|^(m-1)*|p.1|^(-(1 : ℝ)/2))*|p.1|^(-(1 : ℝ)/2) =
      (|p.1|^(a+2)+|p.2|^(2*m-1))*|p.1|^(a-(1 : ℝ)/2)*
      (|p.1|^(a+1)+|p.2|^(m-1)*|p.1|^(-(1 : ℝ)/2)) := by
    have HE : |p.1|^a*|p.1|^(-(1 : ℝ)/2) = |p.1|^(a-(1 : ℝ)/2) := by
      rw [← Real.rpow_add hUp]; congr 1; ring
    calc
      _ = (|p.1|^(a+2)+|p.2|^(2*m-1))*(|p.1|^a*|p.1|^(-(1 : ℝ)/2))*
        (|p.1|^(a+1)+|p.2|^(m-1)*|p.1|^(-(1 : ℝ)/2)) := by ring
      _ = _ := by rw [HE]
  rw [HO] at H
  rw [strip2G_scalarThirdPolynomial (a := a) hUp (abs_nonneg p.2) hm
    (div_le_div_of_nonneg_left (by linarith) (by norm_num) (by linarith))] at H
  exact H

/-- Graph node STRIP2-G (STRIP2-CLOSE section 4.5): integrate a
continuous source with the full sixteen-monomial majorant. The integral
coefficient is uniform in both cone scales, including the zero edge. -/
theorem strip2G_scalarThirdIntegralEstimate {uIn uEnd wEnd u w a m K A : ℝ}
    {F : ℝ × ℝ → ℝ}
    (hEnd : uEnd < 0) (hU1 : |u| ≤ 1) (hp : (u,w) ∈ strip2 uIn uEnd wEnd)
    (hW1 : |w| ≤ 1) (hK : 1 ≤ K) (hA : 0 ≤ A)
    (ha : (3 : ℝ)/4 ≤ a) (hm : 4 ≤ m)
    (hwidth : |w|^(m/(a+2)) ≤ K*|uEnd|^((1 : ℝ)/2))
    (hFcont : ContinuousOn F (strip2 uIn uEnd wEnd))
    (hsource : ∀ p ∈ strip2 uIn uEnd wEnd, |F p| ≤ A*(
      7*|p.1|^(3*a+(5 : ℝ)/2)+
      |p.2|^(m-(m/(a+2))-2)*|p.1|^(a+(1 : ℝ)/2)+
      |p.2|^(2*m-3)*|p.1|^(-(3 : ℝ)/2)+
      3*|p.2|^(m-1)*|p.1|^(2*a+1)+
      2*|p.2|^(m-(m/(a+2))-1)*|p.1|^(2*a+(3 : ℝ)/2)+
      |p.2|^(2*m-(m/(a+2))-2)*|p.1|^(a)+
      2*|p.2|^(2*m-2)*|p.1|^(a-(1 : ℝ)/2)+
      2*|p.2|^(3*m-3)*|p.1|^(-2 : ℝ)+
      8*|p.2|^(2*m-1)*|p.1|^(2*a+(1 : ℝ)/2)+
      3*|p.2|^(3*m-2)*|p.1|^(a-1)+
      |p.2|^(m-2)*|p.1|^(a)+
      |p.2|^(3*m-(m/(a+2))-2)*|p.1|^(a-(1 : ℝ)/2)+
      |p.2|^(4*m-3)*|p.1|^(-(5 : ℝ)/2)+
      4*|p.2|^(4*m-2)*|p.1|^(a-(3 : ℝ)/2)+
      |p.2|^(5*m-3)*|p.1|^(-3 : ℝ)+
      |p.2|^(6*m-3)*|p.1|^(-(7 : ℝ)/2))) :
    |∫ s in u..uEnd, F (s,w)| ≤
      160*A*K^5*(|u|^(3*a+(7 : ℝ)/2)+|w|^(m-3)+|w|^(m-2-m/(a+2))*|u|^(a+(3 : ℝ)/2)) := by
  let D := strip2 uIn uEnd wEnd
  let P := fun p : ℝ × ℝ =>
      7*|p.1|^(3*a+(5 : ℝ)/2)+
      |p.2|^(m-(m/(a+2))-2)*|p.1|^(a+(1 : ℝ)/2)+
      |p.2|^(2*m-3)*|p.1|^(-(3 : ℝ)/2)+
      3*|p.2|^(m-1)*|p.1|^(2*a+1)+
      2*|p.2|^(m-(m/(a+2))-1)*|p.1|^(2*a+(3 : ℝ)/2)+
      |p.2|^(2*m-(m/(a+2))-2)*|p.1|^(a)+
      2*|p.2|^(2*m-2)*|p.1|^(a-(1 : ℝ)/2)+
      2*|p.2|^(3*m-3)*|p.1|^(-2 : ℝ)+
      8*|p.2|^(2*m-1)*|p.1|^(2*a+(1 : ℝ)/2)+
      3*|p.2|^(3*m-2)*|p.1|^(a-1)+
      |p.2|^(m-2)*|p.1|^(a)+
      |p.2|^(3*m-(m/(a+2))-2)*|p.1|^(a-(1 : ℝ)/2)+
      |p.2|^(4*m-3)*|p.1|^(-(5 : ℝ)/2)+
      4*|p.2|^(4*m-2)*|p.1|^(a-(3 : ℝ)/2)+
      |p.2|^(5*m-3)*|p.1|^(-3 : ℝ)+
      |p.2|^(6*m-3)*|p.1|^(-(7 : ℝ)/2)
  let N := |u|^(3*a+(7 : ℝ)/2)+|w|^(m-3)+|w|^(m-2-m/(a+2))*|u|^(a+(3 : ℝ)/2)
  have hPi : IntervalIntegrable (fun s => P (s,w)) volume u uEnd :=
    strip2G_scalarThirdPolynomialIntegrable (W := |w|) (a := a) (m := m) hp.2.1 hEnd
  have HP : (∫ s in u..uEnd, P (s,w)) ≤ 160*K^5*N :=
    strip2G_scalarThirdPolynomialIntegral (a := a) (m := m) (W := |w|) (K := K)
      hp.2.1 hEnd hU1 (abs_nonneg w) hW1 hK ha hm hwidth
  have H := strip2_horizontalSourceIntegralBound (P := P) (A := A) hp hFcont hPi hA hsource HP
  convert H using 1
  ring

end CriticalCollapse.RrChainD
