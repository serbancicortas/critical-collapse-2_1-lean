module

public import CriticalCollapse.Proofs.RrChainD.JLapseSourceBound
public import CriticalCollapse.Proofs.RrChainD.JThirdPolynomial
public import CriticalCollapse.Proofs.RrChainD.JThirdIntegrals
public import CriticalCollapse.Proofs.RrChainD.IntegralJets
public import CriticalCollapse.Proofs.RrChainD.ScalarThirdDomination

@[expose] public section
namespace CriticalCollapse.RrChainD
open Set Rrx294 DoubleNull MeasureTheory

/-- STRIP2-CLOSE section 5.2: the complete sixteen-monomial third-lapse
majorant is integrable on every negative closed time interval. -/
theorem strip2J_thirdLapsePolynomialIntegrable {u v W a m : ℝ}
    (huv : u ≤ v) (hv : v < 0) :
    IntervalIntegrable (fun s =>
      10*|s|^(3*a+2) +
      W^(m-3)*|s|^(-(3 : ℝ)/2) +
      2*W^(m-(m/(a+2))-2)*|s|^(a) +
      W^(2*m-2*(m/(a+2))-2)*|s|^(a) +
      3*W^(2*m-2)*|s|^(a-1) +
      W^(4*m-2)*|s|^(a-2) +
      W^(4*m-3)*|s|^(-3 : ℝ) +
      8*W^(m-1)*|s|^(2*a+(1 : ℝ)/2) +
      W^(5*m-3)*|s|^(-(7 : ℝ)/2) +
      3*W^(m-2)*|s|^(a-(1 : ℝ)/2) +
      2*W^(3*m-3)*|s|^(-(5 : ℝ)/2) +
      4*W^(2*m-1)*|s|^(2*a) +
      2*W^(2*m-3)*|s|^(-2 : ℝ) +
      3*W^(m-(m/(a+2))-1)*|s|^(2*a+1) +
      W^(2*m-(m/(a+2))-2)*|s|^(a-(1 : ℝ)/2) +
      4*W^(3*m-2)*|s|^(a-(3 : ℝ)/2)) volume u v := by
  exact (((((((((((((((((strip2_powerIntegrable huv hv (3*a+2)).const_mul (10)).add ((strip2_powerIntegrable huv hv (-(3 : ℝ)/2)).const_mul (W^(m-3)))).add ((strip2_powerIntegrable huv hv (a)).const_mul (2*W^(m-(m/(a+2))-2)))).add ((strip2_powerIntegrable huv hv (a)).const_mul (W^(2*m-2*(m/(a+2))-2)))).add ((strip2_powerIntegrable huv hv (a-1)).const_mul (3*W^(2*m-2)))).add ((strip2_powerIntegrable huv hv (a-2)).const_mul (W^(4*m-2)))).add ((strip2_powerIntegrable huv hv (-3 : ℝ)).const_mul (W^(4*m-3)))).add ((strip2_powerIntegrable huv hv (2*a+(1 : ℝ)/2)).const_mul (8*W^(m-1)))).add ((strip2_powerIntegrable huv hv (-(7 : ℝ)/2)).const_mul (W^(5*m-3)))).add ((strip2_powerIntegrable huv hv (a-(1 : ℝ)/2)).const_mul (3*W^(m-2)))).add ((strip2_powerIntegrable huv hv (-(5 : ℝ)/2)).const_mul (2*W^(3*m-3)))).add ((strip2_powerIntegrable huv hv (2*a)).const_mul (4*W^(2*m-1)))).add ((strip2_powerIntegrable huv hv (-2 : ℝ)).const_mul (2*W^(2*m-3)))).add ((strip2_powerIntegrable huv hv (2*a+1)).const_mul (3*W^(m-(m/(a+2))-1)))).add ((strip2_powerIntegrable huv hv (a-(1 : ℝ)/2)).const_mul (W^(2*m-(m/(a+2))-2)))).add ((strip2_powerIntegrable huv hv (a-(3 : ℝ)/2)).const_mul (4*W^(3*m-2))))

/-- STRIP2-CLOSE section 5.2: the actual G rows give the full
sixteen-monomial third-lapse source majorant at every closed-strip point. -/
theorem strip2J_thirdLapseWeightedSource {Λ uIn uEnd wEnd a m C : ℝ}
    {Ω r φ : ℝ × ℝ → ℝ} (hu : uIn < uEnd) (hw : wEnd < 0)
    (hsol : IsDoubleNullSolution 3 Λ (strip2 uIn uEnd wEnd) Ω r φ)
    {p : ℝ × ℝ} (hp : p ∈ strip2 uIn uEnd wEnd) (hU : 0 < |p.1|)
    (ha : (3 : ℝ)/4 ≤ a) (hm : 4 ≤ m) (hC : 1 ≤ C)
    (hRadius : |p.1| ≤ C*r p)
    (hRu : |partialU (strip2 uIn uEnd wEnd) r p| ≤ C)
    (hD0 : |partialV (strip2 uIn uEnd wEnd) r p| ≤ C*(|p.1|^(a+2)+|p.2|^(2*m-1)))
    (hR2 : |partialV (strip2 uIn uEnd wEnd) (partialV (strip2 uIn uEnd wEnd) r) p| ≤ C*(|p.1|^(2*a+3)+|p.1|^(a+2)*|p.2|^(m-1-m/(a+2))+|p.2|^(2*m-2)))
    (hFu : |partialU (strip2 uIn uEnd wEnd) φ p| ≤ C*|p.1|^(-1 : ℝ))
    (hP1 : |partialV (strip2 uIn uEnd wEnd) φ p| ≤ C*(|p.1|^(a+1)+|p.2|^(m-1)*|p.1|^(-(1 : ℝ)/2)))
    (hP2 : |partialV (strip2 uIn uEnd wEnd) (partialV (strip2 uIn uEnd wEnd) φ) p| ≤ C*(|p.1|^(2*a+2)+|p.2|^(m-2)*|p.1|^(-(1 : ℝ)/2)))
    (hP3 : |partialV (strip2 uIn uEnd wEnd) (partialV (strip2 uIn uEnd wEnd) (partialV (strip2 uIn uEnd wEnd) φ)) p| ≤ C*(|p.1|^(3*a+3)+|p.2|^(m-3)*|p.1|^(-(1 : ℝ)/2)+|p.2|^(m-2-m/(a+2))*|p.1|^(a+1)))
    (hOmega : |Ω p| ≤ C*|p.1|^a)
    (hL1 : |partialV (strip2 uIn uEnd wEnd) (fun q => Real.log (Ω q)) p| ≤ C*(|p.1|^(a+1)+|p.2|^(m-1-m/(a+2))))
    (hL2 : |partialV (strip2 uIn uEnd wEnd) (partialV (strip2 uIn uEnd wEnd) (fun q => Real.log (Ω q))) p| ≤ C*(|p.1|^(2*a+2)+|p.2|^(m-2-m/(a+2))))
    :
    let D := strip2 uIn uEnd wEnd
    let U := partialU D
    let V := partialV D
    let lΩ := fun q => Real.log (Ω q)
    |V (V (U (V lΩ))) p| ≤ 4*(1+|Λ|)*C^6*(
      10*|p.1|^(3*a+2) +
      |p.2|^(m-3)*|p.1|^(-(3 : ℝ)/2) +
      2*|p.2|^(m-(m/(a+2))-2)*|p.1|^(a) +
      |p.2|^(2*m-2*(m/(a+2))-2)*|p.1|^(a) +
      3*|p.2|^(2*m-2)*|p.1|^(a-1) +
      |p.2|^(4*m-2)*|p.1|^(a-2) +
      |p.2|^(4*m-3)*|p.1|^(-3 : ℝ) +
      8*|p.2|^(m-1)*|p.1|^(2*a+(1 : ℝ)/2) +
      |p.2|^(5*m-3)*|p.1|^(-(7 : ℝ)/2) +
      3*|p.2|^(m-2)*|p.1|^(a-(1 : ℝ)/2) +
      2*|p.2|^(3*m-3)*|p.1|^(-(5 : ℝ)/2) +
      4*|p.2|^(2*m-1)*|p.1|^(2*a) +
      2*|p.2|^(2*m-3)*|p.1|^(-2 : ℝ) +
      3*|p.2|^(m-(m/(a+2))-1)*|p.1|^(2*a+1) +
      |p.2|^(2*m-(m/(a+2))-2)*|p.1|^(a-(1 : ℝ)/2) +
      4*|p.2|^(3*m-2)*|p.1|^(a-(3 : ℝ)/2)) := by
  have hrpos : 0 < r p := by
    have H := lt_of_lt_of_le hU hRadius
    exact (mul_pos_iff.mp H).resolve_right (by intro h; linarith only [h.1,hC]) |>.2
  have hq2 : m/(a+2) ≤ m/2 := div_le_div_of_nonneg_left (by linarith) (by norm_num) (by linarith)
  have H := strip2J_thirdLapseSourceBound hu hw hsol hp hU
    (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
    (by positivity) (by positivity) hC hrpos hRadius hRu hD0 hR2 hFu hP1 hP2 hP3 hOmega hL1 hL2
  dsimp only at H ⊢
  rw [strip2J_thirdLapsePolynomial hU (abs_nonneg p.2) hm hq2] at H
  exact H

/-- STRIP2-CLOSE section 5.2: the exact third-lapse source is continuous
on the closed strip using only joint C3 scalar/log-lapse regularity. -/
theorem strip2J_thirdLapseSourceContinuous {Λ uIn uEnd wEnd : ℝ}
    {Ω r φ : ℝ × ℝ → ℝ}
    (hsol : IsDoubleNullSolution 3 Λ (strip2 uIn uEnd wEnd) Ω r φ) :
    let D := strip2 uIn uEnd wEnd
    let U := partialU D
    let V := partialV D
    let lΩ := fun q => Real.log (Ω q)
    ContinuousOn (fun p => -(U (V (V φ)) p*V φ p)-2*U (V φ) p*V (V φ) p-
        U φ p*V (V (V φ)) p+(Λ/2)*Ω p*(V (V lΩ) p+(V lΩ p)^2)) D := by
  let D := strip2 uIn uEnd wEnd
  let U := partialU D
  let V := partialV D
  let lΩ := fun q => Real.log (Ω q)
  obtain ⟨hf,hl,_⟩ := strip2G_regularity hsol
  have hD := hsol.2.1
  have hfu := contDiffOn_partialU (n := 2) hf hD
  have hfv := contDiffOn_partialV (n := 2) hf hD
  have hfvv := contDiffOn_partialV (n := 1) hfv hD
  have hfvvv := contDiffOn_partialV (n := 0) hfvv hD
  have hfuv := contDiffOn_partialU (n := 1) hfv hD
  have hfuvv := contDiffOn_partialU (n := 0) hfvv hD
  have hlv := contDiffOn_partialV (n := 2) hl hD
  have hlvv := contDiffOn_partialV (n := 1) hlv hD
  exact
    (((hfuvv.continuousOn.mul hfv.continuousOn).neg.sub
      ((hfuv.continuousOn.const_mul 2).mul hfvv.continuousOn)).sub
      (hfu.continuousOn.mul hfvvv.continuousOn)).add
      ((hsol.2.2.1.continuousOn.const_mul (Λ/2)).mul
        (hlvv.continuousOn.add (hlv.continuousOn.pow 2)))

/-- STRIP2-CLOSE section 5.2: integrate a continuous third-lapse
source with the complete majorant, retaining the exact lower endpoint. -/
theorem strip2J_thirdLapseIntegralEstimate {uIn uEnd wEnd u w a m K A : ℝ}
    {F : ℝ × ℝ → ℝ} (hEnd : uEnd < 0) (hU1 : |u| ≤ 1)
    (hp : (u,w) ∈ strip2 uIn uEnd wEnd) (hW1 : |w| ≤ 1)
    (hK : 1 ≤ K) (hA : 0 ≤ A) (ha : (3 : ℝ)/4 ≤ a) (hm : 4 ≤ m)
    (hwidth : |w|^(m/(a+2)) ≤ K*|uEnd|^((1 : ℝ)/2))
    (hFc : ContinuousOn F (strip2 uIn uEnd wEnd))
    (hsource : ∀ p ∈ strip2 uIn uEnd wEnd, |F p| ≤ A*(
      10*|p.1|^(3*a+2) +
      |p.2|^(m-3)*|p.1|^(-(3 : ℝ)/2) +
      2*|p.2|^(m-(m/(a+2))-2)*|p.1|^(a) +
      |p.2|^(2*m-2*(m/(a+2))-2)*|p.1|^(a) +
      3*|p.2|^(2*m-2)*|p.1|^(a-1) +
      |p.2|^(4*m-2)*|p.1|^(a-2) +
      |p.2|^(4*m-3)*|p.1|^(-3 : ℝ) +
      8*|p.2|^(m-1)*|p.1|^(2*a+(1 : ℝ)/2) +
      |p.2|^(5*m-3)*|p.1|^(-(7 : ℝ)/2) +
      3*|p.2|^(m-2)*|p.1|^(a-(1 : ℝ)/2) +
      2*|p.2|^(3*m-3)*|p.1|^(-(5 : ℝ)/2) +
      4*|p.2|^(2*m-1)*|p.1|^(2*a) +
      2*|p.2|^(2*m-3)*|p.1|^(-2 : ℝ) +
      3*|p.2|^(m-(m/(a+2))-1)*|p.1|^(2*a+1) +
      |p.2|^(2*m-(m/(a+2))-2)*|p.1|^(a-(1 : ℝ)/2) +
      4*|p.2|^(3*m-2)*|p.1|^(a-(3 : ℝ)/2))) :
    |∫ s in u..uEnd, F (s,w)| ≤
      192*A*K^5*(|u|^(3*a+3)+|w|^(m-2-m/(a+2))+|w|^(m-3)*|uEnd|^(-(1 : ℝ)/2)) := by
  let P := fun p : ℝ × ℝ =>
      10*|p.1|^(3*a+2) +
      |p.2|^(m-3)*|p.1|^(-(3 : ℝ)/2) +
      2*|p.2|^(m-(m/(a+2))-2)*|p.1|^(a) +
      |p.2|^(2*m-2*(m/(a+2))-2)*|p.1|^(a) +
      3*|p.2|^(2*m-2)*|p.1|^(a-1) +
      |p.2|^(4*m-2)*|p.1|^(a-2) +
      |p.2|^(4*m-3)*|p.1|^(-3 : ℝ) +
      8*|p.2|^(m-1)*|p.1|^(2*a+(1 : ℝ)/2) +
      |p.2|^(5*m-3)*|p.1|^(-(7 : ℝ)/2) +
      3*|p.2|^(m-2)*|p.1|^(a-(1 : ℝ)/2) +
      2*|p.2|^(3*m-3)*|p.1|^(-(5 : ℝ)/2) +
      4*|p.2|^(2*m-1)*|p.1|^(2*a) +
      2*|p.2|^(2*m-3)*|p.1|^(-2 : ℝ) +
      3*|p.2|^(m-(m/(a+2))-1)*|p.1|^(2*a+1) +
      |p.2|^(2*m-(m/(a+2))-2)*|p.1|^(a-(1 : ℝ)/2) +
      4*|p.2|^(3*m-2)*|p.1|^(a-(3 : ℝ)/2)
  let N := |u|^(3*a+3)+|w|^(m-2-m/(a+2))+|w|^(m-3)*|uEnd|^(-(1 : ℝ)/2)
  have hPi : IntervalIntegrable (fun s => P (s,w)) volume u uEnd :=
    strip2J_thirdLapsePolynomialIntegrable (W := |w|) (a := a) (m := m) hp.2.1 hEnd
  have HP : (∫ s in u..uEnd, P (s,w)) ≤ 192*K^5*N :=
    strip2J_thirdLapsePolynomialIntegral (W := |w|) (a := a) (m := m) (K := K) hp.2.1 hEnd hU1 (abs_nonneg w) hW1 hK ha hm hwidth
  have H := strip2_horizontalSourceIntegralBound (F := F) (P := P) (A := A) hp hFc hPi hA hsource HP
  calc
    _ ≤ A*(192*K^5*N) := H
    _ = _ := by ring

/-- Analytic J3 transport supporting STRIP2-J (STRIP2-CLOSE section 5.2):
derive the full weighted third-lapse bound from actual G rows and the
outgoing third-lapse datum. The source, mixed scalar jets, all sixteen
integrals and the retained lower endpoint are derived internally. The
standing nonnegative datum loss is kept explicitly, along with T^(-1/2).
This is not a claim that the source datum or full graph predecessors have
been realized for the Definition 6.2 construction. -/
theorem strip2J_thirdLapseBound {Λ uIn uEnd wEnd a m K C delta : ℝ}
    {Ω r φ : ℝ × ℝ → ℝ}
    (hu : uIn < uEnd) (hEnd : uEnd < 0) (hw : wEnd < 0)
    (hIn1 : |uIn| ≤ 1) (hWe1 : |wEnd| ≤ 1)
    (hsol : IsDoubleNullSolution 3 Λ (strip2 uIn uEnd wEnd) Ω r φ)
    (ha : (3 : ℝ)/4 ≤ a) (hm : 4 ≤ m) (hK : 1 ≤ K) (hC : 1 ≤ C) (hd : 0 ≤ delta)
    (hwidth : |wEnd|^(m/(a+2)) ≤ K*|uEnd|^((1 : ℝ)/2))
    (hRadius : ∀ p ∈ strip2 uIn uEnd wEnd, |p.1| ≤ C*r p)
    (hRu : ∀ p ∈ strip2 uIn uEnd wEnd, |partialU (strip2 uIn uEnd wEnd) r p| ≤ C)
    (hD0 : ∀ p ∈ strip2 uIn uEnd wEnd, |partialV (strip2 uIn uEnd wEnd) r p| ≤ C*(|p.1|^(a+2)+|p.2|^(2*m-1)))
    (hR2 : ∀ p ∈ strip2 uIn uEnd wEnd, |partialV (strip2 uIn uEnd wEnd) (partialV (strip2 uIn uEnd wEnd) r) p| ≤ C*(|p.1|^(2*a+3)+|p.1|^(a+2)*|p.2|^(m-1-m/(a+2))+|p.2|^(2*m-2)))
    (hFu : ∀ p ∈ strip2 uIn uEnd wEnd, |partialU (strip2 uIn uEnd wEnd) φ p| ≤ C*|p.1|^(-1 : ℝ))
    (hP1 : ∀ p ∈ strip2 uIn uEnd wEnd, |partialV (strip2 uIn uEnd wEnd) φ p| ≤ C*(|p.1|^(a+1)+|p.2|^(m-1)*|p.1|^(-(1 : ℝ)/2)))
    (hP2 : ∀ p ∈ strip2 uIn uEnd wEnd, |partialV (strip2 uIn uEnd wEnd) (partialV (strip2 uIn uEnd wEnd) φ) p| ≤ C*(|p.1|^(2*a+2)+|p.2|^(m-2)*|p.1|^(-(1 : ℝ)/2)))
    (hP3 : ∀ p ∈ strip2 uIn uEnd wEnd, |partialV (strip2 uIn uEnd wEnd) (partialV (strip2 uIn uEnd wEnd) (partialV (strip2 uIn uEnd wEnd) φ)) p| ≤ C*(|p.1|^(3*a+3)+|p.2|^(m-3)*|p.1|^(-(1 : ℝ)/2)+|p.2|^(m-2-m/(a+2))*|p.1|^(a+1)))
    (hOmega : ∀ p ∈ strip2 uIn uEnd wEnd, |Ω p| ≤ C*|p.1|^a)
    (hL1 : ∀ p ∈ strip2 uIn uEnd wEnd, |partialV (strip2 uIn uEnd wEnd) (fun q => Real.log (Ω q)) p| ≤ C*(|p.1|^(a+1)+|p.2|^(m-1-m/(a+2))))
    (hL2 : ∀ p ∈ strip2 uIn uEnd wEnd, |partialV (strip2 uIn uEnd wEnd) (partialV (strip2 uIn uEnd wEnd) (fun q => Real.log (Ω q))) p| ≤ C*(|p.1|^(2*a+2)+|p.2|^(m-2-m/(a+2))))
    (hDatum : ∀ w ∈ Icc wEnd 0,
      |partialV (strip2 uIn uEnd wEnd) (partialV (strip2 uIn uEnd wEnd) (partialV (strip2 uIn uEnd wEnd) (fun q => Real.log (Ω q)))) (uEnd,w)| ≤
        C*|uEnd|^(-delta)*(|uEnd|^(3*a+3)+|w|^(m-2-m/(a+2))+|w|^(m-3)*|uEnd|^(-(1 : ℝ)/2))) :
    ∀ p ∈ strip2 uIn uEnd wEnd,
      |partialV (strip2 uIn uEnd wEnd) (partialV (strip2 uIn uEnd wEnd) (partialV (strip2 uIn uEnd wEnd) (fun q => Real.log (Ω q)))) p| ≤
        (C+768*(1+|Λ|)*C^6*K^5)*|uEnd|^(-delta)*
          (|p.1|^(3*a+3)+|p.2|^(m-2-m/(a+2))+|p.2|^(m-3)*|uEnd|^(-(1 : ℝ)/2)) := by
  let D := strip2 uIn uEnd wEnd
  let U := partialU D
  let V := partialV D
  let lΩ := fun q => Real.log (Ω q)
  let F := fun p => -(U (V (V φ)) p*V φ p)-2*U (V φ) p*V (V φ) p-
    U φ p*V (V (V φ)) p+(Λ/2)*Ω p*(V (V lΩ) p+(V lΩ p)^2)
  let P := fun p : ℝ × ℝ =>
      10*|p.1|^(3*a+2) +
      |p.2|^(m-3)*|p.1|^(-(3 : ℝ)/2) +
      2*|p.2|^(m-(m/(a+2))-2)*|p.1|^(a) +
      |p.2|^(2*m-2*(m/(a+2))-2)*|p.1|^(a) +
      3*|p.2|^(2*m-2)*|p.1|^(a-1) +
      |p.2|^(4*m-2)*|p.1|^(a-2) +
      |p.2|^(4*m-3)*|p.1|^(-3 : ℝ) +
      8*|p.2|^(m-1)*|p.1|^(2*a+(1 : ℝ)/2) +
      |p.2|^(5*m-3)*|p.1|^(-(7 : ℝ)/2) +
      3*|p.2|^(m-2)*|p.1|^(a-(1 : ℝ)/2) +
      2*|p.2|^(3*m-3)*|p.1|^(-(5 : ℝ)/2) +
      4*|p.2|^(2*m-1)*|p.1|^(2*a) +
      2*|p.2|^(2*m-3)*|p.1|^(-2 : ℝ) +
      3*|p.2|^(m-(m/(a+2))-1)*|p.1|^(2*a+1) +
      |p.2|^(2*m-(m/(a+2))-2)*|p.1|^(a-(1 : ℝ)/2) +
      4*|p.2|^(3*m-2)*|p.1|^(a-(3 : ℝ)/2)
  let M := 4*(1+|Λ|)*C^6
  have hC0 : 0 ≤ C := by linarith only [hC]
  have hM : 0 ≤ M := by dsimp only [M]; positivity
  have hT : 0 < |uEnd| := abs_pos.mpr hEnd.ne
  have hU (p : ℝ × ℝ) (hp : p ∈ D) : 0 < |p.1| := abs_pos.mpr (hp.2.1.trans_lt hEnd).ne
  have hU1 (p : ℝ × ℝ) (hp : p ∈ D) : |p.1| ≤ 1 := by
    have HI := hIn1
    rw [abs_of_neg (hu.trans hEnd)] at HI
    rw [abs_of_neg (hp.2.1.trans_lt hEnd)]
    linarith only [hp.1,HI]
  have hsource : ∀ p ∈ D, |F p| ≤ M*P p := by
    intro p hp
    have H := strip2J_thirdLapseWeightedSource hu hw hsol hp (hU p hp) ha hm hC
      (hRadius p hp) (hRu p hp) (hD0 p hp) (hR2 p hp) (hFu p hp)
      (hP1 p hp) (hP2 p hp) (hP3 p hp) (hOmega p hp) (hL1 p hp) (hL2 p hp)
    dsimp only at H
    rw [strip2J_lapseSource hu hw hsol hp] at H
    exact H
  have hFc : ContinuousOn F D := strip2J_thirdLapseSourceContinuous hsol
  rintro ⟨u,w⟩ hp
  have hW : |w| ≤ |wEnd| := by
    rw [abs_of_nonpos hp.2.2.2,abs_of_neg hw]
    linarith only [hp.2.2.1]
  have hWid := (Real.rpow_le_rpow (abs_nonneg w) hW (by positivity : 0 ≤ m/(a+2))).trans hwidth
  let N := |u|^(3*a+3)+|w|^(m-2-m/(a+2))+|w|^(m-3)*|uEnd|^(-(1 : ℝ)/2)
  have hN : 0 ≤ N := by dsimp only [N]; positivity
  have HI := strip2J_thirdLapseIntegralEstimate hEnd (hU1 _ hp) hp (hW.trans hWe1)
    hK hM ha hm hWid hFc hsource
  change |∫ s in u..uEnd, F (s,w)| ≤ 192*M*K^5*N at HI
  have hTU : |uEnd| ≤ |u| := by
    rw [abs_of_neg hEnd,abs_of_neg (hp.2.1.trans_lt hEnd)]
    linarith only [hp.2.1]
  have hT1 : |uEnd| ≤ 1 := hTU.trans (hU1 _ hp)
  have hLoss : 1 ≤ |uEnd|^(-delta) := Real.one_le_rpow_of_pos_of_le_one_of_nonpos hT hT1 (neg_nonpos.mpr hd)
  have HD : |V (V (V lΩ)) (uEnd,w)| ≤ C*|uEnd|^(-delta)*N := by
    have H := hDatum w hp.2.2
    have Htime := Real.rpow_le_rpow hT.le hTU (by linarith : 0 ≤ 3*a+3)
    have HN : |uEnd|^(3*a+3)+|w|^(m-2-m/(a+2))+|w|^(m-3)*|uEnd|^(-(1 : ℝ)/2) ≤ N := by
      dsimp only [N]
      linarith only [Htime]
    exact H.trans (mul_le_mul_of_nonneg_left HN (by positivity : 0 ≤ C*|uEnd|^(-delta)))
  have HI' : |∫ s in u..uEnd, F (s,w)| ≤ 192*M*K^5*|uEnd|^(-delta)*N := by
    have HMN : 0 ≤ 192*M*K^5*N := by positivity
    have HE := mul_le_mul_of_nonneg_left hLoss HMN
    nlinarith only [HI,HE]
  have H := strip2J_lapseIntegral hu hw hsol hp
  change V (V (V lΩ)) (u,w) = V (V (V lΩ)) (uEnd,w)-∫ s in u..uEnd, F (s,w) at H
  have HT := abs_sub (V (V (V lΩ)) (uEnd,w)) (∫ s in u..uEnd, F (s,w))
  have Hbound : |V (V (V lΩ)) (u,w)| ≤ (C+192*M*K^5)*|uEnd|^(-delta)*N := by
    rw [H]
    nlinarith only [HT,HD,HI']
  convert Hbound using 1
  dsimp only [M,N]
  ring

end CriticalCollapse.RrChainD
