module

public import CriticalCollapse.Proofs.RrChainD.SecondLapseAlgebra
public import CriticalCollapse.Proofs.RrChainD.SecondLapseWeights

@[expose] public section
namespace CriticalCollapse.RrChainD
open Set Rrx294 DoubleNull MeasureTheory

/-- Graph node STRIP2-G (STRIP2-CLOSE section 4.4, L.2715): the
second logarithmic-lapse bound follows from the actual restarted
transport, the first radius/scalar/lapse rows, G3 and the complete
outgoing datum. Every mixed scalar source and every time integral is
derived internally. Constants are explicit before both cone scales. -/
theorem strip2G_secondLapseBound {Λ uIn uEnd wEnd a m K C : ℝ}
    {Ω r φ : ℝ × ℝ → ℝ}
    (hu : uIn < uEnd) (hEnd : uEnd < 0) (hw : wEnd < 0)
    (hIn1 : |uIn| ≤ 1) (hWe1 : |wEnd| ≤ 1)
    (hsol : IsDoubleNullSolution 3 Λ (strip2 uIn uEnd wEnd) Ω r φ)
    (ha : (3 : ℝ)/4 ≤ a) (hm : 4 ≤ m) (hK : 1 ≤ K) (hC : 1 ≤ C)
    (hrpos : ∀ p ∈ strip2 uIn uEnd wEnd, 0 < r p)
    (hwidth : |wEnd|^(m/(a+2)) ≤ K*|uEnd|^((1 : ℝ)/2))
    (hRadius : ∀ p ∈ strip2 uIn uEnd wEnd, |p.1| ≤ C*r p)
    (hRu : ∀ p ∈ strip2 uIn uEnd wEnd, |partialU (strip2 uIn uEnd wEnd) r p| ≤ C)
    (hRv : ∀ p ∈ strip2 uIn uEnd wEnd,
      |partialV (strip2 uIn uEnd wEnd) r p| ≤ C*(|p.1|^(a+2)+|p.2|^(2*m-1)))
    (hFu : ∀ p ∈ strip2 uIn uEnd wEnd,
      |partialU (strip2 uIn uEnd wEnd) φ p| ≤ C*|p.1|^(-1 : ℝ))
    (hFv : ∀ p ∈ strip2 uIn uEnd wEnd,
      |partialV (strip2 uIn uEnd wEnd) φ p| ≤ C*(|p.1|^(a+1)+|p.2|^(m-1)*|p.1|^(-(1 : ℝ)/2)))
    (hFvv : ∀ p ∈ strip2 uIn uEnd wEnd,
      |partialV (strip2 uIn uEnd wEnd) (partialV (strip2 uIn uEnd wEnd) φ) p| ≤
        C*(|p.1|^(2*a+2)+|p.2|^(m-2)*|p.1|^(-(1 : ℝ)/2)))
    (hOmega : ∀ p ∈ strip2 uIn uEnd wEnd, Ω p ≤ C*|p.1|^a)
    (hL1 : ∀ p ∈ strip2 uIn uEnd wEnd,
      |partialV (strip2 uIn uEnd wEnd) (fun q => Real.log (Ω q)) p| ≤
        C*(|p.1|^(a+1)+|p.2|^(m-1-m/(a+2))))
    (hDatum : ∀ w ∈ Icc wEnd 0,
      |partialV (strip2 uIn uEnd wEnd) (partialV (strip2 uIn uEnd wEnd) (fun p => Real.log (Ω p))) (uEnd,w)| ≤
        C*(|uEnd|^(2*a+2)+|w|^(m-2-m/(a+2)))) :
    ∀ p ∈ strip2 uIn uEnd wEnd,
      |partialV (strip2 uIn uEnd wEnd) (partialV (strip2 uIn uEnd wEnd) (fun p => Real.log (Ω p))) p| ≤
        (C+10*(1+|Λ|)*C^4*K^3)*(|p.1|^(2*a+2)+|p.2|^(m-2-m/(a+2))) := by
  let D := strip2 uIn uEnd wEnd
  let F := fun p => -(partialU D (partialV D φ) p*partialV D φ p)-
    partialU D φ p*partialV D (partialV D φ) p+(Λ/2)*Ω p*partialV D (fun q => Real.log (Ω q)) p
  let P := fun p : ℝ × ℝ =>
    4*|p.1|^(2*a+1)+3*|p.2|^(m-1)*|p.1|^(a-(1 : ℝ)/2)+|p.2|^(2*m-2)*|p.1|^(-2 : ℝ)+
    |p.2|^(2*m-1)*|p.1|^(a-1)+|p.2|^(3*m-2)*|p.1|^(-(5 : ℝ)/2)+
    |p.2|^(m-2)*|p.1|^(-(3 : ℝ)/2)+|p.2|^(m-1-m/(a+2))*|p.1|^a
  let M := (1+|Λ|)*C^4
  have hC0 : 0 ≤ C := by linarith
  have hM : 0 ≤ M := by dsimp [M]; positivity
  have hC24 : C^2 ≤ C^4 := pow_le_pow_right₀ hC (by norm_num : 2 ≤ (4 : ℕ))
  have hCM : C^4 ≤ M := by dsimp [M]; nlinarith only [mul_nonneg (abs_nonneg Λ) (pow_nonneg hC0 4)]
  have hCM2 := hC24.trans hCM
  have hCM3 : |Λ| *C^2 ≤ M := by
    have H := mul_le_mul_of_nonneg_left hC24 (abs_nonneg Λ)
    dsimp [M]
    nlinarith only [H,pow_nonneg hC0 4]
  have hsource : ∀ p ∈ D, |F p| ≤ M*P p := by
    intro p hp
    let U := |p.1|
    let W := |p.2|
    let D0 := U^(a+2)+W^(2*m-1)
    let P1 := U^(a+1)+W^(m-1)*U^(-(1 : ℝ)/2)
    let P2 := U^(2*a+2)+W^(m-2)*U^(-(1 : ℝ)/2)
    let L1 := U^(a+1)+W^(m-1-m/(a+2))
    let Q := U^(-1 : ℝ)*P1+D0*U^(-2 : ℝ)
    have hU : 0 < U := abs_pos.mpr (hp.2.1.trans_lt hEnd).ne
    have hQ : 0 ≤ Q := by dsimp [Q,P1,D0,U,W]; positivity
    have hP1 : 0 ≤ P1 := by dsimp [P1,U,W]; positivity
    have hP2 : 0 ≤ P2 := by dsimp [P2,U,W]; positivity
    have hL1p : 0 ≤ L1 := by dsimp [L1,U,W]; positivity
    have Huv := strip2G_scalarMixedBound (R := D0) hsol hp hU (by dsimp [D0,U,W]; positivity)
      hP1 hC0 (hrpos p hp) (hRadius p hp) (hRu p hp) (hRv p hp) (hFu p hp) (hFv p hp)
    change |partialU D (partialV D φ) p| ≤ C^3*Q at Huv
    have E1 : |partialU D (partialV D φ) p*partialV D φ p| ≤ M*(Q*P1) := by
      rw [abs_mul]
      have E := mul_le_mul Huv (hFv p hp) (abs_nonneg _) (by positivity)
      change |partialU D (partialV D φ) p| *|partialV D φ p| ≤ (C^3*Q)*(C*P1) at E
      have E' : |partialU D (partialV D φ) p| *|partialV D φ p| ≤ C^4*(Q*P1) := by
        nlinarith only [E]
      exact E'.trans (mul_le_mul_of_nonneg_right hCM (mul_nonneg hQ hP1))
    have E2 : |partialU D φ p*partialV D (partialV D φ) p| ≤ M*(U^(-1 : ℝ)*P2) := by
      rw [abs_mul]
      have E := mul_le_mul (hFu p hp) (hFvv p hp) (abs_nonneg _) (by positivity)
      change |partialU D φ p| *|partialV D (partialV D φ) p| ≤ (C*U^(-1 : ℝ))*(C*P2) at E
      have E' : |partialU D φ p| *|partialV D (partialV D φ) p| ≤ C^2*(U^(-1 : ℝ)*P2) := by
        nlinarith only [E]
      exact E'.trans (mul_le_mul_of_nonneg_right hCM2 (by positivity))
    have E3 : |(Λ/2)*Ω p*partialV D (fun q => Real.log (Ω q)) p| ≤ M*(U^a*L1) := by
      simp only [abs_mul,abs_div,abs_of_pos (hsol.2.2.2.2.2.1 p hp),abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      have E := mul_le_mul (hOmega p hp) (hL1 p hp) (abs_nonneg _) (by positivity)
      change Ω p*|partialV D (fun q => Real.log (Ω q)) p| ≤ (C*U^a)*(C*L1) at E
      have E' : |Λ|/2*Ω p*|partialV D (fun q => Real.log (Ω q)) p| ≤ |Λ| *C^2*(U^a*L1) := by
        have H := mul_le_mul_of_nonneg_left E (abs_nonneg Λ)
        have H0 : 0 ≤ |Λ| *Ω p*|partialV D (fun q => Real.log (Ω q)) p| := by
          have HO := hsol.2.2.2.2.2.1 p hp
          positivity
        nlinarith only [H,H0]
      exact E'.trans (mul_le_mul_of_nonneg_right hCM3 (by positivity))
    have HT := abs_add_le
      (-(partialU D (partialV D φ) p*partialV D φ p)-partialU D φ p*partialV D (partialV D φ) p)
      ((Λ/2)*Ω p*partialV D (fun q => Real.log (Ω q)) p)
    have HS := abs_sub (-(partialU D (partialV D φ) p*partialV D φ p))
      (partialU D φ p*partialV D (partialV D φ) p)
    rw [abs_neg] at HS
    have EP : Q*P1+U^(-1 : ℝ)*P2+U^a*L1 = P p := by
      dsimp only [Q,P1,P2,D0,L1,P,U,W]
      calc
        _ = |p.1|^(-1 : ℝ)*(|p.1|^(a+1)+|p.2|^(m-1)*|p.1|^(-(1 : ℝ)/2))^2+
          (|p.1|^(a+2)+|p.2|^(2*m-1))*|p.1|^(-2 : ℝ)*(|p.1|^(a+1)+|p.2|^(m-1)*|p.1|^(-(1 : ℝ)/2))+
          |p.1|^(-1 : ℝ)*(|p.1|^(2*a+2)+|p.2|^(m-2)*|p.1|^(-(1 : ℝ)/2))+
          |p.1|^a*(|p.1|^(a+1)+|p.2|^(m-1-m/(a+2))) := by ring
        _ = _ := strip2G_secondLapsePolynomial hU (abs_nonneg p.2) hm
    dsimp only [F]
    nlinarith only [E1,E2,E3,HT,HS,congrArg (fun t => M*t) EP]
  intro p hp
  rcases p with ⟨u,w⟩
  have hU1 : |u| ≤ 1 := by
    have H := hIn1
    rw [abs_of_neg (hu.trans hEnd)] at H
    rw [abs_of_neg (hp.2.1.trans_lt hEnd)]
    linarith only [hp.1,H]
  have hTU : |uEnd| ≤ |u| := by
    rw [abs_of_neg hEnd,abs_of_neg (hp.2.1.trans_lt hEnd)]
    linarith only [hp.2.1]
  have hW : |w| ≤ |wEnd| := by rw [abs_of_nonpos hp.2.2.2,abs_of_neg hw]; linarith only [hp.2.2.1]
  have hwid := (Real.rpow_le_rpow (abs_nonneg w) hW
    (by positivity : 0 ≤ m/(a+2))).trans hwidth
  have hPi : IntervalIntegrable (fun s => P (s,w)) volume u uEnd :=
    (((((((strip2_powerIntegrable hp.2.1 hEnd (2*a+1)).const_mul 4).add
      ((strip2_powerIntegrable hp.2.1 hEnd (a-(1 : ℝ)/2)).const_mul (3*|w|^(m-1)))).add
      ((strip2_powerIntegrable hp.2.1 hEnd (-2 : ℝ)).const_mul (|w|^(2*m-2)))).add
      ((strip2_powerIntegrable hp.2.1 hEnd (a-1)).const_mul (|w|^(2*m-1)))).add
      ((strip2_powerIntegrable hp.2.1 hEnd (-(5 : ℝ)/2)).const_mul (|w|^(3*m-2)))).add
      ((strip2_powerIntegrable hp.2.1 hEnd (-(3 : ℝ)/2)).const_mul (|w|^(m-2)))).add
      ((strip2_powerIntegrable hp.2.1 hEnd a).const_mul (|w|^(m-1-m/(a+2))))
  have hD := hsol.2.1
  have hf := hsol.2.2.2.2.1
  obtain ⟨_,hl,_⟩ := strip2G_regularity hsol
  have hFcont : ContinuousOn F D :=
    (((contDiffOn_partialU (n := 1) (contDiffOn_partialV (n := 2) hf hD) hD).continuousOn.mul
      (contDiffOn_partialV (n := 2) hf hD).continuousOn).neg.sub
      ((contDiffOn_partialU (n := 2) hf hD).continuousOn.mul
        (contDiffOn_partialV (n := 1) (contDiffOn_partialV (n := 2) hf hD) hD).continuousOn)).add
      ((hsol.2.2.1.continuousOn.const_mul (Λ/2)).mul (contDiffOn_partialV (n := 2) hl hD).continuousOn)
  have hmap : MapsTo (fun s => (s,w)) (Icc u uEnd) D := by
    intro s hs
    exact ⟨hp.1.trans hs.1,hs.2,hp.2.2⟩
  have hFi : IntervalIntegrable (fun s => F (s,w)) volume u uEnd := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hp.2.1]
    exact hFcont.comp (continuousOn_id.prodMk continuousOn_const) hmap
  have HI : |∫ s in u..uEnd, F (s,w)| ≤
      10*M*K^3*(|u|^(2*a+2)+|w|^(m-2-m/(a+2))) := by
    calc
      _ ≤ ∫ s in u..uEnd, |F (s,w)| := intervalIntegral.abs_integral_le_integral_abs hp.2.1
      _ ≤ ∫ s in u..uEnd, M*P (s,w) := intervalIntegral.integral_mono_on hp.2.1 hFi.abs
        (hPi.const_mul M) (fun s hs => hsource (s,w) (hmap hs))
      _ = M*(∫ s in u..uEnd, P (s,w)) := intervalIntegral.integral_const_mul _ _
      _ ≤ _ := by
        have H := mul_le_mul_of_nonneg_left
          (strip2G_secondLapsePolynomialIntegral hp.2.1 hEnd hU1 (abs_nonneg w) (hW.trans hWe1) hK ha hm hwid) hM
        dsimp only [P]
        nlinarith only [H]
  have HE := strip2G_secondLapseIntegral hu hw hsol hp
  change partialV D (partialV D (fun q => Real.log (Ω q))) (u,w) =
    partialV D (partialV D (fun q => Real.log (Ω q))) (uEnd,w)-∫ s in u..uEnd, F (s,w) at HE
  rw [HE]
  have HT := abs_sub (partialV D (partialV D (fun q => Real.log (Ω q))) (uEnd,w)) (∫ s in u..uEnd, F (s,w))
  have HD := (hDatum w hp.2.2).trans
    (by gcongr : C*(|uEnd|^(2*a+2)+|w|^(m-2-m/(a+2))) ≤ C*(|u|^(2*a+2)+|w|^(m-2-m/(a+2))))
  dsimp only [M] at HI
  nlinarith only [HT,HD,HI]

end CriticalCollapse.RrChainD
