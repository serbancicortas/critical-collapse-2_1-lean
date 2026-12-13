module

public import CriticalCollapse.Proofs.RrChainD.ScalarThirdData
public import CriticalCollapse.Proofs.RrChainD.ScalarThirdAnalytic

@[expose] public section
namespace CriticalCollapse.RrChainD
open Set Rrx294 DoubleNull MeasureTheory

/-- Graph node STRIP2-G (STRIP2-CLOSE section 4.5, G4-phi): the full
weighted third scalar estimate follows from the actual twice restarted
transport, the lower G0--G3/S1 rows, G4-r and the allowed outgoing third
scalar datum. All mixed jets, source weights, integral bounds, radius
corrections and datum bounds are derived internally. The coefficient
is independent of both cone scales and the closed zero edge is included. -/
theorem strip2G_scalarThirdBound {Λ uIn uEnd wEnd a m K C : ℝ}
    {Ω r φ : ℝ × ℝ → ℝ}
    (hu : uIn < uEnd) (hEnd : uEnd < 0) (hw : wEnd < 0)
    (hIn1 : |uIn| ≤ 1) (hWe1 : |wEnd| ≤ 1)
    (hsol : IsDoubleNullSolution 3 Λ (strip2 uIn uEnd wEnd) Ω r φ)
    (ha : (3 : ℝ)/4 ≤ a) (hm : 4 ≤ m) (hK : 1 ≤ K) (hC : 1 ≤ C)
    (hrpos : ∀ p ∈ strip2 uIn uEnd wEnd, 0 < r p)
    (hwidth : |wEnd|^(m/(a+2)) ≤ K*|uEnd|^((1 : ℝ)/2))
    (hRadius : ∀ p ∈ strip2 uIn uEnd wEnd, |p.1| ≤ C*r p)
    (hrsize : ∀ p ∈ strip2 uIn uEnd wEnd, r p ≤ C*|p.1|)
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
    (hDatum : ∀ w ∈ Icc wEnd 0,
      |partialV (strip2 uIn uEnd wEnd) (partialV (strip2 uIn uEnd wEnd) (partialV (strip2 uIn uEnd wEnd) φ)) (uEnd,w)| ≤
        C*(|uEnd|^(3*a+3)+|w|^(m-3)*|uEnd|^(-(1 : ℝ)/2)+|w|^(m-2-m/(a+2))*|uEnd|^(a+1))) :
    ∀ p ∈ strip2 uIn uEnd wEnd,
      |partialV (strip2 uIn uEnd wEnd) (partialV (strip2 uIn uEnd wEnd) (partialV (strip2 uIn uEnd wEnd) φ)) p| ≤
        C*(C^2+80*C^6*K^5+320*(1+|Λ|)*C^9*K^5)*
          (|p.1|^(3*a+3)+|p.2|^(m-3)*|p.1|^(-(1 : ℝ)/2)+|p.2|^(m-2-m/(a+2))*|p.1|^(a+1)) := by
  let D := strip2 uIn uEnd wEnd
  let U := partialU D
  let V := partialV D
  let X := V (V (fun q => Real.sqrt (r q)*V φ q))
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
  let B := C^2+40*C^6*K^5+320*(1+|Λ|)*C^9*K^5
  have hC0 : 0 ≤ C := by linarith
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hT : 0 < |uEnd| := abs_pos.mpr hEnd.ne
  have hU1 (p : ℝ × ℝ) (hp : p ∈ D) : |p.1| ≤ 1 := by
    have H := hIn1
    rw [abs_of_neg (hu.trans hEnd)] at H
    rw [abs_of_neg (hp.2.1.trans_lt hEnd)]
    linarith only [hp.1,H]
  have hT1 : |uEnd| ≤ 1 := hU1 (uEnd,0) ⟨hu.le,le_rfl,hw.le,le_rfl⟩
  have hsource : ∀ p ∈ D, |F p| ≤ (2*(1+|Λ|)*C^9)*P p :=
    strip2G_scalarThirdWeightedSource hu hEnd hw hsol ha hm hC hrpos
      hRadius hRu hRv hRvv hRvvv hFu hFv hFvv hOmega
  have hD := hsol.2.1
  obtain ⟨hf,_,hr⟩ := strip2G_regularity hsol
  have hS : ContDiffOn ℝ 2 (fun q => Real.sqrt (r q)) D :=
    (hr.of_le (by norm_num)).sqrt (fun q hq => (hrpos q hq).ne')
  have hfu : ContDiffOn ℝ 2 (U φ) D := contDiffOn_partialU (n := 2) hf hD
  have hrv : ContDiffOn ℝ 2 (V r) D :=
    (contDiffOn_partialV (n := 3) hr hD).of_le (by norm_num)
  have hg : ContDiffOn ℝ 2 g D :=
    (hrv.mul hfu).neg.div (contDiffOn_const.mul hS)
      (fun q hq => mul_ne_zero (by norm_num) (Real.sqrt_pos.mpr (hrpos q hq)).ne')
  have hFcont : ContinuousOn F D :=
    (contDiffOn_partialV (n := 0) (contDiffOn_partialV (n := 1) hg hD) hD).continuousOn
  rintro ⟨u,w⟩ hp
  let N := |u|^(3*a+(7 : ℝ)/2)+|w|^(m-3)+|w|^(m-2-m/(a+2))*|u|^(a+(3 : ℝ)/2)
  have hUp : 0 < |u| := abs_pos.mpr (hp.2.1.trans_lt hEnd).ne
  have hTU : |uEnd| ≤ |u| := by
    rw [abs_of_neg hEnd,abs_of_neg (hp.2.1.trans_lt hEnd)]
    linarith only [hp.2.1]
  have hW : |w| ≤ |wEnd| := by rw [abs_of_nonpos hp.2.2.2,abs_of_neg hw]; linarith only [hp.2.2.1]
  have hWid := (Real.rpow_le_rpow (abs_nonneg w) hW
    (by positivity : 0 ≤ m/(a+2))).trans hwidth
  have HI : |∫ s in u..uEnd, F (s,w)| ≤ 320*(1+|Λ|)*C^9*K^5*N := by
    have H := strip2G_scalarThirdIntegralEstimate hEnd (hU1 (u,w) hp) hp
      (hW.trans hWe1) hK (by positivity : 0 ≤ 2*(1+|Λ|)*C^9) ha hm hWid hFcont hsource
    convert H using 1
    ring
  have hpe : (uEnd,w) ∈ D := ⟨hu.le,le_rfl,hp.2.2⟩
  have HD := strip2G_scalarThirdDatum hsol hrpos hpe hT hT1 (abs_nonneg w) (hW.trans hWe1)
    hK hC ha hm hWid (hRadius _ hpe) (hrsize _ hpe) (hRv _ hpe) (hRvv _ hpe)
    (hFv _ hpe) (hFvv _ hpe) (hDatum w hp.2.2)
  have HD' : |X (uEnd,w)| ≤ (C^2+40*C^6*K^5)*N := HD.trans (by
    dsimp only [N]
    gcongr)
  have HX : |X (u,w)| ≤ B*N := by
    have HE := strip2G_scalarThirdIntegral hu hw hsol hrpos hp
    change X (u,w) = X (uEnd,w)-∫ s in u..uEnd, F (s,w) at HE
    rw [HE]
    apply (abs_sub _ _).trans
    convert add_le_add HD' HI using 1
    dsimp only [B]
    ring
  have hWidthU := hWid.trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow hT.le hTU (by norm_num : (0 : ℝ) ≤ 1/2)) (by linarith : 0 ≤ K))
  have HC := strip2G_scalarThirdCorrection hsol hrpos hp hUp (hU1 (u,w) hp)
    (abs_nonneg w) (hW.trans hWe1) hK hC ha hm hWidthU
    (hRadius _ hp) (hRv _ hp) (hRvv _ hp) (hFv _ hp) (hFvv _ hp)
  let Q := V r (u,w)/Real.sqrt (r (u,w))*V (V φ) (u,w)+
    (V (V r) (u,w)/(2*Real.sqrt (r (u,w)))-(V r (u,w))^2/(4*(Real.sqrt (r (u,w)))^3))*V φ (u,w)
  have Hcorr : |Q| ≤ 40*C^6*K^5*N := HC
  have Hjet := strip2G_scalarThirdJet hsol hrpos hp
  have HE : Real.sqrt (r (u,w))*V (V (V φ)) (u,w) = X (u,w)-Q := by
    change X (u,w) = Real.sqrt (r (u,w))*V (V (V φ)) (u,w)+
      V r (u,w)/Real.sqrt (r (u,w))*V (V φ) (u,w)+
      (V (V r) (u,w)/(2*Real.sqrt (r (u,w)))-(V r (u,w))^2/(4*(Real.sqrt (r (u,w)))^3))*V φ (u,w) at Hjet
    dsimp only [Q]
    linarith only [Hjet]
  have Hsqrt : |Real.sqrt (r (u,w))*V (V (V φ)) (u,w)| ≤ (B+40*C^6*K^5)*N := by
    rw [HE]
    apply (abs_sub _ _).trans
    convert add_le_add HX Hcorr using 1
    ring
  have hSpos : 0 < Real.sqrt (r (u,w)) := Real.sqrt_pos.mpr (hrpos _ hp)
  have hSInv := strip2G_inverseSqrtRadius hUp (hrpos _ hp) hC (hRadius _ hp)
  have HinvN : |u|^(-(1 : ℝ)/2)*N =
      |u|^(3*a+3)+|w|^(m-3)*|u|^(-(1 : ℝ)/2)+|w|^(m-2-m/(a+2))*|u|^(a+1) := by
    have HW := strip2G_scalarThirdWeightIdentity (W := |w|) (a := a) (m := m) hUp
    have HE : |u|^(-(1 : ℝ)/2)*Real.sqrt |u| = 1 := by
      rw [Real.sqrt_eq_rpow,← Real.rpow_add hUp]; norm_num
    dsimp only [N]
    rw [← HW,← mul_assoc,HE,one_mul]
  calc
    |V (V (V φ)) (u,w)| = (Real.sqrt (r (u,w)))⁻¹*|Real.sqrt (r (u,w))*V (V (V φ)) (u,w)| := by
      rw [abs_mul,abs_of_pos hSpos,← mul_assoc,inv_mul_cancel₀ hSpos.ne',one_mul]
    _ ≤ (C*|u|^(-(1 : ℝ)/2))*((B+40*C^6*K^5)*N) :=
      mul_le_mul hSInv Hsqrt (abs_nonneg _) (by positivity)
    _ = C*(C^2+80*C^6*K^5+320*(1+|Λ|)*C^9*K^5)*
        (|u|^(3*a+3)+|w|^(m-3)*|u|^(-(1 : ℝ)/2)+|w|^(m-2-m/(a+2))*|u|^(a+1)) := by
      rw [← HinvN]
      dsimp only [B]
      ring

end CriticalCollapse.RrChainD
