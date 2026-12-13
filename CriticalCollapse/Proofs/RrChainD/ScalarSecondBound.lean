module

public import CriticalCollapse.Proofs.RrChainD.ScalarSecondData

@[expose] public section
namespace CriticalCollapse.RrChainD
open Set Rrx294 DoubleNull MeasureTheory

/-- Graph node STRIP2-G (STRIP2-CLOSE section 4.4, G3): the full
weighted second scalar estimate follows from the actual restarted
transport, G0/G1/S1/G2 and the allowed first/second outgoing scalar
data. No second scalar bound, differentiated-source bound or initial
square-root-jet estimate is assumed. The coefficient is independent of
both cone scales and the zero outgoing edge is included. -/
theorem strip2G_scalarSecondBound {Λ uIn uEnd wEnd a m K C : ℝ}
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
    (hFu : ∀ p ∈ strip2 uIn uEnd wEnd,
      |partialU (strip2 uIn uEnd wEnd) φ p| ≤ C*|p.1|^(-1 : ℝ))
    (hFv : ∀ p ∈ strip2 uIn uEnd wEnd,
      |partialV (strip2 uIn uEnd wEnd) φ p| ≤ C*(|p.1|^(a+1)+|p.2|^(m-1)*|p.1|^(-(1 : ℝ)/2)))
    (hDatum : ∀ w ∈ Icc wEnd 0,
      |partialV (strip2 uIn uEnd wEnd) (partialV (strip2 uIn uEnd wEnd) φ) (uEnd,w)| ≤
        C*(|uEnd|^(2*a+2)+|w|^(m-2)*|uEnd|^(-(1 : ℝ)/2))) :
    ∀ p ∈ strip2 uIn uEnd wEnd,
      |partialV (strip2 uIn uEnd wEnd) (partialV (strip2 uIn uEnd wEnd) φ) p| ≤
        C*(C^2+8*C^3*K^2+36*C^6*K^3)*
          (|p.1|^(2*a+2)+|p.2|^(m-2)*|p.1|^(-(1 : ℝ)/2)) := by
  let D := strip2 uIn uEnd wEnd
  let U := partialU D
  let V := partialV D
  let X := V (fun q => Real.sqrt (r q)*V φ q)
  let g := fun q => -(V r q*U φ q)/(2*Real.sqrt (r q))
  let F := V g
  let P := fun p : ℝ × ℝ =>
    3*|p.1|^(2*a+(3 : ℝ)/2)+|p.2|^(m-1-m/(a+2))*|p.1|^(a+(1 : ℝ)/2)+
      |p.2|^(2*m-2)*|p.1|^(-(3 : ℝ)/2)+|p.2|^(m-1)*|p.1|^a+
      3*|p.2|^(2*m-1)*|p.1|^(a-(1 : ℝ)/2)+|p.2|^(3*m-2)*|p.1|^(-2 : ℝ)+
      |p.2|^(4*m-2)*|p.1|^(-(5 : ℝ)/2)
  let B := C^2+4*C^3*K^2+36*C^6*K^3
  have hC0 : 0 ≤ C := by linarith
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hT : 0 < |uEnd| := abs_pos.mpr hEnd.ne
  have hU1 (p : ℝ × ℝ) (hp : p ∈ D) : |p.1| ≤ 1 := by
    have H := hIn1
    rw [abs_of_neg (hu.trans hEnd)] at H
    rw [abs_of_neg (hp.2.1.trans_lt hEnd)]
    linarith only [hp.1,H]
  have hT1 : |uEnd| ≤ 1 := hU1 (uEnd,0) ⟨hu.le,le_rfl,hw.le,le_rfl⟩
  have hsource : ∀ p ∈ D, |F p| ≤ 3*C^6*P p := by
    intro p hp
    have hUp : 0 < |p.1| := abs_pos.mpr (hp.2.1.trans_lt hEnd).ne
    have H := strip2G_scalarSecondSourceBound hu hw hsol hrpos hp hUp
      (by positivity : 0 ≤ |p.1|^(a+2)+|p.2|^(2*m-1))
      (by positivity : 0 ≤ |p.1|^(2*a+3)+|p.1|^(a+2)*|p.2|^(m-1-m/(a+2))+|p.2|^(2*m-2))
      (by positivity : 0 ≤ |p.1|^(a+1)+|p.2|^(m-1)*|p.1|^(-(1 : ℝ)/2))
      hC (hRadius p hp) (hRu p hp) (hRv p hp) (hRvv p hp) (hFu p hp) (hFv p hp)
    dsimp only at H
    rw [strip2G_scalarSecondPolynomial hUp (abs_nonneg p.2) hm] at H
    exact H
  have hD := hsol.2.1
  obtain ⟨hf,_,hr⟩ := strip2G_regularity hsol
  have hS : ContDiffOn ℝ 2 (fun q => Real.sqrt (r q)) D :=
    (hr.of_le (by norm_num)).sqrt (fun q hq => (hrpos q hq).ne')
  have hfv : ContDiffOn ℝ 2 (V φ) D := contDiffOn_partialV (n := 2) hf hD
  have hfu : ContDiffOn ℝ 2 (U φ) D := contDiffOn_partialU (n := 2) hf hD
  have hrv : ContDiffOn ℝ 2 (V r) D :=
    (contDiffOn_partialV (n := 3) hr hD).of_le (by norm_num)
  have hg : ContDiffOn ℝ 2 g D :=
    (hrv.mul hfu).neg.div (contDiffOn_const.mul hS)
      (fun q hq => mul_ne_zero (by norm_num) (Real.sqrt_pos.mpr (hrpos q hq)).ne')
  have hFcont : ContinuousOn F D := (contDiffOn_partialV (n := 1) hg hD).continuousOn
  rintro ⟨u,w⟩ hp
  let N := |u|^(2*a+(5 : ℝ)/2)+|w|^(m-2)
  have hUp : 0 < |u| := abs_pos.mpr (hp.2.1.trans_lt hEnd).ne
  have hTU : |uEnd| ≤ |u| := by
    rw [abs_of_neg hEnd,abs_of_neg (hp.2.1.trans_lt hEnd)]
    linarith only [hp.2.1]
  have hW : |w| ≤ |wEnd| := by rw [abs_of_nonpos hp.2.2.2,abs_of_neg hw]; linarith only [hp.2.2.1]
  have hWid := (Real.rpow_le_rpow (abs_nonneg w) hW
    (by positivity : 0 ≤ m/(a+2))).trans hwidth
  have hPi : IntervalIntegrable (fun s => P (s,w)) volume u uEnd :=
    (((((((strip2_powerIntegrable hp.2.1 hEnd (2*a+(3 : ℝ)/2)).const_mul 3).add
      ((strip2_powerIntegrable hp.2.1 hEnd (a+(1 : ℝ)/2)).const_mul (|w|^(m-1-m/(a+2))))).add
      ((strip2_powerIntegrable hp.2.1 hEnd (-(3 : ℝ)/2)).const_mul (|w|^(2*m-2)))).add
      ((strip2_powerIntegrable hp.2.1 hEnd a).const_mul (|w|^(m-1)))).add
      ((strip2_powerIntegrable hp.2.1 hEnd (a-(1 : ℝ)/2)).const_mul (3*|w|^(2*m-1)))).add
      ((strip2_powerIntegrable hp.2.1 hEnd (-2 : ℝ)).const_mul (|w|^(3*m-2)))).add
      ((strip2_powerIntegrable hp.2.1 hEnd (-(5 : ℝ)/2)).const_mul (|w|^(4*m-2)))
  have hmap : MapsTo (fun s => (s,w)) (Icc u uEnd) D := by
    intro s hs
    exact ⟨hp.1.trans hs.1,hs.2,hp.2.2⟩
  have hFi : IntervalIntegrable (fun s => F (s,w)) volume u uEnd := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hp.2.1]
    exact hFcont.comp (continuousOn_id.prodMk continuousOn_const) hmap
  have HI : |∫ s in u..uEnd, F (s,w)| ≤ 36*C^6*K^3*N := by
    calc
      _ ≤ ∫ s in u..uEnd, |F (s,w)| := intervalIntegral.abs_integral_le_integral_abs hp.2.1
      _ ≤ ∫ s in u..uEnd, (3*C^6)*P (s,w) := intervalIntegral.integral_mono_on hp.2.1 hFi.abs
        (hPi.const_mul _) (fun s hs => hsource (s,w) (hmap hs))
      _ = (3*C^6)*(∫ s in u..uEnd, P (s,w)) := intervalIntegral.integral_const_mul _ _
      _ ≤ _ := by
        have H := mul_le_mul_of_nonneg_left
          (strip2G_scalarSecondPolynomialIntegral hp.2.1 hEnd (hU1 (u,w) hp)
            (abs_nonneg w) (hW.trans hWe1) hK ha hm hWid) (by positivity : 0 ≤ 3*C^6)
        dsimp only [P,N]
        nlinarith only [H]
  have hpe : (uEnd,w) ∈ D := ⟨hu.le,le_rfl,hp.2.2⟩
  have HD := strip2G_scalarSecondDatum hsol hrpos hpe hT hT1 (abs_nonneg w) (hW.trans hWe1)
    hK hC ha hm hWid (hRadius _ hpe) (hrsize _ hpe) (hRv _ hpe) (hFv _ hpe) (hDatum w hp.2.2)
  have HD' : |X (uEnd,w)| ≤ (C^2+4*C^3*K^2)*N := HD.trans (by
    dsimp only [N]
    gcongr)
  have HX : |X (u,w)| ≤ B*N := by
    have HE := strip2G_scalarSecondIntegral hu hw hsol hrpos hp
    change X (u,w) = X (uEnd,w)-∫ s in u..uEnd, F (s,w) at HE
    rw [HE]
    have HT := abs_sub (X (uEnd,w)) (∫ s in u..uEnd, F (s,w))
    dsimp only [B]
    nlinarith only [HT,HD',HI]
  have hWidthU := hWid.trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow hT.le hTU (by norm_num : (0 : ℝ) ≤ 1/2)) (by linarith : 0 ≤ K))
  have HC := mul_le_mul_of_nonneg_left
    (strip2G_scalarSecondCorrection hUp (hU1 (u,w) hp) (abs_nonneg w) (hW.trans hWe1) hK ha hm hWidthU)
    (pow_nonneg hC0 3)
  have hSpos : 0 < Real.sqrt (r (u,w)) := Real.sqrt_pos.mpr (hrpos _ hp)
  have hSInv := strip2G_inverseSqrtRadius hUp (hrpos _ hp) hC (hRadius _ hp)
  have Hprod := mul_le_mul (mul_le_mul (hRv _ hp) (hFv _ hp) (abs_nonneg _) (by positivity))
    hSInv (by positivity) (by positivity)
  have Hcorr : |V r (u,w)*V φ (u,w)/(2*Real.sqrt (r (u,w)))| ≤ 4*C^3*K^2*N := by
    have HDiv : |V r (u,w)*V φ (u,w)/(2*Real.sqrt (r (u,w)))| ≤
        |V r (u,w)| * |V φ (u,w)| * (Real.sqrt (r (u,w)))⁻¹ := by
      simp only [abs_div,abs_mul,abs_of_pos hSpos,abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      rw [div_mul_eq_div_div,div_eq_mul_inv]
      nlinarith only [mul_nonneg (mul_nonneg (abs_nonneg (V r (u,w))) (abs_nonneg (V φ (u,w)))) (inv_nonneg.mpr hSpos.le)]
    dsimp only [N]
    nlinarith only [HDiv,Hprod,HC]
  have Hjet := strip2G_scalarSecondJet hsol hrpos hp
  change X (u,w) = Real.sqrt (r (u,w))*V (V φ) (u,w)+V r (u,w)*V φ (u,w)/(2*Real.sqrt (r (u,w))) at Hjet
  have Hsqrt : |Real.sqrt (r (u,w))*V (V φ) (u,w)| ≤ (B+4*C^3*K^2)*N := by
    have HE : Real.sqrt (r (u,w))*V (V φ) (u,w) = X (u,w)-V r (u,w)*V φ (u,w)/(2*Real.sqrt (r (u,w))) := by linarith only [Hjet]
    rw [HE]
    have HT := abs_sub (X (u,w)) (V r (u,w)*V φ (u,w)/(2*Real.sqrt (r (u,w))))
    nlinarith only [HT,HX,Hcorr]
  have HinvN : |u|^(-(1 : ℝ)/2)*N = |u|^(2*a+2)+|w|^(m-2)*|u|^(-(1 : ℝ)/2) := by
    dsimp only [N]
    rw [mul_add,← Real.rpow_add hUp,show -(1 : ℝ)/2+(2*a+5/2) = 2*a+2 by ring]
    ring
  calc
    |V (V φ) (u,w)| = (Real.sqrt (r (u,w)))⁻¹*|Real.sqrt (r (u,w))*V (V φ) (u,w)| := by
      rw [abs_mul,abs_of_pos hSpos,← mul_assoc,inv_mul_cancel₀ hSpos.ne',one_mul]
    _ ≤ (C*|u|^(-(1 : ℝ)/2))*((B+4*C^3*K^2)*N) :=
      mul_le_mul hSInv Hsqrt (abs_nonneg _) (by positivity)
    _ = C*(C^2+8*C^3*K^2+36*C^6*K^3)*(|u|^(2*a+2)+|w|^(m-2)*|u|^(-(1 : ℝ)/2)) := by
      rw [← HinvN]
      dsimp only [B]
      ring

end CriticalCollapse.RrChainD
