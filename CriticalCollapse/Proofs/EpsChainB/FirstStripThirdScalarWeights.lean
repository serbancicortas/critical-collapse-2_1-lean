module

public import CriticalCollapse.Proofs.RrChainD.ScalarThirdCorrection

@[expose] public section

namespace CriticalCollapse.EpsChainB

/-- RR-64-B2-SIDES, RR-64-B-C23 §5.2. The three lower-jet corrections
in the third weighted scalar transport fit the oscillation weights.
Both horizontal endpoint scales are retained, and the radius comparison
uses only the real-index matching relation. -/
theorem firstStrip_thirdScalarCorrectionWeights {U W T a m K : ℝ}
    (hU : 0 < U) (hU₁ : U ≤ 1) (hW : 0 < W) (hW₁ : W ≤ 1)
    (hT : 0 < T) (hTU : T ≤ U) (ha : 0 ≤ a) (hm : 3 ≤ m)
    (hK : 0 ≤ K) (hCurve : W^m ≤ K*T) :
    let D := U^(a+2)+W^(2*m-1)
    let R₂ := U^(2*a+3)+U^(a+2)*W^(m-1)*T^(-(1/2):ℝ)+W^(2*m-2)
    let P₁ := U^(a+1)+W^(m-1)*U^(-(1/2):ℝ)
    let P₂ := U^(2*a+2)+W^(m-2)*U^(-(1/2):ℝ)
    D*P₂*U^(-(1/2):ℝ)+R₂*P₁*U^(-(1/2):ℝ)+D^2*P₁*U^(-(3/2):ℝ) ≤
      (8+4*K^2)*(U^(3*a+7/2)+W^(2*m-3)*T^(-1:ℝ)+
        W^(m-2)*T^(-(1/2):ℝ)*U^(a+3/2)) := by
  intro D R₂ P₁ P₂
  let w := W^(m-1)
  let p := W^(m-2)
  let y := W^(2*m-3)
  let i := U^(-(1/2):ℝ)
  let j := T^(-(1/2):ℝ)
  let X := U^(3*a+7/2)
  let Y := y*T^(-1:ℝ)
  let Z := p*j*U^(a+3/2)
  have hT₁ := hTU.trans hU₁
  have hWpow {x z : ℝ} (h : x ≤ z) : W^z ≤ W^x :=
    Real.rpow_le_rpow_of_exponent_ge hW hW₁ h
  have hUpow {x z : ℝ} (h : x ≤ z) : U^z ≤ U^x :=
    Real.rpow_le_rpow_of_exponent_ge hU hU₁ h
  have hu₀ {x : ℝ} (h : 0 ≤ x) : U^x ≤ 1 := Real.rpow_le_one hU.le hU₁ h
  have hw₀ {x : ℝ} (h : 0 ≤ x) : W^x ≤ 1 := Real.rpow_le_one hW.le hW₁ h
  have hw1 : w ≤ 1 := hw₀ (by linarith)
  have hp1 : p ≤ 1 := hw₀ (by linarith)
  have hwp : w ≤ p := hWpow (by linarith)
  have hwy : w*p = y := by
    dsimp only [w,p,y]
    rw [← Real.rpow_add hW,show m-1+(m-2)=2*m-3 by ring]
  have hwq : w^2 ≤ y := by
    rw [pow_two]
    exact (mul_le_mul_of_nonneg_left hwp (by positivity)).trans_eq hwy
  have hR : W^(2*m-2) ≤ y := hWpow (by linarith)
  have hD : W^(2*m-1) ≤ y := hWpow (by linarith)
  have hy : y ≤ Y := le_mul_of_one_le_right (by positivity)
    (Real.one_le_rpow_of_pos_of_le_one_of_nonpos hT hT₁ (by norm_num))
  have hi : i ≤ j := Real.rpow_le_rpow_of_nonpos hT hTU (by norm_num)
  have hj : j ≤ T^(-1:ℝ) := Real.rpow_le_rpow_of_exponent_ge hT hT₁ (by norm_num)
  have hii : i*i ≤ T^(-1:ℝ) := by
    dsimp only [i]
    rw [← Real.rpow_add hU,show -(1/2:ℝ)+-(1/2) = -1 by norm_num]
    exact Real.rpow_le_rpow_of_nonpos hT hTU (by norm_num)
  have hDstrong : W^(2*m-1) ≤ K*U*w := by
    calc
      _ = W^m*w := by dsimp only [w]; rw [← Real.rpow_add hW]; congr 1; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (hCurve.trans (mul_le_mul_of_nonneg_left hTU hK)) (by positivity)
  have hiShift (x : ℝ) : U^x*i = U^(x-1/2) := by
    dsimp only [i]
    rw [← Real.rpow_add hU]
    congr 1
  have hyTerm {v : ℝ} (h : v ≤ y) : v*(i*i) ≤ Y :=
    mul_le_mul h hii (by positivity) (by positivity)
  have hxy : y*j ≤ Y := mul_le_mul_of_nonneg_left hj (by positivity)
  have hZmix {s : ℝ} (hs : a+3/2 ≤ s) : U^s*w*j ≤ Z := by
    calc
      _ ≤ U^(a+3/2)*p*j := mul_le_mul_of_nonneg_right
        (mul_le_mul (hUpow hs) hwp (by positivity) (by positivity)) (by positivity)
      _ = Z := by dsimp only [Z]; ring
  have hZmixI {s : ℝ} (hs : a+3/2 ≤ s) : U^s*w*i ≤ Z :=
    (mul_le_mul_of_nonneg_left hi (by positivity)).trans (hZmix hs)
  have h1 : D*P₂*i ≤ X+2*Y+Z := by
    have e : D*P₂*i = X + U^(a+3/2)*p*i + W^(2*m-1)*U^(2*a+3/2) +
        (W^(2*m-1)*p)*(i*i) := by
      calc
        _ = (U^(a+2)*U^(2*a+2)*i) + (U^(a+2)*i)*p*i +
            W^(2*m-1)*(U^(2*a+2)*i)+(W^(2*m-1)*p)*(i*i) := by
          dsimp only [D,P₂,p]
          ring
        _ = _ := by
          dsimp only [X]
          rw [← Real.rpow_add hU,hiShift,hiShift,hiShift,
            show a+2+(2*a+2)-1/2 = 3*a+7/2 by ring,
            show a+2-1/2 = a+3/2 by ring,
            show 2*a+2-1/2 = 2*a+3/2 by ring]
    have e₁ : U^(a+3/2)*p*i ≤ Z := by
      exact (mul_le_mul_of_nonneg_left hi (by positivity)).trans_eq (by dsimp only [Z]; ring)
    have e₂ : W^(2*m-1)*U^(2*a+3/2) ≤ Y :=
      ((mul_le_of_le_one_right (by positivity) (hu₀ (by linarith : 0 ≤ 2*a+3/2))).trans hD).trans hy
    have e₃ := hyTerm (v := W^(2*m-1)*p)
      ((mul_le_of_le_one_right (by positivity) hp1).trans hD)
    rw [e]
    linarith only [e₁,e₂,e₃]
  have h2 : R₂*P₁*i ≤ X+3*Y+2*Z := by
    have e : R₂*P₁*i = X + U^(2*a+5/2)*w*i +
        U^(2*a+5/2)*w*j + U^(a+1)*w^2*j +
        W^(2*m-2)*U^(a+1/2) + (W^(2*m-2)*w)*(i*i) := by
      calc
        _ = (U^(2*a+3)*U^(a+1)*i) + (U^(2*a+3)*i)*w*i +
            (U^(a+2)*U^(a+1)*i)*w*j + (U^(a+2)*i*i)*w^2*j +
            W^(2*m-2)*(U^(a+1)*i)+(W^(2*m-2)*w)*(i*i) := by
          dsimp only [R₂,P₁,w,j]
          ring
        _ = _ := by
          have hA : U^(2*a+3)*U^(a+1)*i = X := by
            dsimp only [X]
            rw [← Real.rpow_add hU,hiShift]
            congr 1
            ring
          have hB : U^(a+2)*U^(a+1)*i = U^(2*a+5/2) := by
            rw [← Real.rpow_add hU,hiShift]
            congr 1
            ring
          rw [hA,hB,hiShift,hiShift,hiShift,hiShift,
            show 2*a+3-1/2 = 2*a+5/2 by ring,
            show a+2-1/2-1/2 = a+1 by ring,
            show a+1-1/2 = a+1/2 by ring]
    have e₁ := hZmixI (s := 2*a+5/2) (by linarith)
    have e₂ := hZmix (s := 2*a+5/2) (by linarith)
    have e₃ : U^(a+1)*w^2*j ≤ Y := by
      apply (mul_le_mul_of_nonneg_right _ (show 0 ≤ j by positivity)).trans hxy
      exact (mul_le_of_le_one_left (sq_nonneg _) (hu₀ (by linarith : 0 ≤ a+1))).trans hwq
    have e₄ : W^(2*m-2)*U^(a+1/2) ≤ Y :=
      ((mul_le_of_le_one_right (by positivity) (hu₀ (by linarith : 0 ≤ a+1/2))).trans hR).trans hy
    have e₅ := hyTerm (v := W^(2*m-2)*w)
      ((mul_le_of_le_one_right (by positivity) hw1).trans hR)
    rw [e]
    linarith only [e₁,e₂,e₃,e₄,e₅]
  have h3 : D^2*P₁*U^(-(3/2):ℝ) ≤ 2*(X+Z+2*K^2*Y) := by
    have hsum : D^2 ≤ 2*((U^(a+2))^2+(K*U*w)^2) := by
      have hbound : D ≤ U^(a+2)+K*U*w := add_le_add_right hDstrong _
      have H := pow_le_pow_left₀ (by dsimp [D]; positivity) hbound 2
      nlinarith only [H,sq_nonneg (U^(a+2)-K*U*w)]
    apply (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hsum (by dsimp [P₁]; positivity))
      (by positivity)).trans
    have hE : 2*((U^(a+2))^2+(K*U*w)^2)*P₁*U^(-(3/2):ℝ) =
        2*(X+U^(2*a+2)*w+K^2*(w^2*U^(a+3/2)+w^3)) := by
      have hU0 : 0 ≤ U := hU.le
      have combine (x z : ℝ) :
          U^x*U^z*U^(-(3/2):ℝ) = U^(x+z-3/2) := by
        rw [← Real.rpow_add hU,← Real.rpow_add hU]
        congr 1
      have hA : (U^(a+2))^2 = U^(2*a+4) := by
        rw [← Real.rpow_mul_natCast hU0]
        norm_num
        congr 1
        ring
      calc
        _ = 2*(((U^(a+2))^2*U^(a+1)*U^(-(3/2):ℝ))+
            ((U^(a+2))^2*U^(-(1/2):ℝ)*U^(-(3/2):ℝ))*w+
            K^2*(w^2*(U^2*U^(a+1)*U^(-(3/2):ℝ))+
              w^3*(U^2*U^(-(1/2):ℝ)*U^(-(3/2):ℝ)))) := by
          dsimp only [P₁,w]
          ring
        _ = _ := by
          dsimp only [X]
          rw [hA,← Real.rpow_two U,combine,combine,combine,combine,
            show 2*a+4+(a+1)-3/2 = 3*a+7/2 by ring,
            show 2*a+4+-(1/2)-3/2 = 2*a+2 by ring,
            show (2:ℝ)+(a+1)-3/2 = a+3/2 by ring,
            show (2:ℝ)+-(1/2)-3/2 = 0 by norm_num,Real.rpow_zero,mul_one]
    rw [hE]
    have e₁ : U^(2*a+2)*w ≤ Z := by
      have hj₁ : 1 ≤ j := Real.one_le_rpow_of_pos_of_le_one_of_nonpos hT hT₁ (by norm_num)
      exact (le_mul_of_one_le_right (by positivity) hj₁).trans (hZmix (by linarith))
    have e₂ : w^2*U^(a+3/2) ≤ Y :=
      ((mul_le_of_le_one_right (sq_nonneg _) (hu₀ (by linarith : 0 ≤ a+3/2))).trans hwq).trans hy
    have e₃ : w^3 ≤ Y := by
      rw [pow_succ]
      exact ((mul_le_of_le_one_right (sq_nonneg _) hw1).trans hwq).trans hy
    have h := mul_le_mul_of_nonneg_left (add_le_add e₂ e₃) (sq_nonneg K)
    linarith only [e₁,h]
  have hX : 0 ≤ X := by dsimp only [X]; positivity
  have hY : 0 ≤ Y := by dsimp only [Y,y]; positivity
  have hZ : 0 ≤ Z := by dsimp only [Z,p,j]; positivity
  change D*P₂*i+R₂*P₁*i+D^2*P₁*U^(-(3/2):ℝ) ≤ (8+4*K^2)*(X+Y+Z)
  nlinarith only [h1,h2,h3,hX,hY,hZ,mul_nonneg (sq_nonneg K) hX,mul_nonneg (sq_nonneg K) hZ]

/-- RR-64-B2-SIDES, source L.1781. The lower-jet term in the exact
transport for the weighted third outgoing scalar has the oscillation
weight on either closed corrected side. -/
theorem firstStrip_thirdScalarLowerJets {D : Set (ℝ × ℝ)} {Λ U W T a m K C : ℝ}
    {Ω r φ : ℝ × ℝ → ℝ} {q : ℝ × ℝ}
    (hSol : IsDoubleNullSolution 3 Λ D Ω r φ) (hq : q ∈ D)
    (hPos : ∀ p ∈ D, 0 < r p) (hRadius : U ≤ C*r q) (hC : 1 ≤ C)
    (hU : 0 < U) (hU₁ : U ≤ 1) (hW : 0 < W) (hW₁ : W ≤ 1)
    (hT : 0 < T) (hTU : T ≤ U) (ha : 0 ≤ a) (hm : 3 ≤ m)
    (hK : 0 ≤ K) (hCurve : W^m ≤ K*T) :
    let V := partialV D
    |V r q| ≤ C*(U^(a+2)+W^(2*m-1)) →
    |V (V r) q| ≤ C*(U^(2*a+3)+U^(a+2)*W^(m-1)*T^(-(1/2):ℝ)+W^(2*m-2)) →
    |V φ q| ≤ C*(U^(a+1)+W^(m-1)*U^(-(1/2):ℝ)) →
    |V (V φ) q| ≤ C*(U^(2*a+2)+W^(m-2)*U^(-(1/2):ℝ)) →
    |(r q)^(-(1/2):ℝ)*V r q*V (V φ) q +
      ((1/2:ℝ)*(r q)^(-(1/2):ℝ)*V (V r) q -
        (1/4:ℝ)*(r q)^(-(3/2):ℝ)*(V r q)^2)*V φ q| ≤
      C^6*(8+4*K^2)*(U^(3*a+7/2)+W^(2*m-3)*T^(-1:ℝ)+
        W^(m-2)*T^(-(1/2):ℝ)*U^(a+3/2)) := by
  intro V hr₁ hr₂ hφ₁ hφ₂
  have h := RrChainD.strip2G_scalarThirdCorrectionBound hSol hPos hq hU hC
    (by positivity) (by positivity) (by positivity) (by positivity)
    hRadius hr₁ hr₂ hφ₁ hφ₂
  dsimp only at h
  have hS : Real.sqrt (r q) ≠ 0 := (Real.sqrt_pos.mpr (hPos q hq)).ne'
  have hpow : (Real.sqrt (r q))^3 = (r q)^(3/2:ℝ) := by
    rw [Real.sqrt_eq_rpow,← Real.rpow_mul_natCast (hPos q hq).le]
    norm_num
  have heq :
      (r q)^(-(1/2):ℝ)*V r q*V (V φ) q +
        ((1/2:ℝ)*(r q)^(-(1/2):ℝ)*V (V r) q -
          (1/4:ℝ)*(r q)^(-(3/2):ℝ)*(V r q)^2)*V φ q =
      V r q/Real.sqrt (r q)*V (V φ) q +
        (V (V r) q/(2*Real.sqrt (r q)) -
          (V r q)^2/(4*(Real.sqrt (r q))^3))*V φ q := by
    rw [Real.rpow_neg (hPos q hq).le,Real.rpow_neg (hPos q hq).le,
      ← Real.sqrt_eq_rpow,← hpow]
    field_simp
  rw [heq]
  apply h.trans
  simpa only [mul_assoc,neg_div] using mul_le_mul_of_nonneg_left
    (firstStrip_thirdScalarCorrectionWeights hU hU₁ hW hW₁ hT hTU ha hm hK hCurve)
    (pow_nonneg (zero_le_one.trans hC) 6)

end CriticalCollapse.EpsChainB
