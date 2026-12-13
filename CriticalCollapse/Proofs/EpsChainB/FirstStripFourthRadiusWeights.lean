module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section

namespace CriticalCollapse.EpsChainB

/-- RR-64-B2-SIDES, RR-64-B-C23 §5.4 (source L.1816–1822).
The corrected-chart Raychaudhuri polynomial is bounded by the three
fourth-radius weights. The argument covers the real perturbed index
below four, using only the matching-curve bound (W^m ≤ K T). -/
theorem firstStrip_fourthRadiusWeights {U W T a m K : ℝ}
    (hU : 0 < U) (hU₁ : U ≤ 1) (hW : 0 < W) (hW₁ : W ≤ 1)
    (hT : 0 < T) (hTU : T ≤ U) (ha : 0 ≤ a) (hm : 3 ≤ m)
    (hK : 0 ≤ K) (hCurve : W^m ≤ K*T) :
    let L₁ := U^(a+1)+W^(m-1)*T^(-(1/2):ℝ)
    let L₂ := U^(2*a+2)+W^(m-2)*T^(-(1/2):ℝ)
    let L₃ := U^(3*a+3)+W^(m-2)*T^(-(1/2):ℝ)+W^(m-3)*U^(-(1/2):ℝ)
    let R₁ := U^(a+2)+W^(2*m-1)
    let R₂ := U^(2*a+3)+U^(a+2)*W^(m-1)*T^(-(1/2):ℝ)+W^(2*m-2)
    let R₃ := U^(3*a+4)+U^(a+2)*W^(m-2)*T^(-(1/2):ℝ)+W^(2*m-3)
    let F₁ := U^(a+1)+W^(m-1)*U^(-(1/2):ℝ)
    let F₂ := U^(2*a+2)+W^(m-2)*U^(-(1/2):ℝ)
    let F₃ := U^(3*a+3)+W^(m-3)*U^(-(1/2):ℝ)+U^(a+1)*W^(m-2)*T^(-(1/2):ℝ)
    L₃*R₁+2*L₂*R₂+L₁*R₃+R₂*F₁^2+4*R₁*F₁*F₂+2*U*F₂^2+2*U*F₁*F₃ ≤
      (40+40*K+2*K^2)*(U^(4*a+5)+U^(a+2)*W^(m-2)*T^(-(1/2):ℝ)+W^(m-3)) := by
  dsimp only
  let x := U^(a+1)
  let Z := W^(m-3)
  let q := W^m
  let u := U^(-(1/2):ℝ)
  let t := T^(-(1/2):ℝ)
  let R := U*x
  let B := W*Z
  let A := B*t
  let J := W*A
  let E := B*u
  let F := W*E
  let D := q*Z
  let P := x^3*R
  let Q := R*A
  have hx : 0 ≤ x := by dsimp [x]; positivity
  have hx₁ : x ≤ 1 := Real.rpow_le_one hU.le hU₁ (by linarith)
  have hz : 0 ≤ Z := by dsimp [Z]; positivity
  have hz₁ : Z ≤ 1 := Real.rpow_le_one hW.le hW₁ (by linarith)
  have hq : 0 ≤ q := by dsimp [q]; positivity
  have hq₁ : q ≤ 1 := Real.rpow_le_one hW.le hW₁ (by linarith)
  have hu : 0 ≤ u := by dsimp [u]; positivity
  have ht : 0 ≤ t := by dsimp [t]; positivity
  have hR : 0 ≤ R := mul_nonneg hU.le hx
  have hR₁ : R ≤ 1 := by dsimp [R]; exact (mul_le_mul hU₁ hx₁ hx zero_le_one).trans_eq (one_mul _)
  have hB : 0 ≤ B := mul_nonneg hW.le hz
  have hB₁ : B ≤ 1 := (mul_le_mul hW₁ hz₁ hz zero_le_one).trans_eq (one_mul _)
  have hA : 0 ≤ A := mul_nonneg hB ht
  have hJ : 0 ≤ J := mul_nonneg hW.le hA
  have hE : 0 ≤ E := mul_nonneg hB hu
  have hF : 0 ≤ F := mul_nonneg hW.le hE
  have hD : 0 ≤ D := mul_nonneg hq hz
  have hDZ : D ≤ Z := mul_le_of_le_one_left hz hq₁
  have hD₁ : D ≤ 1 := hDZ.trans hz₁
  have hP : 0 ≤ P := mul_nonneg (pow_nonneg hx _) hR
  have hQ : 0 ≤ Q := mul_nonneg hR hA
  have hut : u ≤ t := Real.rpow_le_rpow_of_nonpos hT hTU (by norm_num)
  have hEA : E ≤ A := mul_le_mul_of_nonneg_left hut hB
  have hFJ : F ≤ J := mul_le_mul_of_nonneg_left hEA hW.le
  have hJA : J ≤ A := mul_le_of_le_one_left hA hW₁
  have hu2 : U*u^2 = 1 := by
    dsimp only [u]
    rw [pow_two, ← Real.rpow_add hU, show (-(1/2):ℝ)+ -(1/2) = -1 by norm_num,
      Real.rpow_neg_one, mul_inv_cancel₀ hU.ne']
  have ht2 : T*t^2 = 1 := by
    dsimp only [t]
    rw [pow_two, ← Real.rpow_add hT, show (-(1/2):ℝ)+ -(1/2) = -1 by norm_num,
      Real.rpow_neg_one, mul_inv_cancel₀ hT.ne']
  have hUu : U*u ≤ 1 := by
    calc
      U*u = U^(1/2:ℝ) := by
        conv_lhs => lhs; rw [← Real.rpow_one U]
        dsimp only [u]
        rw [← Real.rpow_add hU, show (1:ℝ)+ -(1/2) = 1/2 by norm_num]
      _ ≤ 1 := Real.rpow_le_one hU.le hU₁ (by norm_num)
  have hqu : q*u ≤ K := calc
    _ ≤ K*T*u := mul_le_mul_of_nonneg_right hCurve hu
    _ ≤ K*(U*u) := by rw [mul_assoc]; gcongr
    _ ≤ K := mul_le_of_le_one_right hK hUu
  have eB2 : W*B^2 = q*Z := calc
    _ = W^(1:ℝ)*(W^(1:ℝ)*W^(m-3))^(2:ℝ) := by
      simp [B,Z]
    _ = q*Z := by
      dsimp only [q,Z]
      rw [← Real.rpow_add hW,← Real.rpow_mul hW.le,← Real.rpow_add hW,← Real.rpow_add hW]
      congr 1
      ring
  have hAJ : A*J ≤ K*Z := by
    calc
      A*J = (W*B^2)*t^2 := by dsimp only [A,J]; ring
      _ = q*Z*t^2 := by rw [eB2]
      _ ≤ K*T*Z*t^2 := by gcongr
      _ = K*Z := by linear_combination K*Z*ht2
  have hJ2 : J^2 ≤ K*Z := calc
    J^2 = W*(A*J) := by dsimp only [J]; ring
    _ ≤ W*(K*Z) := mul_le_mul_of_nonneg_left hAJ hW.le
    _ ≤ K*Z := mul_le_of_le_one_left (mul_nonneg hK hz) hW₁
  have hJ₁ : J ≤ 1+K := by
    have hh := hJ2.trans (mul_le_of_le_one_right hK hz₁)
    nlinarith only [hh,sq_nonneg (J-1)]
  have hF2 : F^2 ≤ K*Z := (pow_le_pow_left₀ hF hFJ 2).trans hJ2
  have hFE : F*E ≤ K*Z := (mul_le_mul hFJ hEA hE hJ).trans (by simpa only [mul_comm] using hAJ)
  have hX2 : x^2 ≤ 1 := by simpa using pow_le_pow_left₀ hx hx₁ 2
  have hX3 : x^3 ≤ 1 := by simpa using pow_le_pow_left₀ hx hx₁ 3
  have hW2 : W^2 ≤ 1 := by simpa using pow_le_pow_left₀ hW.le hW₁ 2
  have hwD : W*D ≤ Z := (mul_le_of_le_one_left hD hW₁).trans hDZ
  have hwwD : W^2*D ≤ Z := (mul_le_of_le_one_left hD hW2).trans hDZ
  have hL3R1 : (x^3+A+Z*u)*(R+W^2*D) ≤ P+Q+(2+2*K+1)*Z := by
    have h₁ : x^3*(W^2*D) ≤ Z :=
      (mul_le_of_le_one_left (by positivity) hX3).trans hwwD
    have h₂ : A*(W^2*D) ≤ (1+K)*Z := calc
      _ = J*(W*D) := by dsimp only [J]; ring
      _ ≤ _ := mul_le_mul hJ₁ hwD (by positivity) (by positivity)
    have h₃ : Z*u*R ≤ Z := calc
      _ = Z*((U*u)*x) := by dsimp only [R]; ring
      _ ≤ Z*1 := mul_le_mul_of_nonneg_left ((mul_le_mul hUu hx₁ hx zero_le_one).trans_eq (one_mul _)) hz
      _ = _ := mul_one _
    have h₄ : Z*u*(W^2*D) ≤ K*Z := calc
      _ = (q*u)*(W^2*Z)*Z := by dsimp only [D]; ring
      _ ≤ K*1*Z := by
        gcongr
        exact (mul_le_mul hW2 hz₁ hz zero_le_one).trans_eq (one_mul _)
      _ = _ := by ring
    dsimp only [P,Q]
    nlinarith only [h₁,h₂,h₃,h₄]
  have hxR2 : x^2*(x*R+R*J+W*D) ≤ P+Q+Z := by
    have h₁ : x^2*(R*J) ≤ Q := calc
      _ ≤ R*J := mul_le_of_le_one_left (by positivity) hX2
      _ ≤ Q := mul_le_mul_of_nonneg_left hJA hR
    have h₂ : x^2*(W*D) ≤ Z :=
      (mul_le_of_le_one_left (by positivity) hX2).trans hwD
    dsimp only [P]
    nlinarith only [h₁,h₂]
  have hL2R2 : (x^2+A)*(x*R+R*J+W*D) ≤ P+2*Q+(2+2*K)*Z := by
    have h₁ : A*(x*R) ≤ Q := calc
      _ = x*Q := by dsimp only [Q]; ring
      _ ≤ Q := mul_le_of_le_one_left hQ hx₁
    have h₂ : A*(R*J) ≤ K*Z := calc
      _ = R*(A*J) := by ring
      _ ≤ A*J := mul_le_of_le_one_left (by positivity) hR₁
      _ ≤ K*Z := hAJ
    have h₃ : A*(W*D) ≤ (1+K)*Z := calc
      _ = J*D := by dsimp only [J]; ring
      _ ≤ _ := mul_le_mul hJ₁ hDZ hD (by positivity)
    nlinarith only [hxR2,h₁,h₂,h₃]
  have hL1R3 : (x+J)*(x^2*R+R*A+D) ≤ P+2*Q+(2+2*K)*Z := by
    have h₁ : x*(R*A) ≤ Q := mul_le_of_le_one_left hQ hx₁
    have h₂ : x*D ≤ Z := (mul_le_of_le_one_left hD hx₁).trans hDZ
    have h₃ : J*(x^2*R) ≤ Q := calc
      _ = x^2*(R*J) := by ring
      _ ≤ R*J := mul_le_of_le_one_left (by positivity) hX2
      _ ≤ Q := mul_le_mul_of_nonneg_left hJA hR
    have h₄ : J*(R*A) ≤ K*Z := calc
      _ = R*(A*J) := by ring
      _ ≤ A*J := mul_le_of_le_one_left (by positivity) hR₁
      _ ≤ K*Z := hAJ
    have h₅ : J*D ≤ (1+K)*Z := mul_le_mul hJ₁ hDZ hD (by positivity)
    dsimp only [P]
    nlinarith only [h₁,h₂,h₃,h₄,h₅]
  have hR2F1 : (x*R+R*J+W*D)*(x+F)^2 ≤ 2*(P+Q+(1+K*(3+K))*Z) := by
    have hR2 : x*R+R*J+W*D ≤ 3+K := by
      have h₁ := (mul_le_mul hx₁ hR₁ hR zero_le_one).trans_eq (one_mul _)
      have h₂ := (mul_le_of_le_one_left hJ hR₁).trans hJ₁
      have h₃ := hwD.trans hz₁
      linarith only [h₁,h₂,h₃]
    have h₂ := mul_le_mul hR2 hF2 (sq_nonneg F) (by positivity : 0 ≤ 3+K)
    calc
      _ ≤ (x*R+R*J+W*D)*(2*(x^2+F^2)) :=
        mul_le_mul_of_nonneg_left (by nlinarith only [sq_nonneg (x-F)]) (by positivity)
      _ ≤ _ := by nlinarith only [hxR2,h₂]
  have hR1F12 : (R+W^2*D)*(x+F)*(x^2+E) ≤ P+2*Q+(3+4*K)*Z := by
    have hR1 : R+W^2*D ≤ 2 := by linarith only [hR₁,hwwD.trans hz₁]
    have h₁ : (R+W^2*D)*x^3 ≤ P+Z := by
      have h := (mul_le_of_le_one_right (by positivity : 0 ≤ W^2*D) hX3).trans hwwD
      dsimp only [P]
      nlinarith only [h]
    have h₂ : (R+W^2*D)*A ≤ Q+(1+K)*Z := by
      have h : W^2*D*A ≤ (1+K)*Z := calc
        _ = J*(W*D) := by dsimp only [J]; ring
        _ ≤ _ := mul_le_mul hJ₁ hwD (by positivity) (by positivity)
      dsimp only [Q]
      nlinarith only [h]
    have h₃ := mul_le_mul_of_nonneg_left ((mul_le_of_le_one_left hE hx₁).trans hEA)
      (by positivity : 0 ≤ R+W^2*D)
    have h₄ := mul_le_mul_of_nonneg_left ((mul_le_of_le_one_right hF hX2).trans (hFJ.trans hJA))
      (by positivity : 0 ≤ R+W^2*D)
    have h₅ := mul_le_mul hR1 hFE (mul_nonneg hF hE) (by norm_num : 0 ≤ (2:ℝ))
    nlinarith only [h₁,h₂,h₃,h₄,h₅]
  have hUF2 : U*(x^2+E)^2 ≤ 2*(P+Z) := by
    have h₁ : U*(x^2)^2 = P := by dsimp only [P,R]; ring
    have h₂ : U*E^2 ≤ Z := calc
      _ = B^2 := by dsimp only [E]; linear_combination B^2*hu2
      _ ≤ B := by simpa only [pow_two] using mul_le_of_le_one_right hB hB₁
      _ ≤ Z := mul_le_of_le_one_left hz hW₁
    calc
      _ ≤ U*(2*((x^2)^2+E^2)) :=
        mul_le_mul_of_nonneg_left (by nlinarith only [sq_nonneg (x^2-E)]) hU.le
      _ ≤ _ := by nlinarith only [h₁,h₂]
  have hUF13 : U*(x+F)*(x^3+Z*u+x*A) ≤ P+2*Q+(2+K)*Z := by
    have h₁ : U*x*x^3 = P := by dsimp only [P,R]; ring
    have h₂ : U*x*(Z*u) ≤ Z := calc
      _ = Z*((U*u)*x) := by ring
      _ ≤ Z*1 := mul_le_mul_of_nonneg_left ((mul_le_mul hUu hx₁ hx zero_le_one).trans_eq (one_mul _)) hz
      _ = _ := mul_one _
    have h₃ : U*x*(x*A) ≤ Q := calc
      _ = x*Q := by dsimp only [Q,R]; ring
      _ ≤ Q := mul_le_of_le_one_left hQ hx₁
    have h₄ : U*F*x^3 ≤ Q := calc
      _ = x^2*(R*F) := by dsimp only [R]; ring
      _ ≤ R*F := mul_le_of_le_one_left (by positivity) hX2
      _ ≤ Q := mul_le_mul_of_nonneg_left (hFJ.trans hJA) hR
    have h₅ : U*F*(Z*u) ≤ Z := calc
      _ = (W*B)*Z := by dsimp only [F,E]; linear_combination W*B*Z*hu2
      _ ≤ Z := mul_le_of_le_one_left hz ((mul_le_mul hW₁ hB₁ hB zero_le_one).trans_eq (one_mul _))
    have h₆ : U*F*(x*A) ≤ K*Z := calc
      _ = R*(A*F) := by dsimp only [R]; ring
      _ ≤ R*(A*J) := by gcongr
      _ ≤ A*J := mul_le_of_le_one_left (by positivity) hR₁
      _ ≤ _ := hAJ
    nlinarith only [h₁,h₂,h₃,h₄,h₅,h₆]
  have e₁ : U^(a+2) = R := by
    dsimp only [R,x]
    conv_rhs => lhs; rw [← Real.rpow_one U]
    rw [← Real.rpow_add hU]; congr 1; ring
  have e₂ : U^(2*a+2) = x^2 := by
    dsimp only [x]; rw [pow_two,← Real.rpow_add hU]; congr 1; ring
  have e₃ : U^(3*a+3) = x^3 := by
    dsimp only [x]; rw [pow_succ,pow_two,← Real.rpow_add hU,← Real.rpow_add hU]; congr 1; ring
  have e₄ : U^(2*a+3) = x*R := by
    rw [← e₁]; dsimp only [x]; rw [← Real.rpow_add hU]; congr 1; ring
  have e₅ : U^(3*a+4) = x^2*R := by
    rw [← e₁,← e₂,← Real.rpow_add hU]; congr 1; ring
  have e₆ : U^(4*a+5) = P := by
    dsimp only [P]; rw [← e₁,← e₃,← Real.rpow_add hU]; congr 1; ring
  have e₇ : W^(m-2) = B := by
    dsimp only [B,Z]
    conv_rhs => lhs; rw [← Real.rpow_one W]
    rw [← Real.rpow_add hW]; congr 1; ring
  have e₈ : W^(m-1) = W*B := by
    rw [← e₇]
    conv_rhs => lhs; rw [← Real.rpow_one W]
    rw [← Real.rpow_add hW]; congr 1; ring
  have e₉ : W^(2*m-3) = D := by
    dsimp only [D,q,Z]; rw [← Real.rpow_add hW]; congr 1; ring
  have e₁₀ : W^(2*m-2) = W*D := by
    rw [← e₉]
    conv_rhs => lhs; rw [← Real.rpow_one W]
    rw [← Real.rpow_add hW]; congr 1; ring
  have e₁₁ : W^(2*m-1) = W^2*D := by
    rw [← e₉,← Real.rpow_natCast,← Real.rpow_add hW]
    congr 1
    push_cast
    ring
  rw [e₁,e₂,e₃,e₄,e₅,e₆,e₇,e₈,e₉,e₁₀,e₁₁]
  suffices H : (x^3+A+Z*u)*(R+W^2*D)+2*(x^2+A)*(x*R+R*J+W*D)+
    (x+J)*(x^2*R+R*A+D)+(x*R+R*J+W*D)*(x+F)^2+
    4*(R+W^2*D)*(x+F)*(x^2+E)+2*U*(x^2+E)^2+2*U*(x+F)*(x^3+Z*u+x*A) ≤
    (40+40*K+2*K^2)*(P+Q+Z) by
    simpa only [A,J,E,F,Q,Z,mul_assoc] using H
  nlinarith only [hL3R1,hL2R2,hL1R3,hR2F1,hR1F12,hUF2,hUF13,
    hP,hQ,hz,mul_nonneg hK hP,mul_nonneg hK hQ,mul_nonneg hK hz,
    mul_nonneg (sq_nonneg K) hP,mul_nonneg (sq_nonneg K) hQ]

end CriticalCollapse.EpsChainB
