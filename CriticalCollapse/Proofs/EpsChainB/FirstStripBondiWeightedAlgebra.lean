module

public import CriticalCollapse.Proofs.EpsChainB.FirstStripBondiScalarJets

@[expose] public section

namespace CriticalCollapse.EpsChainB

/-- RIIE1-E (E4), Bondi conversion. Divide a two-term outgoing bound
by a positive radius weight, keeping the leading exponent and the
outgoing factor in separate terms. -/
private theorem quotientWeight {U E C L K k d q N D : ℝ}
    (hU : 0 < U) (hU₁ : U ≤ 1) (hE : 0 ≤ E) (hC : 0 ≤ C)
    (hL : 0 ≤ L) (hK : 0 < K) (hq : q ≤ -d)
    (hD : K*U^d ≤ D) (hN : |N| ≤ C*(U^(k+d)+L*E)) :
    |N/D| ≤ (C/K)*(U^k+L*E*U^q) := by
  have hBase : 0 < K*U^d := by positivity
  have hPos := hBase.trans_le hD
  rw [abs_div,abs_of_pos hPos]
  calc
    _ ≤ (C*(U^(k+d)+L*E))/(K*U^d) := by
      exact (div_le_div_of_nonneg_right hN hPos.le).trans
        (div_le_div_of_nonneg_left ((abs_nonneg _).trans hN) hBase hD)
    _ = (C/K)*(U^k+L*E*U^(-d)) := by
      rw [Real.rpow_add hU,Real.rpow_neg hU.le]
      field_simp [hK.ne', (Real.rpow_pos_of_pos hU d).ne']
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (add_le_add_right (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_ge hU hU₁ hq) (mul_nonneg hL hE)) _)
      (div_nonneg hC hK.le)

/-- RIIE1-E (E4), Bondi conversion. Products of terms carrying the
outgoing weight still carry that weight, uniformly down to zero. -/
private theorem productWeight {U E x y A B k l r s : ℝ}
    (hU : 0 < U) (hU₁ : U ≤ 1) (hE : 0 ≤ E) (hE₁ : E ≤ 1)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hr : r ≤ k) (hs : s ≤ l)
    (hx : |x| ≤ A*(U^k+E*U^r)) (hy : |y| ≤ B*(U^l+E*U^s)) :
    |x*y| ≤ (A*B)*(U^(k+l)+3*E*U^(r+s)) := by
  have h₁ := Real.rpow_le_rpow_of_exponent_ge hU hU₁ hr
  have h₂ := Real.rpow_le_rpow_of_exponent_ge hU hU₁ hs
  have h₃ : E*E ≤ E := by simpa using mul_le_mul_of_nonneg_left hE₁ hE
  have hCross₁ : U^k*(E*U^s) ≤ E*(U^r*U^s) := by
    rw [mul_comm (U^k),mul_assoc,mul_comm (U^s)]
    gcongr
  have hCross₂ : E*U^r*U^l ≤ E*(U^r*U^s) := by
    rw [mul_assoc]
    gcongr
  have hCross₃ : E*U^r*(E*U^s) ≤ E*(U^r*U^s) := calc
    _ = (E*E)*(U^r*U^s) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right h₃ (by positivity)
  rw [abs_mul]
  calc
    _ ≤ (A*(U^k+E*U^r))*(B*(U^l+E*U^s)) :=
      mul_le_mul hx hy (abs_nonneg _) (by positivity)
    _ = (A*B)*((U^k+E*U^r)*(U^l+E*U^s)) := by ring
    _ ≤ _ := by
      rw [Real.rpow_add hU,Real.rpow_add hU]
      apply mul_le_mul_of_nonneg_left _ (mul_nonneg hA hB)
      linarith only [hCross₁,hCross₂,hCross₃,
        show (U^k+E*U^r)*(U^l+E*U^s) = U^k*U^l + U^k*(E*U^s) +
          E*U^r*U^l+E*U^r*(E*U^s) by ring]

/-- RIIE1-E (E4), Bondi conversion in the real outgoing chart.
The leading radial scalar weights follow from the pure incoming
terms in C23. The remaining terms retain the half outgoing power. -/
theorem firstStrip_bondiScalarWeightedAlgebra {κ C K : ℝ}
    (hκ : 0 < κ) (hC : 0 < C) (hK : 1 ≤ K) :
    ∃ M > 0, ∀ {U W T a m r ν p₁ p₂ p₃ r₂ r₃ f₁ f₂ f₃ : ℝ},
      0 < U → U ≤ 1 → 0 < W → W ≤ 1 → 0 < T →
      0 ≤ a → a ≤ 1 → (7/2:ℝ) ≤ m →
      W^(m-2)*T^(-(1/2):ℝ) ≤ K*W^(1/2:ℝ) →
      κ*U ≤ r → κ*(U^(a+2)+W^(2*m-1)) ≤ ν →
      |p₁| ≤ C*(W^(m-1)*U^(-(1/2):ℝ)+U^(a+1)) →
      |r₂| ≤ C*(U^(2*a+3)+U^(a+2)*W^(m-1)*T^(-(1/2):ℝ)+W^(2*m-2)) →
      |r₃| ≤ C*(U^(3*a+4)+U^(a+2)*W^(m-2)*T^(-(1/2):ℝ)+W^(2*m-3)) →
      |Real.sqrt r*p₂| ≤ C*(W^(m-2)+U^(2*a+5/2)) →
      |Real.sqrt r*p₃| ≤ C*(U^(3*a+7/2)+W^(m-3)+W^(m-2)*T^(-(1/2):ℝ)*U^(a+3/2)) →
      f₁ = p₁/ν → f₂ = (p₂-r₂*f₁)/ν^2 →
      f₃ = (p₃-r₃*f₁)/ν^3-3*r₂*f₂/ν^2 →
      |f₁| ≤ M*(U^(-1:ℝ)+W^(1/2:ℝ)*U^(-4:ℝ)) ∧
      |f₂| ≤ M*(U^(-2:ℝ)+W^(1/2:ℝ)*U^(-10:ℝ)) ∧
      |f₃| ≤ M*(U^(-3:ℝ)+W^(1/2:ℝ)*U^(-16:ℝ)) := by
  let A := C/κ
  let B := C/((Real.sqrt κ)*κ^2)
  let G := C/((Real.sqrt κ)*κ^3)
  let L := C/κ^2
  let N := C/κ^3
  let B₂ := B+3*L*(K+1)*A
  let B₃ := G*(K+1)+3*N*(K+1)*A+9*L*(K+1)*B₂
  have hK₀ := zero_le_one.trans hK
  have hL : 0 ≤ L := by dsimp [L]; positivity
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hN : 0 ≤ N := by dsimp [N]; positivity
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hG : 0 ≤ G := by dsimp [G]; positivity
  have hB₂ : 0 ≤ B₂ := by dsimp [B₂]; positivity
  have hB₃ : 0 ≤ B₃ := by dsimp [B₃]; positivity
  refine ⟨1+A+B₂+B₃,by positivity,?_⟩
  intro U W T a m r ν p₁ p₂ p₃ r₂ r₃ f₁ f₂ f₃
    hU hU₁ hW hW₁ hT ha ha₁ hm hCurve hr hν hp₁ hr₂ hr₃ hp₂ hp₃ hf₁ hf₂ hf₃
  let E := W^(1/2:ℝ)
  have hE : 0 ≤ E := by positivity
  have hE₁ : E ≤ 1 := Real.rpow_le_one hW.le hW₁ (by norm_num)
  have hw {z : ℝ} (hz : (1/2:ℝ) ≤ z) : W^z ≤ E :=
    Real.rpow_le_rpow_of_exponent_ge hW hW₁ hz
  have hu {z : ℝ} (hz : 0 ≤ z) : U^z ≤ 1 := Real.rpow_le_one hU.le hU₁ hz
  have hν' : κ*U^(a+2) ≤ ν := (mul_le_mul_of_nonneg_left
    (le_add_of_nonneg_right (Real.rpow_nonneg hW.le _)) hκ.le).trans hν
  have hνpos : 0 < ν := (by positivity : 0 < κ*U^(a+2)).trans_le hν'
  have hrpos : 0 < r := (mul_pos hκ hU).trans_le hr
  have hSqrt : Real.sqrt κ*U^(1/2:ℝ) ≤ Real.sqrt r := by
    rw [← Real.sqrt_eq_rpow,← Real.sqrt_mul hκ.le]
    exact Real.sqrt_le_sqrt hr
  have hDen (j : ℕ) : κ^j*U^((j:ℝ)*(a+2)) ≤ ν^j := by
    have H := pow_le_pow_left₀ (by positivity : 0 ≤ κ*U^(a+2)) hν' j
    rw [mul_pow,← Real.rpow_natCast (U^(a+2)),← Real.rpow_mul hU.le,mul_comm (a+2)] at H
    exact H
  have hSqrtDen (j : ℕ) :
      (Real.sqrt κ*κ^j)*U^(1/2+(j:ℝ)*(a+2)) ≤ Real.sqrt r*ν^j := by
    rw [Real.rpow_add hU,mul_mul_mul_comm]
    exact mul_le_mul hSqrt (hDen j) (by positivity) (by positivity)
  have hCurve₁ : W^(m-1)*T^(-(1/2):ℝ) ≤ K*E :=
    (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_ge hW hW₁ (by linarith)) 
      (by positivity)).trans hCurve
  have hR₂ : |r₂| ≤ C*(U^((-1:ℝ)+2*(a+2))+(K+1)*E) := by
    apply hr₂.trans
    apply mul_le_mul_of_nonneg_left _ hC.le
    rw [show (-1:ℝ)+2*(a+2) = 2*a+3 by ring,mul_assoc]
    have H := (mul_le_of_le_one_left (by positivity : 0 ≤ W^(m-1)*T^(-(1/2):ℝ))
      (hu (by linarith : 0 ≤ a+2))).trans hCurve₁
    linarith only [H,hw (show (1/2:ℝ) ≤ 2*m-2 by linarith)]
  have hR₃ : |r₃| ≤ C*(U^((-2:ℝ)+3*(a+2))+(K+1)*E) := by
    apply hr₃.trans
    apply mul_le_mul_of_nonneg_left _ hC.le
    rw [show (-2:ℝ)+3*(a+2) = 3*a+4 by ring,mul_assoc]
    have H := (mul_le_of_le_one_left (by positivity : 0 ≤ W^(m-2)*T^(-(1/2):ℝ))
      (hu (by linarith : 0 ≤ a+2))).trans hCurve
    linarith only [H,hw (show (1/2:ℝ) ≤ 2*m-3 by linarith)]
  have hP₂ : |Real.sqrt r*p₂| ≤ C*(U^((-2:ℝ)+(1/2+2*(a+2)))+1*E) := by
    apply hp₂.trans
    apply mul_le_mul_of_nonneg_left _ hC.le
    rw [show (-2:ℝ)+(1/2+2*(a+2)) = 2*a+5/2 by ring]
    linarith only [hw (show (1/2:ℝ) ≤ m-2 by linarith)]
  have hP₃ : |Real.sqrt r*p₃| ≤ C*(U^((-3:ℝ)+(1/2+3*(a+2)))+(K+1)*E) := by
    apply hp₃.trans
    apply mul_le_mul_of_nonneg_left _ hC.le
    rw [show (-3:ℝ)+(1/2+3*(a+2)) = 3*a+7/2 by ring]
    have H := (mul_le_of_le_one_right (by positivity : 0 ≤ W^(m-2)*T^(-(1/2):ℝ))
      (hu (by linarith : 0 ≤ a+3/2))).trans hCurve
    linarith only [H,hw (show (1/2:ℝ) ≤ m-3 by linarith)]
  have hf : |f₁| ≤ A*(U^(-1:ℝ)+E*U^(-4:ℝ)) := by
    rw [hf₁,abs_div,abs_of_pos hνpos]
    apply (div_le_iff₀ hνpos).mpr
    have hEpow := (mul_le_mul_of_nonneg_right (hw (show (1/2:ℝ) ≤ m-1 by linarith))
      (by positivity : 0 ≤ U^(-(1/2):ℝ)))
    have hCompare : U^(-(1/2):ℝ) ≤ U^((-4:ℝ)+(a+2)) :=
      Real.rpow_le_rpow_of_exponent_ge hU hU₁ (by linarith)
    calc
      _ ≤ C*(W^(m-1)*U^(-(1/2):ℝ)+U^(a+1)) := hp₁
      _ ≤ C*(U^((-1:ℝ)+(a+2))+E*U^((-4:ℝ)+(a+2))) := by
        rw [show (-1:ℝ)+(a+2) = a+1 by ring]
        have H := hEpow.trans (mul_le_mul_of_nonneg_left hCompare hE)
        exact mul_le_mul_of_nonneg_left (by linarith only [H]) hC.le
      _ = A*(U^(-1:ℝ)+E*U^(-4:ℝ))*(κ*U^(a+2)) := by
        rw [Real.rpow_add hU (-1) (a+2),Real.rpow_add hU (-4) (a+2)]
        dsimp only [A]
        field_simp [hκ.ne']
      _ ≤ _ := mul_le_mul_of_nonneg_left hν' (by positivity)
  have hQ₂ : |r₂/ν^2| ≤ (L*(K+1))*(U^(-1:ℝ)+E*U^(-6:ℝ)) := by
    apply (quotientWeight hU hU₁ hE hC.le (by positivity) (pow_pos hκ 2)
      (show (-6:ℝ) ≤ -(2*(a+2)) by linarith) (by simpa using hDen 2) hR₂).trans
    change L*(U^(-1:ℝ)+(K+1)*E*U^(-6:ℝ)) ≤ _
    have hAux : U^(-1:ℝ) ≤ (K+1)*U^(-1:ℝ) := le_mul_of_one_le_left (by positivity) (by linarith)
    nlinarith only [mul_le_mul_of_nonneg_left hAux hL]
  have hQ₃ : |r₃/ν^3| ≤ (N*(K+1))*(U^(-2:ℝ)+E*U^(-9:ℝ)) := by
    apply (quotientWeight hU hU₁ hE hC.le (by positivity) (pow_pos hκ 3)
      (show (-9:ℝ) ≤ -(3*(a+2)) by linarith) (by simpa using hDen 3) hR₃).trans
    change N*(U^(-2:ℝ)+(K+1)*E*U^(-9:ℝ)) ≤ _
    have hAux : U^(-2:ℝ) ≤ (K+1)*U^(-2:ℝ) := le_mul_of_one_le_left (by positivity) (by linarith)
    nlinarith only [mul_le_mul_of_nonneg_left hAux hN]
  have hS₂ : |p₂/ν^2| ≤ B*(U^(-2:ℝ)+E*U^(-7:ℝ)) := by
    have H := quotientWeight hU hU₁ hE hC.le zero_le_one (by positivity : 0 < Real.sqrt κ*κ^2)
      (show (-7:ℝ) ≤ -(1/2+2*(a+2)) by linarith) (by simpa using hSqrtDen 2) hP₂
    rwa [mul_div_mul_left _ _ (Real.sqrt_pos.mpr hrpos).ne',one_mul] at H
  have hS₃ : |p₃/ν^3| ≤ G*(K+1)*(U^(-3:ℝ)+E*U^(-10:ℝ)) := by
    have H := quotientWeight hU hU₁ hE hC.le (by positivity) (by positivity : 0 < Real.sqrt κ*κ^3)
      (show (-10:ℝ) ≤ -(1/2+3*(a+2)) by linarith) (by simpa using hSqrtDen 3) hP₃
    rw [mul_div_mul_left _ _ (Real.sqrt_pos.mpr hrpos).ne'] at H
    apply H.trans
    change G*(U^(-3:ℝ)+(K+1)*E*U^(-10:ℝ)) ≤ _
    have hAux : U^(-3:ℝ) ≤ (K+1)*U^(-3:ℝ) := le_mul_of_one_le_left (by positivity) (by linarith)
    nlinarith only [mul_le_mul_of_nonneg_left hAux hG]
  have combine {k q q' : ℝ} (hqq : q' ≤ q) :
      U^k+E*U^q ≤ U^k+E*U^q' :=
    add_le_add_right (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge hU hU₁ hqq) hE) _
  have hTwo : |f₂| ≤ B₂*(U^(-2:ℝ)+E*U^(-10:ℝ)) := by
    have hProd := productWeight hU hU₁ hE hE₁ (by positivity) hA
      (by norm_num) (by norm_num) hQ₂ hf
    rw [show (-1:ℝ)+(-1) = -2 by norm_num,show (-6:ℝ)+(-4) = -10 by norm_num] at hProd
    rw [hf₂,sub_div,show r₂*f₁/ν^2 = (r₂/ν^2)*f₁ by ring]
    apply (abs_sub _ _).trans
    have hS := hS₂.trans (mul_le_mul_of_nonneg_left (combine (by norm_num : (-10:ℝ) ≤ -7)) hB)
    dsimp only [B₂]
    have H := mul_le_mul_of_nonneg_left
      (show U^(-2:ℝ)+3*E*U^(-10:ℝ) ≤ 3*(U^(-2:ℝ)+E*U^(-10:ℝ)) by
        nlinarith only [Real.rpow_nonneg hU.le (-2)]) (by positivity : 0 ≤ L*(K+1)*A)
    linarith only [hS,hProd,H]
  have hThree : |f₃| ≤ B₃*(U^(-3:ℝ)+E*U^(-16:ℝ)) := by
    have hProd₁ := productWeight hU hU₁ hE hE₁ (by positivity) hA
      (by norm_num) (by norm_num) hQ₃ hf
    have hProd₂ := productWeight hU hU₁ hE hE₁ (by positivity) hB₂
      (by norm_num) (by norm_num) hQ₂ hTwo
    rw [show (-2:ℝ)+(-1) = -3 by norm_num,show (-9:ℝ)+(-4) = -13 by norm_num] at hProd₁
    rw [show (-1:ℝ)+(-2) = -3 by norm_num,show (-6:ℝ)+(-10) = -16 by norm_num] at hProd₂
    have hDom (q : ℝ) (hq : (-16:ℝ) ≤ q) :
        U^(-3:ℝ)+3*E*U^q ≤ 3*(U^(-3:ℝ)+E*U^(-16:ℝ)) := by
      have H := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge hU hU₁ hq)
        (show 0 ≤ 3*E by positivity)
      linarith only [H,Real.rpow_nonneg hU.le (-3)]
    have H₁ := hProd₁.trans (mul_le_mul_of_nonneg_left (hDom (-13) (by norm_num)) (by positivity))
    have H₂ := hProd₂.trans (mul_le_mul_of_nonneg_left (hDom (-16) le_rfl) (by positivity))
    have hS := hS₃.trans (mul_le_mul_of_nonneg_left
      (combine (by norm_num : (-16:ℝ) ≤ -10)) (by positivity))
    rw [hf₃,sub_div,show r₃*f₁/ν^3 = (r₃/ν^3)*f₁ by ring,
      show 3*r₂*f₂/ν^2 = 3*((r₂/ν^2)*f₂) by ring]
    apply (abs_sub _ _).trans
    apply (add_le_add_left (abs_sub _ _) _).trans
    rw [abs_mul 3, abs_of_pos (by norm_num : (0:ℝ) < 3)]
    dsimp only [B₃]
    linarith only [hS,H₁,H₂]
  exact ⟨hf.trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity)),
    hTwo.trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity)),
    hThree.trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity))⟩

end CriticalCollapse.EpsChainB
