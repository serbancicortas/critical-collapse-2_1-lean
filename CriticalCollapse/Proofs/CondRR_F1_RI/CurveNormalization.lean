module

public import CriticalCollapse.Proofs.RrChainC.CurveNormalizedJetPullback

@[expose] public section

namespace CriticalCollapse.Cond

open Set RrChainB RrChainC

set_option autoImplicit false

/-- The normalized jets on a matching fibre retain their weights when
the anomaly is nonnegative at the evaluation point. -/
theorem rrF1RI_normalizedLapseWeights {E F L : ℝ → ℝ} {a V m X M B lead : ℝ}
    (hJ : a < V) (hX : 0 < X) (hX₁ : X ≤ 1) (hV : V ≠ 0) (hV₁ : |V| ≤ 1)
    (hM : 0 ≤ M) (hB : 0 ≤ B)
    (hE : ContDiffOn ℝ 2 E (Icc a V))
    (hF : ∀ y ∈ Icc a V, HasDerivWithinAt F (Real.exp (E y)) (Icc a V) y)
    (hL : ContDiffOn ℝ 3 L (Icc a V))
    (hEpos : 0 ≤ E V)
    (hE₁ : |derivWithin E (Icc a V) V| ≤ B)
    (hE₂ : |iteratedDerivWithin 2 E (Icc a V) V| ≤ B/|V|)
    (hL₁ : |derivWithin L (Icc a V) V| ≤ M*(|V|^(m-1)*X^(-(1/2):ℝ)))
    (hL₂ : |iteratedDerivWithin 2 L (Icc a V) V| ≤ M*(|V|^(m-2)*X^(-(1/2):ℝ)))
    (hL₃ : |iteratedDerivWithin 3 L (Icc a V) V-lead| ≤ M*|V|^(m-2)) :
    let g := L ∘ Function.invFunOn F (Icc a V)
    let K := Icc (F a) (F V)
    let C := (1+4*B+2*B^2)*M
    |derivWithin g K (F V)| ≤ C*(|V|^(m-1)*X^(-(1/2):ℝ)) ∧
    |iteratedDerivWithin 2 g K (F V)| ≤ C*(|V|^(m-2)*X^(-(1/2):ℝ)) ∧
    |iteratedDerivWithin 3 g K (F V)-Real.exp (-3*E V)*lead| ≤
      C*(|V|^(m-2)*X^(-(1/2):ℝ)) := by
  intro g K C
  let J := Icc a V
  let x := |V|
  let S := x^(m-2)*X^(-(1/2):ℝ)
  have hx : 0 < x := abs_pos.mpr hV
  have hS : 0 ≤ S := by dsimp [S]; positivity
  have hweight : x^(m-1)*X^(-(1/2):ℝ) = x*S := by
    dsimp only [S]
    rw [show m-1 = 1+(m-2) by ring, Real.rpow_add hx, Real.rpow_one]
    ring
  change |derivWithin L J V| ≤ M*(x^(m-1)*X^(-(1/2):ℝ)) at hL₁
  rw [hweight] at hL₁
  have hL₁' : |derivWithin L J V| ≤ M*S :=
    hL₁.trans (mul_le_mul_of_nonneg_left (mul_le_of_le_one_left hS hV₁) hM)
  have hXinv : 1 ≤ X^(-(1/2):ℝ) := Real.one_le_rpow_of_pos_of_le_one_of_nonpos hX hX₁ (by norm_num)
  have hL₃' : |iteratedDerivWithin 3 L J V-lead| ≤ M*S := by
    apply hL₃.trans
    exact mul_le_mul_of_nonneg_left (le_mul_of_one_le_right (by positivity) hXinv) hM
  have hVJ : V ∈ J := ⟨hJ.le,le_rfl⟩
  obtain ⟨d₁,d₂,_⟩ := rrF1T2_normalizedJetPullback hJ hVJ hE hF hL
  have d₃ := (rrF1ChDef_subintervalThird hJ hE hF hL hVJ).2
  have Ebound {k : ℝ} (hk : 0 ≤ k) : Real.exp (-k*E V) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by nlinarith only [mul_nonneg hk hEpos])
  have b₁ : |derivWithin E J V * derivWithin L J V| ≤ B*(M*S) := by
    rw [abs_mul]
    exact mul_le_mul hE₁ hL₁' (abs_nonneg _) hB
  have b₂ : |(2*(derivWithin E J V)^2-iteratedDerivWithin 2 E J V)*derivWithin L J V| ≤
      (2*B^2+B)*(M*S) := by
    have heSq : (derivWithin E J V)^2 ≤ B^2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hE₁ 2
    have hbSq : |(2*(derivWithin E J V)^2)*derivWithin L J V| ≤ 2*B^2*(M*S) := by
      rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2*(derivWithin E J V)^2)]
      exact mul_le_mul (mul_le_mul_of_nonneg_left heSq (by norm_num)) hL₁' (abs_nonneg _) (by positivity)
    have hbTwo : |iteratedDerivWithin 2 E J V*derivWithin L J V| ≤ B*(M*S) := by
      rw [abs_mul]
      calc
        _ ≤ (B/x)*(M*(x*S)) := mul_le_mul hE₂ hL₁ (abs_nonneg _) (by positivity)
        _ = _ := by field_simp
    rw [sub_mul]
    exact (abs_sub _ _).trans ((add_le_add hbSq hbTwo).trans_eq (by ring))
  have hCM : M ≤ C := by dsimp only [C]; nlinarith only [mul_nonneg hB hM,mul_nonneg (sq_nonneg B) hM]
  have hCB : (1+B)*M ≤ C := by dsimp only [C]; nlinarith only [mul_nonneg hB hM,mul_nonneg (sq_nonneg B) hM]
  refine ⟨?_,?_,?_⟩
  · rw [d₁, hatDerivative, abs_mul, abs_of_pos (Real.exp_pos _)]
    rw [← hweight] at hL₁
    exact (mul_le_of_le_one_left (abs_nonneg _) (by simpa using Ebound (k := 1) one_pos.le)).trans
      (hL₁.trans (mul_le_mul_of_nonneg_right hCM (by positivity)))
  · rw [d₂, rrF1ChDef_second (uniqueDiffOn_Icc hJ) (hE.of_le (by norm_num)) (hL.of_le (by norm_num)) hVJ]
    have hj : derivWithin (derivWithin L J) J V = iteratedDerivWithin 2 L J V := by
      simp only [iteratedDerivWithin_succ,iteratedDerivWithin_zero]
    change |Real.exp (-2*E V)*(derivWithin (derivWithin L J) J V-
      derivWithin E J V*derivWithin L J V)| ≤ C*S
    rw [hj]
    rw [abs_mul, abs_of_pos (Real.exp_pos _)]
    apply (mul_le_of_le_one_left (abs_nonneg _) (Ebound (by norm_num))).trans
    exact (abs_sub _ _).trans ((add_le_add hL₂ b₁).trans
      (by calc
        _ = ((1+B)*M)*S := by dsimp only [S]; ring
        _ ≤ C*S := mul_le_mul_of_nonneg_right hCB hS))
  · rw [d₃,← mul_sub,abs_mul,abs_of_pos (Real.exp_pos _)]
    apply (mul_le_of_le_one_left (abs_nonneg _) (Ebound (by norm_num))).trans
    have b₃ : |3*derivWithin E J V*iteratedDerivWithin 2 L J V| ≤ 3*B*(M*S) := by
      rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 3)]
      exact mul_le_mul (mul_le_mul_of_nonneg_left hE₁ (by norm_num)) hL₂ (abs_nonneg _) (by positivity)
    convert (abs_add_le (iteratedDerivWithin 3 L J V-lead-
      3*derivWithin E J V*iteratedDerivWithin 2 L J V) _).trans
      ((add_le_add ((abs_sub _ _).trans (add_le_add hL₃' b₃)) b₂).trans_eq
        (show M*S+3*B*(M*S)+(2*B^2+B)*(M*S) = C*S by dsimp only [C]; ring)) using 2 <;> ring

end CriticalCollapse.Cond
