module

public import CriticalCollapse.Proofs.RrChainA.TableActual

@[expose] public section
namespace CriticalCollapse.RrChainE

/-- Graph node RR-64-C1 (RR-63D-64C1 §§1.5, 2.2 and 2.6).
The outgoing scalar difference and the background scalar bound imply the
absolute perturbed scalar bound on the matching curve. The constant uses
the matching curve's lower power comparison. -/
theorem rr64c1_absoluteScalarTrace {n : ℕ} (hn : 4 ≤ n)
    {a eta k C Cbg : ℝ} (ha : a = (2*(n:ℝ)-1)/(2*(n:ℝ)))
    (heta : 0 < eta) (heta₁ : eta ≤ 1) (hk : 0 < k) (hC : 0 ≤ C) :
    let theta := eta/(40*(n:ℝ))
    let d := 1+(a+1)/2-a*(a+1)
    ∀ {X Y eps pe p₀ : ℝ}, 0 < X → X ≤ 1 → 0 < Y → Y ≤ 1 →
      k*X^(a+2) ≤ Y → 0 ≤ eps → eps ≤ 1 →
      |p₀| ≤ Cbg*Y^(-1/2:ℝ)*X^(-1/2:ℝ) →
      |pe-(1-eps)*p₀| ≤ C*eps*(X^(a+1)*Y^(-a)*(X/Y)^theta+X^(d-4*theta)) →
      |pe| ≤ (Cbg + C*(k^(-(a-1/2+theta))+1))*Y^(-1/2:ℝ)*X^(-1/2:ℝ) := by
  intro theta d X Y eps pe p₀ hX hX₁ hY hY₁ hCurve he he₁ hBg hDiff
  have hnR : (4:ℝ) ≤ n := by exact_mod_cast hn
  have hn₀ : (0:ℝ) < n := by positivity
  have hGap : 1-a = 1/(2*(n:ℝ)) := by rw [ha]; field_simp; ring
  have ha₁ : a ≤ 1 := by linarith only [hGap,show 0 < 1/(2*(n:ℝ)) by positivity]
  have haPos : 0 ≤ a := by rw [ha]; exact div_nonneg (by linarith) (by positivity)
  have haSqrt := Real.sq_sqrt haPos
  have ha₀ : (7/8:ℝ) ≤ a :=
    (RrChainA.rrP_sourceParameterBounds hn (haSqrt.trans ha)).1.trans_eq haSqrt
  have ht₀ : 0 ≤ theta := by dsimp [theta]; positivity
  have ht : theta ≤ (1-a)/20 := by
    rw [hGap,div_div,show 2*(n:ℝ)*20 = 40*(n:ℝ) by ring]
    exact div_le_div_of_nonneg_right heta₁ (by positivity)
  let z := a-1/2+theta
  have hz : 0 ≤ z := by dsimp [z]; linarith
  have hd : 0 ≤ d-4*theta := by
    have hθ : 4*theta ≤ (1-a)/5 := by linarith only [ht]
    have hprod := mul_nonneg (sub_nonneg.mpr ha₁) (show 0 ≤ a+13/10 by linarith)
    dsimp only [d]
    nlinarith only [hθ,hprod]
  have hpow : 0 ≤ a+1+theta+1/2-(a+2)*z := by
    have hθ : (a+1)*theta ≤ 1/10 := by
      calc
        _ ≤ 2*theta := mul_le_mul_of_nonneg_right (by linarith only [ha₁]) ht₀
        _ ≤ 1/10 := by linarith only [ht,ha₀]
    have hsum : 0 ≤ 1+a := by linarith
    have hsq : a^2 ≤ 1 := by nlinarith only [mul_nonneg (sub_nonneg.mpr ha₁) hsum]
    calc
      0 ≤ 5/2-a/2-a^2-(a+1)*theta := by linarith only [hθ,hsq,ha₁]
      _ = _ := by dsimp only [z]; ring
  let W := Y^(-1/2:ℝ)*X^(-1/2:ℝ)
  have hW : 0 < W := mul_pos (Real.rpow_pos_of_pos hY _) (Real.rpow_pos_of_pos hX _)
  have hRatio : Y^(-z) ≤ k^(-z)*X^((a+2)*(-z)) := by
    calc
      _ ≤ (k*X^(a+2))^(-z) :=
        Real.rpow_le_rpow_of_nonpos (by positivity) hCurve (neg_nonpos.mpr hz)
      _ = _ := by rw [Real.mul_rpow hk.le (Real.rpow_nonneg hX.le _), Real.rpow_mul hX.le]
  have hTerm :
      (X^(a+1)*Y^(-a)*(X/Y)^theta)/W =
        X^(a+1+theta+1/2)*Y^(-z) := by
    rw [Real.div_rpow hX.le hY.le]
    dsimp only [W]
    rw [show X^(a+1)*Y^(-a)*(X^theta/Y^theta) /
        (Y^(-1/2:ℝ)*X^(-1/2:ℝ)) =
        (X^(a+1)*X^theta/X^(-1/2:ℝ))*(Y^(-a)/Y^theta/Y^(-1/2:ℝ)) by
          rw [div_eq_mul_inv, mul_inv_rev]
          ring]
    rw [← Real.rpow_add hX, ← Real.rpow_sub hX, ← Real.rpow_sub hY, ← Real.rpow_sub hY]
    congr 2 <;> (try dsimp only [z]) <;> ring
  have hOne : X^(a+1)*Y^(-a)*(X/Y)^theta ≤ k^(-z)*W := by
    apply (div_le_iff₀ hW).mp
    rw [hTerm]
    calc
      _ ≤ X^(a+1+theta+1/2)*(k^(-z)*X^((a+2)*(-z))) :=
        mul_le_mul_of_nonneg_left hRatio (by positivity)
      _ = k^(-z)*X^(a+1+theta+1/2-(a+2)*z) := by
        rw [mul_left_comm, ← Real.rpow_add hX]
        congr 2
        ring
      _ ≤ _ := mul_le_of_le_one_right (by positivity) (Real.rpow_le_one hX.le hX₁ hpow)
  have hW₁ : 1 ≤ W :=
    one_le_mul_of_one_le_of_one_le
      (Real.one_le_rpow_of_pos_of_le_one_of_nonpos hY hY₁ (by norm_num))
      (Real.one_le_rpow_of_pos_of_le_one_of_nonpos hX hX₁ (by norm_num))
  have hTwo : X^(d-4*theta) ≤ W := (Real.rpow_le_one hX.le hX₁ hd).trans hW₁
  have hBase : |(1-eps)*p₀| ≤ Cbg*W := by
    rw [abs_mul,abs_of_nonneg (sub_nonneg.mpr he₁)]
    exact (mul_le_of_le_one_left (abs_nonneg p₀) (by linarith only [he])).trans
      (by simpa only [W,mul_assoc] using hBg)
  calc
    |pe| ≤ |pe-(1-eps)*p₀|+|(1-eps)*p₀| := by
      simpa only [sub_add_cancel] using abs_add_le (pe-(1-eps)*p₀) ((1-eps)*p₀)
    _ ≤ C*eps*(X^(a+1)*Y^(-a)*(X/Y)^theta+X^(d-4*theta))+Cbg*W :=
      add_le_add hDiff hBase
    _ ≤ C*(k^(-z)*W+W)+Cbg*W := by
      apply add_le_add_left
      calc
        _ ≤ C*eps*(k^(-z)*W+W) :=
          mul_le_mul_of_nonneg_left (add_le_add hOne hTwo) (mul_nonneg hC he)
        _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hC he₁) (by positivity)
    _ = _ := by dsimp only [W,z]; ring

end CriticalCollapse.RrChainE
