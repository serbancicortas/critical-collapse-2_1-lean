module

public import CriticalCollapse.Proofs.RrChainB.CurveData

@[expose] public section
namespace CriticalCollapse.RrChainB

/-- Graph node RR-64-A, part C (RR-64A-CLOSE §2.3). The three chain-rule
polynomials preserve the weight when `v = -|V|^(2m)`. The bound uses the
upper bound on the real index and is uniform in the evaluation point. -/
theorem rr64A_curvePowerJetWeights {m N X β A f₁ f₂ f₃ : ℝ}
    (hm : 1 ≤ m) (hmN : m ≤ N) (hX : 0 < X)
    (hf₁ : |f₁| ≤ A*X^(β-2*m))
    (hf₂ : |f₂| ≤ A*X^(β-4*m))
    (hf₃ : |f₃| ≤ A*X^(β-6*m)) :
    let j₁ := 2*m*X^(2*m-1)
    let j₂ := -(2*m)*(2*m-1)*X^(2*m-2)
    let j₃ := 2*m*(2*m-1)*(2*m-2)*X^(2*m-3)
    |j₁*f₁| ≤ (2*N)*A*X^(β-1) ∧
    |j₂*f₁+j₁^2*f₂| ≤ 2*(2*N)^2*A*X^(β-2) ∧
    |j₃*f₁+3*j₁*j₂*f₂+j₁^3*f₃| ≤ 5*(2*N)^3*A*X^(β-3) := by
  intro j₁ j₂ j₃
  let M := 2*m
  let L := 2*N
  have hM : 0 ≤ M := by dsimp [M]; linarith
  have hML : M ≤ L := by dsimp [M,L]; linarith
  have hL : 0 ≤ L := hM.trans hML
  have hB₁ : |j₁| ≤ L*X^(M-1) := by
    dsimp only [j₁]
    rw [abs_of_nonneg (by positivity : 0 ≤ 2*m*X^(2*m-1))]
    exact mul_le_mul_of_nonneg_right hML (by positivity)
  have hB₂ : |j₂| ≤ L^2*X^(M-2) := by
    change |(-M)*(M-1)*X^(M-2)| ≤ _
    rw [abs_mul,abs_mul,abs_neg,abs_of_nonneg hM,abs_of_nonneg (by dsimp [M]; linarith : 0 ≤ M-1),
      abs_of_pos (Real.rpow_pos_of_pos hX _),pow_two]
    gcongr <;> linarith
  have hB₃ : |j₃| ≤ L^3*X^(M-3) := by
    change |M*(M-1)*(M-2)*X^(M-3)| ≤ _
    have hM₁ : 0 ≤ M-1 := by dsimp [M]; linarith
    have hM₂ : 0 ≤ M-2 := by dsimp [M]; linarith
    rw [abs_of_nonneg (by positivity : 0 ≤ M*(M-1)*(M-2)*X^(M-3)),pow_succ,pow_two]
    gcongr <;> linarith
  have bound {j f l a b : ℝ} (hj : |j| ≤ l*X^a) (hf : |f| ≤ A*X^b) :
      |j*f| ≤ l*A*X^(a+b) := by
    rw [abs_mul]
    calc
      _ ≤ (l*X^a)*(A*X^b) := mul_le_mul hj hf (abs_nonneg _) (le_trans (abs_nonneg _) hj)
      _ = _ := by rw [Real.rpow_add hX]; ring
  have powBound {j l a : ℝ} {k : ℕ} (hj : |j| ≤ l*X^a) :
      |j^k| ≤ l^k*X^(a*k) := by
    rw [abs_pow,show X^(a*(k:ℝ)) = (X^a)^k by rw [Real.rpow_mul hX.le,Real.rpow_natCast],← mul_pow]
    gcongr
  have factor {j k l a b : ℝ} (hj : |j| ≤ l*X^a) (hk : |k| ≤ L^2*X^b) :
      |3*j*k| ≤ (3*l*L^2)*X^(a+b) := by
    rw [abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<3),Real.rpow_add hX]
    calc
      _ ≤ 3*(l*X^a)*(L^2*X^b) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hj (by norm_num)) hk (abs_nonneg _)
          (mul_nonneg (by norm_num) ((abs_nonneg _).trans hj))
      _ = _ := by ring
  have H₁ := bound hB₁ hf₁
  have H₂ := bound hB₂ hf₁
  have H₃ := bound (powBound (k := 2) hB₁) hf₂
  have H₄ := bound hB₃ hf₁
  have H₅ := bound (factor hB₁ hB₂) hf₂
  have H₆ := bound (powBound (k := 3) hB₁) hf₃
  rw [show M-1+(β-2*m) = β-1 by dsimp [M]; ring] at H₁
  rw [show M-2+(β-2*m) = β-2 by dsimp [M]; ring] at H₂
  rw [show (M-1)*((2:ℕ):ℝ)+(β-4*m) = β-2 by dsimp [M]; ring] at H₃
  rw [show M-3+(β-2*m) = β-3 by dsimp [M]; ring] at H₄
  rw [show M-1+(M-2)+(β-4*m) = β-3 by dsimp [M]; ring] at H₅
  rw [show (M-1)*((3:ℕ):ℝ)+(β-6*m) = β-3 by dsimp [M]; ring] at H₆
  refine ⟨H₁,?_,?_⟩
  · exact (abs_add_le _ _).trans ((add_le_add H₂ H₃).trans_eq (by change _ = 2*L^2*A*X^(β-2); ring))
  · calc
      _ ≤ |j₃*f₁+3*j₁*j₂*f₂| + |j₁^3*f₃| := abs_add_le _ _
      _ ≤ |j₃*f₁| + |3*j₁*j₂*f₂| + |j₁^3*f₃| := add_le_add_left (abs_add_le _ _) _
      _ ≤ _ := (add_le_add (add_le_add H₄ H₅) H₆).trans_eq (by change _ = 5*L^3*A*X^(β-3); ring)

end CriticalCollapse.RrChainB
