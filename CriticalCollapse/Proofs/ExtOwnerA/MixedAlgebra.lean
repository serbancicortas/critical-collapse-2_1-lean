module

public import Mathlib

@[expose] public section
namespace CriticalCollapse.ExtOwnerA

/-- Graph node P:main-proposition-auxiliary-exterior-region#pointwise-du-phi,
finite induction for L2141: the algebraic commuted equation propagates the
zeroth mixed weight to every lower mixed jet. The coefficient is uniform
in the scale x and exponent w. -/
theorem scalar_mixed_sequence_bound (k : ℕ) (L P Q₀ : ℝ)
    (hL : 0 ≤ L) (hP : 0 ≤ P) (hQ₀ : 0 ≤ Q₀) :
    ∃ Q : ℝ, 0 < Q ∧ ∀ (x w : ℝ), 0 < x →
    ∀ f g alpha beta : ℕ → ℝ,
    (∀ j : ℕ, 1 ≤ j → j ≤ k → |f j| ≤ P*x^((j:ℝ)*w)) →
    (∀ j ≤ k, |alpha j| ≤ L*x^((j:ℝ)*w-1)) →
    (∀ j : ℕ, 1 ≤ j → j ≤ k → |beta j| ≤ L*x^((j:ℝ)*w)) →
    |g 0| ≤ Q₀*x^(-1:ℝ) →
    (∀ i : ℕ, i+1 ≤ k →
      2*g (i+1) = -(∑ j ∈ Finset.range (i+1), (i.choose j:ℝ)*
        (alpha j*f (i-j+1)+beta (j+1)*g (i-j)))) →
    ∀ i ≤ k, |g i| ≤ Q*x^((i:ℝ)*w-1) := by
  let M := Q₀+P+1
  let B := 1+(2:ℝ)^(k+1)*L
  have hM : 0 < M := by dsimp [M]; positivity
  have hB : 1 ≤ B := by
    dsimp [B]
    have hh : 0 ≤ (2:ℝ)^(k+1)*L := by positivity
    linarith
  refine ⟨M*B^k,by positivity,?_⟩
  intro x w hx f g alpha beta hf ha hb hzero heq
  have hmajor : ∀ i ≤ k, |g i| ≤ M*B^i*x^((i:ℝ)*w-1) := by
    intro i
    induction i using Nat.strong_induction_on with
    | h i ih =>
      intro hik
      cases i with
      | zero =>
        simp only [Nat.cast_zero,zero_mul,zero_sub,pow_zero,mul_one]
        exact hzero.trans (mul_le_mul_of_nonneg_right (by dsimp [M]; linarith) (by positivity))
      | succ n =>
        have hn : n ≤ k := by omega
        have hBn : 1 ≤ B^n := one_le_pow₀ hB
        have hPmajor : P ≤ M*B^n := by
          have hPM : P ≤ M := by dsimp [M]; linarith
          exact hPM.trans (by nlinarith)
        have hterm (j : ℕ) (hj : j ∈ Finset.range (n+1)) :
            |alpha j*f (n-j+1)+beta (j+1)*g (n-j)| ≤
              L*(P+M*B^n)*x^(((n:ℝ)+1)*w-1) := by
          have hjn : j ≤ n := by simpa only [Finset.mem_range,Nat.lt_succ_iff] using hj
          have hg : |g (n-j)| ≤ M*B^n*x^(((n-j:ℕ):ℝ)*w-1) := by
            apply (ih (n-j) (by omega) (by omega)).trans
            exact mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hB (Nat.sub_le _ _)) hM.le)
              (by positivity)
          have hfirst : |alpha j*f (n-j+1)| ≤ L*P*x^(((n:ℝ)+1)*w-1) := by
            rw [abs_mul]
            apply (mul_le_mul (ha j (by omega)) (hf (n-j+1) (by omega) (by omega))
              (abs_nonneg _) (by positivity)).trans_eq
            rw [show (L*x^((j:ℝ)*w-1))*(P*x^((↑(n-j+1):ℝ)*w)) =
              L*P*(x^((j:ℝ)*w-1)*x^((↑(n-j+1):ℝ)*w)) by ring,
              ← Real.rpow_add hx]
            congr 2
            rw [Nat.cast_add,Nat.cast_sub hjn,Nat.cast_one]
            ring
          have hsecond : |beta (j+1)*g (n-j)| ≤ L*(M*B^n)*x^(((n:ℝ)+1)*w-1) := by
            rw [abs_mul]
            apply (mul_le_mul (hb (j+1) (by omega) (by omega)) hg
              (abs_nonneg _) (by positivity)).trans_eq
            rw [show (L*x^((↑(j+1):ℝ)*w))*(M*B^n*x^((↑(n-j):ℝ)*w-1)) =
              L*(M*B^n)*(x^((↑(j+1):ℝ)*w)*x^((↑(n-j):ℝ)*w-1)) by ring,
              ← Real.rpow_add hx]
            congr 2
            rw [Nat.cast_add,Nat.cast_sub hjn,Nat.cast_one]
            ring
          exact (abs_add_le _ _).trans (by nlinarith)
        have hsum : |∑ j ∈ Finset.range (n+1), (n.choose j:ℝ)*
            (alpha j*f (n-j+1)+beta (j+1)*g (n-j))| ≤
              (2:ℝ)^n*L*(P+M*B^n)*x^(((n:ℝ)+1)*w-1) := by
          calc
            _ ≤ ∑ j ∈ Finset.range (n+1), |(n.choose j:ℝ)*
                (alpha j*f (n-j+1)+beta (j+1)*g (n-j))| := Finset.abs_sum_le_sum_abs _ _
            _ ≤ ∑ j ∈ Finset.range (n+1), (n.choose j:ℝ)*
                (L*(P+M*B^n)*x^(((n:ℝ)+1)*w-1)) := by
              apply Finset.sum_le_sum
              intro j hj
              rw [abs_mul,abs_of_nonneg (Nat.cast_nonneg _)]
              exact mul_le_mul_of_nonneg_left (hterm j hj) (Nat.cast_nonneg _)
            _ = _ := by
              rw [← Finset.sum_mul]
              have hchoose : (∑ j ∈ Finset.range (n+1), (n.choose j:ℝ)) = (2:ℝ)^n := by
                exact_mod_cast Nat.sum_range_choose n
              rw [hchoose]
              ring
        have hcoef : (2:ℝ)^n*L*(P+M*B^n) ≤ M*B^(n+1) := by
          calc
            _ ≤ (2:ℝ)^k*L*(2*(M*B^n)) :=
              mul_le_mul (mul_le_mul_of_nonneg_right
                (pow_le_pow_right₀ (by norm_num) hn) hL)
                (by linarith) (by positivity) (by positivity)
            _ ≤ B*(M*B^n) := by
              have hLB : 2*(2:ℝ)^k*L ≤ B := by dsimp [B]; rw [pow_succ]; linarith
              nlinarith
            _ = _ := by rw [pow_succ]; ring
        have habs : 2*|g (n+1)| ≤
            (2:ℝ)^n*L*(P+M*B^n)*x^(((n:ℝ)+1)*w-1) := by
          have hh := congrArg abs (heq n (by omega))
          rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2),abs_neg] at hh
          rw [hh]
          exact hsum
        simp only [Nat.cast_add,Nat.cast_one]
        nlinarith [mul_le_mul_of_nonneg_right hcoef
          (Real.rpow_nonneg hx.le (((n:ℝ)+1)*w-1)),abs_nonneg (g (n+1))]
  intro i hi
  exact (hmajor i hi).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hB hi) hM.le) (by positivity))

end CriticalCollapse.ExtOwnerA
