module

public import CriticalCollapse.Proofs.P5a288.Absorption

@[expose] public section
namespace CriticalCollapse.P5a288
open Finset

/-- Graph node P5IMP-A4 (P51-P52-IMPROVE L97–99): the recursion for
K^(i) has the closed form C(1+C)^i. -/
theorem improvementCoefficient_sum (C : ℝ) (i : ℕ) :
    1 + ∑ j ∈ range i, C*(1+C)^j = (1+C)^i := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [sum_range_succ, ← add_assoc, ih, pow_succ]
    ring

/-- Graph nodes P5IMP-A4 and P5IMP-A1 (P51-P52-IMPROVE L97–99,
L145–147): the finite weighted triangular recurrence has a uniform
coefficient depending only on C and k. This proves the induction at the
same point, without feeding the bootstrap bound back into its right side.
The cubic case is A4; the linear case is the radius induction. -/
theorem weighted_triangular_induction (C : ℝ) (hC : 0 ≤ C) (k : ℕ) :
    ∃ K : ℝ, 0 < K ∧ ∀ (x A w d : ℝ), 0 < x → 0 ≤ A →
      ∀ E : ℕ → ℝ,
      (∀ i ≤ k, E i ≤ C*(A*x^(((i:ℝ)+1)*w+d) +
        ∑ j ∈ range i, x^(((i-j:ℕ):ℝ)*w)*E j)) →
      ∀ i ≤ k, E i ≤ K*A*x^(((i:ℝ)+1)*w+d) := by
  refine ⟨(1+C)^(k+1), by positivity, ?_⟩
  intro x A w d hx hA E hrec
  have hmajor : ∀ i ≤ k,
      E i ≤ (C*(1+C)^i)*A*x^(((i:ℝ)+1)*w+d) := by
    intro i
    induction i using Nat.strong_induction_on with
    | h i ih =>
      intro hik
      have hsum : (∑ j ∈ range i, x^(((i-j:ℕ):ℝ)*w)*E j) ≤
          (∑ j ∈ range i, C*(1+C)^j) * (A*x^(((i:ℝ)+1)*w+d)) := by
        rw [sum_mul]
        apply sum_le_sum
        intro j hj
        have hji : j < i := mem_range.mp hj
        have hb := mul_le_mul_of_nonneg_left (ih j hji (by omega))
          (Real.rpow_nonneg hx.le (((i-j:ℕ):ℝ)*w))
        apply hb.trans_eq
        have hcast : ((i-j:ℕ):ℝ) + (j:ℝ) = (i:ℝ) := by
          exact_mod_cast (Nat.sub_add_cancel hji.le)
        calc
          x^(((i-j:ℕ):ℝ)*w) * ((C*(1+C)^j)*A*x^(((j:ℝ)+1)*w+d)) =
              (C*(1+C)^j)*A *
                (x^(((i-j:ℕ):ℝ)*w)*x^(((j:ℝ)+1)*w+d)) := by ring
          _ = (C*(1+C)^j)*A*x^(((i:ℝ)+1)*w+d) := by
            rw [← Real.rpow_add hx]
            congr 2
            calc
              _ = (((i-j:ℕ):ℝ)+(j:ℝ)+1)*w+d := by ring
              _ = _ := by rw [hcast]
          _ = _ := by ring
      calc
        E i ≤ C*(A*x^(((i:ℝ)+1)*w+d) +
            ∑ j ∈ range i, x^(((i-j:ℕ):ℝ)*w)*E j) := hrec i hik
        _ ≤ C*(A*x^(((i:ℝ)+1)*w+d) +
            (∑ j ∈ range i, C*(1+C)^j)*(A*x^(((i:ℝ)+1)*w+d))) := by gcongr
        _ = C*(1+∑ j ∈ range i, C*(1+C)^j)*A*x^(((i:ℝ)+1)*w+d) := by ring
        _ = _ := by rw [improvementCoefficient_sum]
  intro i hik
  apply (hmajor i hik).trans
  have hbase : 1 ≤ 1+C := by linarith
  have hcoef : C*(1+C)^i ≤ (1+C)^(k+1) := calc
    _ ≤ (1+C)*(1+C)^i := by gcongr; linarith
    _ = (1+C)^(i+1) := by rw [pow_succ]; ring
    _ ≤ (1+C)^(k+1) := pow_le_pow_right₀ hbase (by omega)
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hcoef hA)
    (Real.rpow_nonneg hx.le _)

end CriticalCollapse.P5a288
