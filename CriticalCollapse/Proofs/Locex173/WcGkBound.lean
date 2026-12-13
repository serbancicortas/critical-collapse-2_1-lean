module

public import Mathlib

/-!
For `G_k` in LOCEX-W (W-c), the estimate
`|G_k| ≤ Σ_a C(k,a) A_k (|ψ_{k−a,t}| + |ψ_{k−a,ρ}|)` combines with Cauchy–Schwarz
over the `2k` terms and the bound `C(k,a) ≤ 2^k` to give `G_k² ≤ 2k·4^k·A_k²·Σ_{j<k}(ψ_{j,t}² + ψ_{j,ρ}²)`.
-/

@[expose] public section

namespace CriticalCollapse.Locex173

open Finset

theorem gk_sq_bound (k : ℕ) (x y z w : ℕ → ℝ) {Ak : ℝ}
    (hx : ∀ a ∈ Icc 1 k, |x a| + |z a| ≤ Ak) :
    (∑ a ∈ Icc 1 k, (k.choose a : ℝ) * (x a * y a - z a * w a)) ^ 2 ≤
      2 * k * 4 ^ k * Ak ^ 2 * ∑ a ∈ Icc 1 k, (y a ^ 2 + w a ^ 2) := by
  set f : ℕ → ℝ := fun a => (k.choose a : ℝ) * Ak * (|y a| + |w a|) with hfdef
  have hf : |∑ a ∈ Icc 1 k, (k.choose a : ℝ) * (x a * y a - z a * w a)| ≤
      ∑ a ∈ Icc 1 k, f a := by
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun a ha => ?_)
    have hxa : |x a| ≤ Ak := le_trans (by linarith [abs_nonneg (z a)]) (hx a ha)
    have hza : |z a| ≤ Ak := le_trans (by linarith [abs_nonneg (x a)]) (hx a ha)
    have hC : (0 : ℝ) ≤ k.choose a := Nat.cast_nonneg _
    rw [abs_mul, abs_of_nonneg hC, hfdef]
    have h1 : |x a * y a - z a * w a| ≤ |x a| * |y a| + |z a| * |w a| := by
      rw [← abs_mul, ← abs_mul]; exact abs_sub _ _
    have h2 : |x a| * |y a| + |z a| * |w a| ≤ Ak * (|y a| + |w a|) := by
      nlinarith [abs_nonneg (y a), abs_nonneg (w a)]
    calc (k.choose a : ℝ) * |x a * y a - z a * w a|
        ≤ (k.choose a : ℝ) * (Ak * (|y a| + |w a|)) :=
          mul_le_mul_of_nonneg_left (h1.trans h2) hC
      _ = (k.choose a : ℝ) * Ak * (|y a| + |w a|) := by ring
  have h2 : (∑ a ∈ Icc 1 k, (k.choose a : ℝ) * (x a * y a - z a * w a)) ^ 2 ≤
      (∑ a ∈ Icc 1 k, f a) ^ 2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) hf 2
  have h3 : (∑ a ∈ Icc 1 k, f a) ^ 2 ≤ (k : ℝ) * ∑ a ∈ Icc 1 k, f a ^ 2 := by
    have := sq_sum_le_card_mul_sum_sq (s := Icc 1 k) (f := f)
    simpa [Nat.card_Icc] using this
  have h4 : ∀ a ∈ Icc 1 k, f a ^ 2 ≤ 2 * 4 ^ k * Ak ^ 2 * (y a ^ 2 + w a ^ 2) := by
    intro a _
    have hCle : (k.choose a : ℝ) ≤ 2 ^ k := by exact_mod_cast Nat.choose_le_two_pow k a
    have hC2 : (k.choose a : ℝ) ^ 2 ≤ 4 ^ k := by
      have := pow_le_pow_left₀ (Nat.cast_nonneg _) hCle 2
      rwa [← pow_mul, mul_comm, pow_mul, show ((2 : ℝ) ^ 2) = 4 by norm_num] at this
    have hyw : (|y a| + |w a|) ^ 2 ≤ 2 * (y a ^ 2 + w a ^ 2) := by
      nlinarith [sq_abs (y a), sq_abs (w a), sq_nonneg (|y a| - |w a|)]
    have hfa : f a ^ 2 = (k.choose a : ℝ) ^ 2 * Ak ^ 2 * (|y a| + |w a|) ^ 2 := by
      rw [hfdef]; ring
    rw [hfa]
    calc (k.choose a : ℝ) ^ 2 * Ak ^ 2 * (|y a| + |w a|) ^ 2
        ≤ 4 ^ k * Ak ^ 2 * (2 * (y a ^ 2 + w a ^ 2)) := by
          gcongr
      _ = 2 * 4 ^ k * Ak ^ 2 * (y a ^ 2 + w a ^ 2) := by ring
  calc _ ≤ (∑ a ∈ Icc 1 k, f a) ^ 2 := h2
    _ ≤ (k : ℝ) * ∑ a ∈ Icc 1 k, f a ^ 2 := h3
    _ ≤ (k : ℝ) * ∑ a ∈ Icc 1 k, 2 * 4 ^ k * Ak ^ 2 * (y a ^ 2 + w a ^ 2) :=
        mul_le_mul_of_nonneg_left (sum_le_sum h4) (Nat.cast_nonneg _)
    _ = 2 * k * 4 ^ k * Ak ^ 2 * ∑ a ∈ Icc 1 k, (y a ^ 2 + w a ^ 2) := by
        rw [← mul_sum]; ring

/-- Reindexing `a ↦ k − a` from `[1,k]` to `[0,k)`. -/
theorem sum_Icc_reflect (k : ℕ) (g : ℕ → ℝ) :
    ∑ a ∈ Icc 1 k, g (k - a) = ∑ j ∈ range k, g j := by
  refine Finset.sum_bij' (fun a _ => k - a) (fun j _ => k - j) ?_ ?_ ?_ ?_ ?_
  · intro a ha; simp only [mem_Icc] at ha; simp only [mem_range]; omega
  · intro j hj; simp only [mem_range] at hj; simp only [mem_Icc]; omega
  · intro a ha; simp only [mem_Icc] at ha; omega
  · intro j hj; simp only [mem_range] at hj; omega
  · intro a _; rfl

end CriticalCollapse.Locex173
