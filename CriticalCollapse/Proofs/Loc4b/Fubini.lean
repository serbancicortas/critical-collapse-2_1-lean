module

public import Mathlib
public import CriticalCollapse.Proofs.Loc4.Constants

/-!
# Recursions for the Bell and Fubini numbers (used by LOC4-PROD (P3), (P4))

* `bell_rec`: `𝔟_{n+1} = Σ_{i ≤ n} binom(n,i) 𝔟_i`.
* `fubini_rec`: `𝔣_{n+1} = Σ_{i ≤ n} binom(n+1,i) 𝔣_i`, for `𝔣_j = Σ_k S(j,k) k!` as defined in
  `Loc4.Constants` (via the surjection recursion `surj_rec`).
-/

@[expose] public section

namespace CriticalCollapse
namespace Loc4b

open Finset

/-- Surjection numbers `a(n,k) = S(n,k) k!`. -/
def surj (n k : ℕ) : ℕ := Nat.stirlingSecond n k * k.factorial

theorem surj_succ_succ (n k : ℕ) :
    surj (n + 1) (k + 1) = (k + 1) * (surj n (k + 1) + surj n k) := by
  simp only [surj, Nat.stirlingSecond_succ_succ, Nat.factorial_succ]
  ring

theorem surj_succ_zero (n : ℕ) : surj (n + 1) 0 = 0 := by
  simp [surj]

/-- `a(n,k+1) = Σ_{i<n} binom(n,i) a(i,k)` (choose the preimage of the last value). -/
theorem surj_rec : ∀ n k : ℕ, surj n (k + 1) = ∑ i ∈ range n, n.choose i * surj i k := by
  intro n
  induction n with
  | zero => intro k; simp [surj]
  | succ n ih =>
    intro k
    rw [surj_succ_succ, sum_range_succ']
    have h1 : ∑ i ∈ range n, n.choose (i + 1) * surj (i + 1) k + surj 0 k =
        surj n (k + 1) + surj n k := by
      have := sum_range_succ' (fun i => n.choose i * surj i k) n
      simp only [Nat.choose_zero_right, one_mul] at this
      rw [← this, sum_range_succ, Nat.choose_self, ← ih k, one_mul]
    have h2 : ∑ i ∈ range n, n.choose i * surj (i + 1) k = k * (surj n (k + 1) + surj n k) := by
      rcases k with _ | k
      · simp [surj_succ_zero]
      · simp only [surj_succ_succ]
        rw [ih (k + 1), ih k, mul_add, mul_sum, mul_sum, ← sum_add_distrib]
        exact sum_congr rfl fun i _ => by ring
    have h3 : ∑ i ∈ range n, (n + 1).choose (i + 1) * surj (i + 1) k =
        ∑ i ∈ range n, n.choose i * surj (i + 1) k +
          ∑ i ∈ range n, n.choose (i + 1) * surj (i + 1) k := by
      rw [← sum_add_distrib]
      exact sum_congr rfl fun i _ => by rw [Nat.choose_succ_succ, add_mul]
    rw [h3, Nat.choose_zero_right, one_mul, add_assoc, h1, h2]
    ring

theorem fubini_eq_sum_surj (i N : ℕ) (h : i ≤ N) :
    ∑ k ∈ range (N + 1), surj i k = Loc4.fubini i := by
  unfold Loc4.fubini
  symm
  refine sum_subset (range_subset_range.2 (by omega)) fun k hk hk' => ?_
  simp only [mem_range, not_lt] at hk hk'
  simp [Nat.stirlingSecond_eq_zero_of_lt (show i < k by omega)]

/-- Ordered Bell recursion `𝔣_{n+1} = Σ_{i ≤ n} binom(n+1,i) 𝔣_i`. -/
theorem fubini_rec (n : ℕ) :
    Loc4.fubini (n + 1) = ∑ i ∈ range (n + 1), (n + 1).choose i * Loc4.fubini i := by
  rw [← fubini_eq_sum_surj (n + 1) (n + 1) le_rfl, sum_range_succ', surj_succ_zero, add_zero]
  simp only [surj_rec]
  rw [sum_comm]
  refine sum_congr rfl fun i hi => ?_
  rw [← mul_sum, fubini_eq_sum_surj i n (by simp at hi; omega)]

/-- Bell recursion `𝔟_{n+1} = Σ_{i ≤ n} binom(n,i) 𝔟_i`. -/
theorem bell_rec (n : ℕ) : (n + 1).bell = ∑ i ∈ range (n + 1), n.choose i * i.bell := by
  rw [Nat.bell_succ, ← Nat.range_succ_eq_Iic, ← sum_range_reflect]
  refine sum_congr rfl fun i hi => ?_
  simp only [mem_range] at hi
  rw [show n - (n + 1 - 1 - i) = i by omega, show n + 1 - 1 - i = n - i by omega,
    Nat.choose_symm (by omega)]

end Loc4b
end CriticalCollapse
