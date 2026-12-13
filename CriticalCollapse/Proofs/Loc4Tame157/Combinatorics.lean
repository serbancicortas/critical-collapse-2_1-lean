module

public import CriticalCollapse.Proofs.Loc4b.Fubini

@[expose] public section
namespace CriticalCollapse.Loc4Tame157
open Finset Loc4 Loc4b

/-- Graph node LOC4-TAME: Bell numbers increase with order. -/
theorem bell_monotone : Monotone Nat.bell := by
  apply monotone_nat_of_le_succ
  intro n
  rw [bell_rec]
  have h := single_le_sum (f := fun i => n.choose i * i.bell)
    (fun i _ => Nat.zero_le _) (mem_range.mpr (Nat.lt_succ_self n))
  simpa using h

/-- Graph node LOC4-TAME: ordered Bell numbers increase with order. -/
theorem fubini_monotone : Monotone fubini := by
  apply monotone_nat_of_le_succ
  intro n
  rw [fubini_rec]
  have h := single_le_sum (f := fun i => (n + 1).choose i * fubini i)
    (fun i _ => Nat.zero_le _) (mem_range.mpr (Nat.lt_succ_self n))
  have hc : 1 ≤ (n + 1).choose n := Nat.succ_le_of_lt (Nat.choose_pos (by omega))
  exact (Nat.le_mul_of_pos_left (fubini n) hc).trans h

/-- Graph node LOC4-TAME: the prescribed product
coefficients are nonnegative at every order. -/
theorem cConst_nonneg (m : ℕ) : (0 : ℝ) ≤ (cConst m : ℝ) := by
  unfold cConst
  positivity

/-- Graph node LOC4-TAME: b_m is strictly positive. -/
theorem bConst_pos (m : ℕ) : (0 : ℝ) < (bConst m : ℝ) := by
  unfold bConst
  positivity

end CriticalCollapse.Loc4Tame157
