module

public import CriticalCollapse.Proofs.Gc217.HolderTools

@[expose] public section

/-!
# Re-chaining weighted pairs (CTX-GC proof step 2)

Source: L.700 (CTX-GC proof, step 2: weighted pairs are
re-chained in finitely many steps, C3X-GC). One-variable form: a weighted Holder bound on
pairs `|X−Y| ≤ X/2` (weight `X^{1/2}`) gives a bound on pairs with `|X−Y| ≤ κ·min(X,Y)`,
by splitting the segment into `N = ⌈2κ⌉₊ + 1` equal steps.
-/

namespace CriticalCollapse.Gc217

open Set Finset

/-- CTX-GC, re-chaining step: if
`X^{1/2}|f X − f Y| ≤ W|X−Y|^α` for all `X ∈ (0,L]`, `Y ∈ [0,L]` with `0 < |X−Y| ≤ X/2`, then
for all `X, Y ∈ (0,L]` with `|X−Y| ≤ κ·min(X,Y)`,
`min(X,Y)^{1/2}|f X − f Y| ≤ (⌈2κ⌉₊+1)·W·|X−Y|^α` (`0 ≤ α`, `0 ≤ κ`, `0 ≤ W`). -/
theorem weighted_rechain {f : ℝ → ℝ} {L W α κ : ℝ} (hW : 0 ≤ W) (hα : 0 ≤ α)
    (hpair : ∀ X ∈ Ioc 0 L, ∀ Y ∈ Icc 0 L, 0 < |X-Y| → |X-Y| ≤ X/2 →
      X^(1/2:ℝ) * |f X - f Y| ≤ W * |X-Y|^α)
    {X Y : ℝ} (hX : X ∈ Ioc 0 L) (hY : Y ∈ Ioc 0 L) (hXY : |X-Y| ≤ κ * min X Y) :
    (min X Y)^(1/2:ℝ) * |f X - f Y| ≤ ((⌈2*κ⌉₊ + 1 : ℕ) : ℝ) * W * |X-Y|^α := by
  set N : ℕ := ⌈2*κ⌉₊ + 1 with hNdef
  have hN0 : (0:ℝ) < N := by rw [hNdef]; positivity
  have hNk : 2*κ ≤ N := by
    rw [hNdef]; push_cast
    linarith [Nat.le_ceil (2*κ)]
  have hN1 : (1:ℝ) ≤ N := by rw [hNdef]; push_cast; linarith [Nat.cast_nonneg (α := ℝ) ⌈2*κ⌉₊]
  set m := min X Y with hm
  have hm0 : 0 < m := lt_min hX.1 hY.1
  let z : ℕ → ℝ := fun i => X + (i:ℝ) * ((Y - X)/N)
  have hz0 : z 0 = X := by simp [z]
  have hzN : z N = Y := by
    simp only [z]; field_simp; ring
  -- every chain point lies between X and Y
  have hzmem : ∀ i ≤ N, m ≤ z i ∧ z i ≤ max X Y := by
    intro i hi
    have hi' : (i:ℝ) ≤ N := by exact_mod_cast hi
    have hθ0 : 0 ≤ (i:ℝ)/N := by positivity
    have hθ1 : (i:ℝ)/N ≤ 1 := (div_le_one hN0).mpr hi'
    have hzi : z i = X + ((i:ℝ)/N) * (Y - X) := by simp only [z]; ring
    rw [hzi]
    constructor
    · rcases le_total X Y with h | h
      · have : m = X := min_eq_left h
        rw [this]; nlinarith
      · have : m = Y := min_eq_right h
        rw [this]; nlinarith
    · rcases le_total X Y with h | h
      · rw [max_eq_right h]; nlinarith
      · rw [max_eq_left h]; nlinarith
  have hstep : ∀ i, z i - z (i+1) = -((Y - X)/N) := by
    intro i; simp only [z]; push_cast; ring
  have hstepabs : ∀ i, |z i - z (i+1)| = |X - Y|/N := by
    intro i; rw [hstep, abs_neg, abs_div, abs_of_pos hN0, abs_sub_comm]
  have hsmall : |X - Y|/N ≤ m/2 := by
    rw [div_le_iff₀ hN0]
    have h1 : κ * m * 2 ≤ m * N := by nlinarith
    linarith
  have hmaxL : max X Y ≤ L := max_le hX.2 hY.2
  -- each step
  have heach : ∀ i < N, m^(1/2:ℝ) * |f (z i) - f (z (i+1))| ≤ W * |X - Y|^α := by
    intro i hi
    have hzi := hzmem i hi.le
    have hzi1 := hzmem (i+1) hi
    have hzipos : 0 < z i := hm0.trans_le hzi.1
    by_cases heq : X = Y
    · have : z i = z (i+1) := by
        have := hstep i; rw [heq, sub_self, zero_div, neg_zero] at this; linarith
      rw [this, sub_self, abs_zero, mul_zero]
      exact mul_nonneg hW (Real.rpow_nonneg (abs_nonneg _) _)
    have hXY0 : 0 < |X - Y| := abs_pos.mpr (sub_ne_zero.mpr heq)
    have hp := hpair (z i) ⟨hzipos, hzi.2.trans hmaxL⟩ (z (i+1))
      ⟨hm0.le.trans hzi1.1, hzi1.2.trans hmaxL⟩
      (by rw [hstepabs]; positivity) (by rw [hstepabs]; linarith [hzi.1])
    rw [hstepabs] at hp
    have h1 : m^(1/2:ℝ) ≤ (z i)^(1/2:ℝ) := Real.rpow_le_rpow hm0.le hzi.1 (by norm_num)
    have h2 : (|X - Y|/N)^α ≤ |X - Y|^α :=
      Real.rpow_le_rpow (by positivity) (div_le_self (abs_nonneg _) hN1) hα
    calc m^(1/2:ℝ) * |f (z i) - f (z (i+1))| ≤ (z i)^(1/2:ℝ) * |f (z i) - f (z (i+1))| :=
          mul_le_mul_of_nonneg_right h1 (abs_nonneg _)
      _ ≤ W * (|X - Y|/N)^α := hp
      _ ≤ W * |X - Y|^α := mul_le_mul_of_nonneg_left h2 hW
  -- telescoping
  have htel : f X - f Y = ∑ i ∈ range N, (f (z i) - f (z (i+1))) := by
    rw [Finset.sum_range_sub' (fun i => f (z i)) N, hz0, hzN]
  have hsum : |f X - f Y| ≤ ∑ i ∈ range N, |f (z i) - f (z (i+1))| := by
    rw [htel]; exact Finset.abs_sum_le_sum_abs _ _
  have hm12 : 0 ≤ m^(1/2:ℝ) := Real.rpow_nonneg hm0.le _
  calc m^(1/2:ℝ) * |f X - f Y| ≤ m^(1/2:ℝ) * ∑ i ∈ range N, |f (z i) - f (z (i+1))| :=
        mul_le_mul_of_nonneg_left hsum hm12
    _ = ∑ i ∈ range N, m^(1/2:ℝ) * |f (z i) - f (z (i+1))| := by rw [Finset.mul_sum]
    _ ≤ ∑ i ∈ range N, W * |X - Y|^α := Finset.sum_le_sum fun i hi => heach i (Finset.mem_range.mp hi)
    _ = (N:ℝ) * W * |X - Y|^α := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring

end CriticalCollapse.Gc217
