module

public import Mathlib

@[expose] public section
namespace CriticalCollapse.B0ChainARecovery.Prio3

/-- Parameter-only envelope for the finitely many coefficients in the
cancelled lapse source at arXiv v1 L.1852--1813. -/
theorem combinedThird_envelope (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 : ℝ) :
    ∃ B : ℝ, 1 ≤ B ∧ a0 ≤ B ∧ a1 ≤ B ∧ a2 ≤ B ∧ a3 ≤ B ∧ a4 ≤ B ∧ a5 ≤ B ∧ a6 ≤ B ∧ a7 ≤ B ∧ a8 ≤ B ∧ a9 ≤ B ∧ a10 ≤ B ∧ a11 ≤ B ∧ a12 ≤ B ∧ a13 ≤ B ∧ a14 ≤ B ∧ a15 ≤ B := by
  let B := 1+|a0|+|a1|+|a2|+|a3|+|a4|+|a5|+|a6|+|a7|+|a8|+|a9|+|a10|+|a11|+|a12|+|a13|+|a14|+|a15|
  refine ⟨B,?_,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ⟩
  all_goals dsimp [B]
  · linarith only [abs_nonneg a0,abs_nonneg a1,abs_nonneg a2,abs_nonneg a3,abs_nonneg a4,abs_nonneg a5,abs_nonneg a6,abs_nonneg a7,abs_nonneg a8,abs_nonneg a9,abs_nonneg a10,abs_nonneg a11,abs_nonneg a12,abs_nonneg a13,abs_nonneg a14,abs_nonneg a15]
  · linarith only [le_abs_self a0,abs_nonneg a1,abs_nonneg a2,abs_nonneg a3,abs_nonneg a4,abs_nonneg a5,abs_nonneg a6,abs_nonneg a7,abs_nonneg a8,abs_nonneg a9,abs_nonneg a10,abs_nonneg a11,abs_nonneg a12,abs_nonneg a13,abs_nonneg a14,abs_nonneg a15]
  · linarith only [le_abs_self a1,abs_nonneg a0,abs_nonneg a2,abs_nonneg a3,abs_nonneg a4,abs_nonneg a5,abs_nonneg a6,abs_nonneg a7,abs_nonneg a8,abs_nonneg a9,abs_nonneg a10,abs_nonneg a11,abs_nonneg a12,abs_nonneg a13,abs_nonneg a14,abs_nonneg a15]
  · linarith only [le_abs_self a2,abs_nonneg a0,abs_nonneg a1,abs_nonneg a3,abs_nonneg a4,abs_nonneg a5,abs_nonneg a6,abs_nonneg a7,abs_nonneg a8,abs_nonneg a9,abs_nonneg a10,abs_nonneg a11,abs_nonneg a12,abs_nonneg a13,abs_nonneg a14,abs_nonneg a15]
  · linarith only [le_abs_self a3,abs_nonneg a0,abs_nonneg a1,abs_nonneg a2,abs_nonneg a4,abs_nonneg a5,abs_nonneg a6,abs_nonneg a7,abs_nonneg a8,abs_nonneg a9,abs_nonneg a10,abs_nonneg a11,abs_nonneg a12,abs_nonneg a13,abs_nonneg a14,abs_nonneg a15]
  · linarith only [le_abs_self a4,abs_nonneg a0,abs_nonneg a1,abs_nonneg a2,abs_nonneg a3,abs_nonneg a5,abs_nonneg a6,abs_nonneg a7,abs_nonneg a8,abs_nonneg a9,abs_nonneg a10,abs_nonneg a11,abs_nonneg a12,abs_nonneg a13,abs_nonneg a14,abs_nonneg a15]
  · linarith only [le_abs_self a5,abs_nonneg a0,abs_nonneg a1,abs_nonneg a2,abs_nonneg a3,abs_nonneg a4,abs_nonneg a6,abs_nonneg a7,abs_nonneg a8,abs_nonneg a9,abs_nonneg a10,abs_nonneg a11,abs_nonneg a12,abs_nonneg a13,abs_nonneg a14,abs_nonneg a15]
  · linarith only [le_abs_self a6,abs_nonneg a0,abs_nonneg a1,abs_nonneg a2,abs_nonneg a3,abs_nonneg a4,abs_nonneg a5,abs_nonneg a7,abs_nonneg a8,abs_nonneg a9,abs_nonneg a10,abs_nonneg a11,abs_nonneg a12,abs_nonneg a13,abs_nonneg a14,abs_nonneg a15]
  · linarith only [le_abs_self a7,abs_nonneg a0,abs_nonneg a1,abs_nonneg a2,abs_nonneg a3,abs_nonneg a4,abs_nonneg a5,abs_nonneg a6,abs_nonneg a8,abs_nonneg a9,abs_nonneg a10,abs_nonneg a11,abs_nonneg a12,abs_nonneg a13,abs_nonneg a14,abs_nonneg a15]
  · linarith only [le_abs_self a8,abs_nonneg a0,abs_nonneg a1,abs_nonneg a2,abs_nonneg a3,abs_nonneg a4,abs_nonneg a5,abs_nonneg a6,abs_nonneg a7,abs_nonneg a9,abs_nonneg a10,abs_nonneg a11,abs_nonneg a12,abs_nonneg a13,abs_nonneg a14,abs_nonneg a15]
  · linarith only [le_abs_self a9,abs_nonneg a0,abs_nonneg a1,abs_nonneg a2,abs_nonneg a3,abs_nonneg a4,abs_nonneg a5,abs_nonneg a6,abs_nonneg a7,abs_nonneg a8,abs_nonneg a10,abs_nonneg a11,abs_nonneg a12,abs_nonneg a13,abs_nonneg a14,abs_nonneg a15]
  · linarith only [le_abs_self a10,abs_nonneg a0,abs_nonneg a1,abs_nonneg a2,abs_nonneg a3,abs_nonneg a4,abs_nonneg a5,abs_nonneg a6,abs_nonneg a7,abs_nonneg a8,abs_nonneg a9,abs_nonneg a11,abs_nonneg a12,abs_nonneg a13,abs_nonneg a14,abs_nonneg a15]
  · linarith only [le_abs_self a11,abs_nonneg a0,abs_nonneg a1,abs_nonneg a2,abs_nonneg a3,abs_nonneg a4,abs_nonneg a5,abs_nonneg a6,abs_nonneg a7,abs_nonneg a8,abs_nonneg a9,abs_nonneg a10,abs_nonneg a12,abs_nonneg a13,abs_nonneg a14,abs_nonneg a15]
  · linarith only [le_abs_self a12,abs_nonneg a0,abs_nonneg a1,abs_nonneg a2,abs_nonneg a3,abs_nonneg a4,abs_nonneg a5,abs_nonneg a6,abs_nonneg a7,abs_nonneg a8,abs_nonneg a9,abs_nonneg a10,abs_nonneg a11,abs_nonneg a13,abs_nonneg a14,abs_nonneg a15]
  · linarith only [le_abs_self a13,abs_nonneg a0,abs_nonneg a1,abs_nonneg a2,abs_nonneg a3,abs_nonneg a4,abs_nonneg a5,abs_nonneg a6,abs_nonneg a7,abs_nonneg a8,abs_nonneg a9,abs_nonneg a10,abs_nonneg a11,abs_nonneg a12,abs_nonneg a14,abs_nonneg a15]
  · linarith only [le_abs_self a14,abs_nonneg a0,abs_nonneg a1,abs_nonneg a2,abs_nonneg a3,abs_nonneg a4,abs_nonneg a5,abs_nonneg a6,abs_nonneg a7,abs_nonneg a8,abs_nonneg a9,abs_nonneg a10,abs_nonneg a11,abs_nonneg a12,abs_nonneg a13,abs_nonneg a15]
  · linarith only [le_abs_self a15,abs_nonneg a0,abs_nonneg a1,abs_nonneg a2,abs_nonneg a3,abs_nonneg a4,abs_nonneg a5,abs_nonneg a6,abs_nonneg a7,abs_nonneg a8,abs_nonneg a9,abs_nonneg a10,abs_nonneg a11,abs_nonneg a12,abs_nonneg a13,abs_nonneg a14]

end CriticalCollapse.B0ChainARecovery.Prio3
