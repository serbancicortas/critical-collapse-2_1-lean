module

public import CriticalCollapse.Proofs.NonColl.Margins

@[expose] public section

namespace CriticalCollapse.NonColl

open Set MeasureTheory

/-- L1294-CLOSE §3.1–3.4, Q audit, §2:
the powers integrated at zero after the source reductions. Entries
1–4 are the preliminary/J powers; 5–10 are the six V-power
denominators after the curve identities; 11–15 are positive-power
remainders; 16–17 are the A2 and A1 boundary flux powers.
Negative u powers bounded at the positive curve endpoint are handled
separately, without incorrectly requiring integrability at zero. -/
noncomputable def l94OuterExponent (t : ℝ) : Fin 17 → ℝ :=
  let q := l94Q t
  let a := l94Alpha t
  let b := l94Beta t
  ![-q, (q - 1) / 2, -(1 / 2), -(1 / 2) - q / (2 * (q + 2)),
    (5 + q - a) / b - 1, (b + q - 1) / b - 1,
    (q + 3 - a) / b - 1, (q + 1) ^ 2 / b - 1,
    (4 + 2 * q - a) / b - 1, (3 * q + 5 - 2 * a) / (2 * b) - 1,
    2 * q, 3 * q - 1, 3 * q, 2 * q + 5 - 2 * a,
    q + 7 - 2 * a, 2 + q - 2 * a, (2 + 2 * t - t ^ 2) / b - 1]

/-- Graph node L94-MARGINS (L1294-CLOSE §3 Q audit): every listed
zero-endpoint power has exponent strictly greater than -1, including
the source's boundary fluxes. -/
theorem l94Margins_outerExponent {t : ℝ} (ht : 0 < t) (ht4 : t ≤ 1 / 4) :
    ∀ i : Fin 17, -1 < l94OuterExponent t i := by
  have ht2 : t ^ 2 ≤ t / 4 := by nlinarith
  have hb := (l94Margins_preliminaryJFlux ht ht4).1
  have hquot : ∀ N : ℝ, 0 < N → 0 < N / l94Beta t := by
    intro N hN
    exact div_pos hN hb
  have hquot2 : ∀ N : ℝ, 0 < N → 0 < N / (2 * l94Beta t) := by
    intro N hN
    exact div_pos hN (mul_pos (by norm_num : (0 : ℝ) < 2) hb)
  have hqp : 0 < 2 * (l94Q t + 2) := by dsimp [l94Q]; linarith
  intro i
  fin_cases i <;> norm_num [l94OuterExponent]
  · dsimp [l94Q]; linarith
  · dsimp [l94Q]; linarith
  · have h : l94Q t / (2 * (l94Q t + 2)) < 1 / 2 := by
      apply (div_lt_iff₀ hqp).2
      linarith
    linarith
  · apply hquot; dsimp [l94Q, l94Alpha]; nlinarith
  · apply hquot; dsimp [l94Q, l94Alpha, l94Beta]; nlinarith
  · apply hquot; dsimp [l94Q, l94Alpha]; nlinarith
  · apply hquot; dsimp [l94Q]; nlinarith [sq_nonneg t]
  · apply hquot; dsimp [l94Q, l94Alpha]; nlinarith
  · apply hquot2; dsimp [l94Q, l94Alpha]; nlinarith
  · dsimp [l94Q]; linarith
  · dsimp [l94Q]; linarith
  · dsimp [l94Q]; linarith
  · dsimp [l94Q, l94Alpha]; nlinarith
  · dsimp [l94Q, l94Alpha]; nlinarith
  · dsimp [l94Q, l94Alpha]; nlinarith
  · apply hquot; nlinarith

/-- Graph node L94-MARGINS (L1294-CLOSE §3 Q audit): the actual
power integrals at zero converge, and every negative u power on the
positive-endpoint curve interval also converges. -/
theorem l94Margins_powerIntegrability {t : ℝ} (ht : 0 < t) (ht4 : t ≤ 1 / 4) :
    (∀ (i : Fin 17) (X : ℝ),
      IntervalIntegrable (fun y : ℝ => y ^ l94OuterExponent t i) volume 0 X) ∧
    (∀ (e A X : ℝ), 0 < A → A ≤ X →
      IntervalIntegrable (fun x : ℝ => x ^ e) volume A X) := by
  constructor
  · intro i X
    exact intervalIntegral.intervalIntegrable_rpow' (l94Margins_outerExponent ht ht4 i)
  · intro e A X hA hAX
    apply intervalIntegral.intervalIntegrable_rpow (Or.inr ?_)
    rw [uIcc_of_le hAX]
    intro hzero
    exact (not_le_of_gt hA) hzero.1

end CriticalCollapse.NonColl
