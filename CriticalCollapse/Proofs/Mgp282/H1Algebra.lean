module

public import CriticalCollapse.Proofs.Mgp282.Carriers

@[expose] public section
namespace CriticalCollapse.Mgp282

/-- Graph node MG-H1#hardy-ibp, Step 3 (MASS-GAP L394–398), algebraic
coercivity after the source Hardy inequality and radial integration by parts.
The analytic Hardy/IBP identities are the two displayed premises, not asserted here. -/
lemma mgH1HardyIbp_coercivity {P Q Gm B T S : ℝ}
    (hB : 0 ≤ B) (hHardy : B + Q ≤ P + Gm)
    (hIbp : T = 3 * B / 8 + (6 * Q - 3 * Gm) / 8) :
    T + Q / 8 ≤ 7 * P / 8 + Gm / 2 ∧
      S + P - T ≥ S + (P + Q) / 8 - Gm / 2 := by
  constructor <;> linarith

/-- Graph node MG-H1#bootstrap, Step 7 (MASS-GAP L413–417), the exact
numerical closing calculation. S and Bulk are nonnegative source integrals;
the energy inequality displayed at L415 is the sole analytic input. -/
lemma mgH1Bootstrap_numeric {A S Bulk : ℝ} (hA : 0 < A)
    (hS : 0 ≤ S) (hBulk : 0 ≤ Bulk)
    (henergy : S + Bulk / 16 ≤ A ^ 2 / 1000 + (25 / 100000000 : ℝ) * A ^ 2) :
    S ≤ (11 / 10000 : ℝ) * A ^ 2 ∧
    Bulk ≤ (18 / 1000 : ℝ) * A ^ 2 ∧
    Real.sqrt S ≤ (34 / 1000 : ℝ) * A ∧
    Real.sqrt S ≤ A / 2 ∧ S + Bulk ≤ A ^ 2 / 5 := by
  have hSbound : S ≤ (11 / 10000 : ℝ) * A ^ 2 := by nlinarith
  have hBbound : Bulk ≤ (18 / 1000 : ℝ) * A ^ 2 := by nlinarith
  have hsqrt := Real.sq_sqrt hS
  have hroot : Real.sqrt S ≤ (34 / 1000 : ℝ) * A := by
    nlinarith [Real.sqrt_nonneg S]
  exact ⟨hSbound, hBbound, hroot, by linarith, by nlinarith⟩

end CriticalCollapse.Mgp282
