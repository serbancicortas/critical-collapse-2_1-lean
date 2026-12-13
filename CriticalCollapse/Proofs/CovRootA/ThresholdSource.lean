module

public import CriticalCollapse.Proofs.CovRootA.Elementary
public import CriticalCollapse.Proofs.NCData.Regions
public import CriticalCollapse.Proofs.Elem.BN01

@[expose] public section

set_option autoImplicit false

namespace CriticalCollapse.CovRootA

open Set Elem NCData

/-- Graph node COV-THRESH ( and the eta-first ruling):
instantiate every fixed row of the source threshold table. Eta is a function of
n and |Lambda| fixed before U_X and before either cone. The width conditions
are retained with the same widths. The perturbed curve condition is restricted on the source closed interval
from the cone to u_epsilon, separately for each positive epsilon for which it held
originally; no uniform validity for an epsilon family is an additional premise; epsilon thresholds are chosen
separately in COV-EPS. No PDE conclusion is postulated by this lemma. -/
theorem covThresh_sourceTable {n k : ℕ} (hn : 4 ≤ n) {Λ : ℝ} (hΛ : Λ < 0)
    (eta : ℕ → ℝ → ℝ)
    (U3 : ℝ → ℝ → ℝ) (U4 : ℕ → ℝ → ℝ)
    (U5 UA : ℕ → ℝ → ℕ → ℝ → ℝ → ℝ)
    (UX : ℕ → ℝ → ℝ → ℝ)
    {κ C_E C_H Cφ Uprime V5 Vaux V0 uIn0 : ℝ}
    (hU3 : |uIn0| ≤ U3 (b0c n) |Λ|)
    (hP1 : |uIn0| ≤ b0K n Λ ^ (-(1 / (b0c n ^ 2 + 1))))
    (hU4 : |uIn0| ≤ U4 n |Λ|)
    (hH1 : |uIn0| ≤ Real.exp (-2 * Cφ / b0c n))
    (hU5 : |uIn0| ≤ U5 n |Λ| k κ C_H) (hV5 : V0 ≤ V5)
    (hUA : |uIn0| ≤ UA n |Λ| k κ C_H) (hVaux : V0 ≤ Vaux)
    (hUprime : |uIn0| ≤ Uprime) (hUkappa : Uprime ≤ (min (1 / 2 : ℝ) ((κ / (4 * C_E)) ^ (1 / (2 - b0alpha n)))))
    (hUdec : |uIn0| ≤ ((4 * C_E) ^ (-(1 / (b0c n ^ 2 + 1)))))
    (hUX : |uIn0| ≤ UX n |Λ| (eta n |Λ|)) :
    ∀ u1 ∈ Ioo uIn0 0,
      |u1| < |uIn0| ∧
      |u1| < U3 (b0c n) |Λ| ∧
      |u1| < b0K n Λ ^ (-(1 / (b0c n ^ 2 + 1))) ∧
      (∀ u ∈ Ico u1 0, u < b0vC n Λ u) ∧
      |u1| < U4 n |Λ| ∧
      |u1| < Real.exp (-2 * Cφ / b0c n) ∧
      (|u1| < U5 n |Λ| k κ C_H ∧ V0 ≤ V5) ∧
      (|u1| < UA n |Λ| k κ C_H ∧ V0 ≤ Vaux) ∧
      (|u1| < Uprime ∧ |u1| < (min (1 / 2 : ℝ) ((κ / (4 * C_E)) ^ (1 / (2 - b0alpha n))))) ∧
      |u1| < ((4 * C_E) ^ (-(1 / (b0c n ^ 2 + 1)))) ∧
      (|u1| < U5 n |Λ| k κ C_H ∧ V0 ≤ V5) ∧
      (∀ ε ∈ Ioc (0 : ℝ) (1 / 2),
        (∀ u ∈ Icc uIn0 (uEps ε), u < vCurveEps (b0c n) Λ ε u) →
        ∀ u ∈ Icc u1 (uEps ε), u < vCurveEps (b0c n) Λ ε u) ∧
      |u1| < UX n |Λ| (eta n |Λ|) := by
  intro u1 hu1
  have hlt : |u1| < |uIn0| := (covThresh hu1 (fun _ : Unit => |uIn0|)
    (fun _ => le_rfl)).1
  have hp1 := hlt.trans_le hP1
  exact ⟨hlt, hlt.trans_le hU3, hp1, (b0Par_P1 n hn hΛ hu1.2).2 hp1,
    hlt.trans_le hU4, hlt.trans_le hH1,
    ⟨hlt.trans_le hU5, hV5⟩, ⟨hlt.trans_le hUA, hVaux⟩,
    ⟨hlt.trans_le hUprime, hlt.trans_le (hUprime.trans hUkappa)⟩,
    hlt.trans_le hUdec, ⟨hlt.trans_le hU5, hV5⟩,
    (fun ε _ hOld u hu => hOld u ⟨hu1.1.le.trans hu.1, hu.2⟩),
    hlt.trans_le hUX⟩

end CriticalCollapse.CovRootA
