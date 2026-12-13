module

public import CriticalCollapse.Proofs.DoubleNull.Calculus
public import Mathlib

@[expose] public section
namespace CriticalCollapse.RrChainC
open Set

/-- Source L.893-L.899 and RR-F1-DOWNSTREAM T5: the radial differential
operator written using the frozen outgoing derivative in the source domain. -/
noncomputable def radialOperator (D : Set (ℝ × ℝ)) (r f : ℝ × ℝ → ℝ)
    (p : ℝ × ℝ) : ℝ := (partialV D r p)⁻¹ * partialV D f p

/-- RR-F1-DOWNSTREAM T5: the same radial operator after an outgoing
chart change, pulled back to the original domain. Here J=dV/dVhat. -/
noncomputable def radialOperatorInChart (D : Set (ℝ × ℝ))
    (J r f : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  (J p * partialV D r p)⁻¹ * (J p * partialV D f p)

/-- Graph node RR-F1-CH (T5, source L.893-L.899): the outgoing Jacobian
cancels in the Bondi radial operator, including at a zero radius derivative. -/
theorem rrF1Ch_radialOperator {D : Set (ℝ × ℝ)} {J r f : ℝ × ℝ → ℝ}
    {p : ℝ × ℝ} (hJ : J p ≠ 0) :
    radialOperatorInChart D J r f p = radialOperator D r f p := by
  simp [radialOperatorInChart, radialOperator, mul_inv_rev, hJ, mul_assoc]

/-- Graph nodes RR-F1-CH and RR-64-B2-SEAM (C23 §6.2): every finite
radial iterate is invariant under the same outgoing chart. Congruence uses
within-domain derivatives, so no extension outside the source domain is used.
This is the conversion identity; continuity still requires the seam supplier. -/
theorem rrF1Ch_radialIterates {D : Set (ℝ × ℝ)} {J r f : ℝ × ℝ → ℝ}
    (hJ : ∀ p ∈ D, J p ≠ 0) (k : ℕ) :
    EqOn ((radialOperatorInChart D J r)^[k] f) ((radialOperator D r)^[k] f) D := by
  induction k with
  | zero => intro p hp; rfl
  | succ k ih =>
    intro p hp
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', rrF1Ch_radialOperator (hJ p hp)]
    unfold radialOperator
    rw [DoubleNull.partialV_congr ih hp]
    rfl

/-- Graph node RR-F1-CH (T5, source L.788-L.790 and L.874-L.876): the
metric lapse and radius derivative transform by the same Jacobian, so gamma
and the normalized null product appearing in the Hawking mass are invariant. -/
theorem rrF1Ch_bondiQuotients {J O rv ru : ℝ} (hJ : J ≠ 0) :
    (J*O)/(J*rv) = O/rv ∧
      -4*ru*(J*rv)/(J*O) = -4*ru*rv/O := by
  constructor <;> field_simp

end CriticalCollapse.RrChainC
