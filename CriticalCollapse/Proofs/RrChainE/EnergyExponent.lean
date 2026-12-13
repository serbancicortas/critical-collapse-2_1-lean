module

public import CriticalCollapse.Proofs.Rrx294.Parameters

@[expose] public section
namespace CriticalCollapse.RrChainE

/-- Graph node RR-64-C1 (P63-65-RERUNS §4.3, RR-A1): the exact
first-strip exponent, keeping the background c and the integer n. -/
theorem rr64c1_exponent {n : ℕ} {c eta : ℝ} (hn : 4 ≤ n)
    (hc : c^2 = 1 - 1/(2*(n : ℝ))) :
    c^2 * (c^2+1) + c^2 - 1 - 2*eta =
      2 - (8*(n : ℝ)-1)/(4*(n : ℝ)^2) - 2*eta := by
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  rw [hc]
  field_simp
  ring

/-- Graph node RR-64-C1 (P63-65-RERUNS §4.3, boundary flux): a flux
without an epsilon gain is absorbed by the source cutoff power. The amended
energy domain meets the outgoing initial cone only at the corner, so this
is an absorption helper and does not assert an extra boundary segment. -/
theorem rr64c1_boundaryAbsorption {U eps eta exponent C : ℝ}
    (hU : 0 < U) (hC : 0 ≤ C) (hsmall : U^(2*eta) ≤ eps^2) :
    C * U^exponent ≤ C * eps^2 * U^(exponent-2*eta) := by
  calc
    C * U^exponent = C * U^(2*eta) * U^(exponent-2*eta) := by
      rw [mul_assoc, ← Real.rpow_add hU]
      ring_nf
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsmall hC)
      (Real.rpow_nonneg hU.le _)

/-- Graph node RR-64-C1 (RR-63D-64C1 §2.7–2.8): the reviewed
noncircular leading constants improve both energy bootstrap coefficients.
The inputs here are the final numeric bulk inequalities, so this helper
does not stand in for the energy identities or the bulk estimates. -/
theorem rr64c1_improveCoefficients {E1 E2 C1 C2 W1 W2 : ℝ}
    (h1 : E1 ≤ C1*W1 + (3/8)*(8*C1)*W1)
    (h2 : E2 ≤ C2*W2 + (1/4)*(4*C2)*W2) :
    E1 ≤ (8*C1)/2*W1 ∧ E2 ≤ (4*C2)/2*W2 := by
  constructor <;> linarith

end CriticalCollapse.RrChainE
