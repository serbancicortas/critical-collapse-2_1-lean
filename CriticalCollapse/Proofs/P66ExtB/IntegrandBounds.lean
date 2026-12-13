module

public import CriticalCollapse.Proofs.P66ExtB.JacobianRange

@[expose] public section
namespace CriticalCollapse.P66ExtB

/-- Graph node P66-JAC (P66-CLOSE §2.2 Step 1): the H10 lapse
bounds, H8 radial-slope upper bound and B0-EXTPOS lower bound give the
actual power-integrand base bounds, with A dominating their constants. -/
theorem coordinateIntegrand_base_bounds {A U q Ω d : ℝ}
    (hA : 0 < A) (hU : 0 < U)
    (hΩlo : U^q/A ≤ Ω) (hΩhi : Ω ≤ A*U^q)
    (hdlo : U^(q+2)/A ≤ d) (hdhi : d ≤ A*U^(q+2)) :
    (2/A^2)*U^(q+2) ≤ 2*U^q/(Ω/d) ∧
      2*U^q/(Ω/d) ≤ (2*A^2)*U^(q+2) := by
  have ht : 0 < U^(q+2) := Real.rpow_pos_of_pos hU _
  have hu : 0 < U^q := Real.rpow_pos_of_pos hU _
  have hΩ : 0 < Ω := (div_pos hu hA).trans_le hΩlo
  have hd : 0 < d := (div_pos ht hA).trans_le hdlo
  have heq : 2*U^q/(Ω/d) = 2*U^q*d/Ω := by field_simp
  rw [heq]
  constructor
  · apply (le_div_iff₀ hΩ).2
    calc
      (2/A^2)*U^(q+2)*Ω ≤ (2/A^2)*U^(q+2)*(A*U^q) := by gcongr
      _ = 2*U^q*(U^(q+2)/A) := by field_simp
      _ ≤ 2*U^q*d := by gcongr
  · apply (div_le_iff₀ hΩ).2
    calc
      2*U^q*d ≤ 2*U^q*(A*U^(q+2)) := by gcongr
      _ = (2*A^2)*U^(q+2)*(U^q/A) := by field_simp
      _ ≤ (2*A^2)*U^(q+2)*Ω := by gcongr

/-- Graph node P66-JAC (P66-CLOSE §2.2 Steps 1–2): J0 for the
actual lapse/radial-slope integrand follows from the source background
rows and exact epsilon cutoff, without a Jacobian premise. -/
theorem coordinateIntegrand_inverse_range {ε q U A Ω d : ℝ}
    (hε : 0 < ε) (hε1 : ε ≤ 1) (hq : 0 ≤ q) (hq1 : q ≤ 1)
    (hA : 1 ≤ A) (hU : U = (2 : ℝ)^(-1/ε))
    (hΩlo : U^q/A ≤ Ω) (hΩhi : Ω ≤ A*U^q)
    (hdlo : U^(q+2)/A ≤ d) (hdhi : d ≤ A*U^(q+2)) :
    (128*A^2)⁻¹ ≤ 2/A^2 ∧
      2/A^2 ≤ (2*U^q/(Ω/d)) ^ (-(ε*(2-ε))) ∧
      (2*U^q/(Ω/d)) ^ (-(ε*(2-ε))) ≤ 128*A^2 := by
  have hU0 : 0 < U := by rw [hU]; positivity
  obtain ⟨hl,hu⟩ := coordinateIntegrand_base_bounds (by linarith) hU0 hΩlo hΩhi hdlo hdhi
  exact inverseJacobian_range hε hε1 hq hq1 hA hU hl hu

end CriticalCollapse.P66ExtB
