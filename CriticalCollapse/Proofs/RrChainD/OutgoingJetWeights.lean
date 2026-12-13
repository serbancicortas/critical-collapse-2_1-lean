module

public import CriticalCollapse.Proofs.RrChainD.GJetRestriction
public import CriticalCollapse.Proofs.RrChainD.GSourceChart

@[expose] public section
namespace CriticalCollapse.RrChainD
open Set GammaCe RrChainB RrChainC

/-- STRIP2-CLOSE §3.2. The inverse-power and inverse-log-Jacobian
formulations of the outgoing derivative give the same jets at every
order on the actual closed data cone. -/
theorem strip2G_outgoingDerivative_eq_hat
    {uEnd eps Λ vC VC V0 a : ℝ} {D : NonCollapsingInteriorData uEnd eps Λ}
    (E : NonCollapsingExteriorData D vC VC V0) (f : ℝ → ℝ) (k : ℕ) :
    let T := |uEnd|
    let I := Icc VC V0
    let γ := fun x => E.OmegaSq (uEnd,x)/partialV E.domain E.radius (uEnd,x)
    EqOn ((outgoingDerivative eps a T γ I)^[k] f)
      ((hatDerivative (coneLogJacobian E a) I)^[k] f) I := by
  intro T I γ
  induction k with
  | zero => intro V hV; rfl
  | succ k ih =>
    intro V hV
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply']
    change ((2*T^a/γ V)^(eps*(2-eps)))⁻¹ *
      derivWithin ((outgoingDerivative eps a T γ I)^[k] f) I V =
      Real.exp (-coneLogJacobian E a V) *
        derivWithin ((hatDerivative (coneLogJacobian E a) I)^[k] f) I V
    have hT : 0 < T := abs_pos.mpr D.ha.ne
    have hγ : 0 < γ V :=
      div_pos (E.solution.2.2.2.2.2.1 _ (E.cone V hV)) (E.dRadius_pos V hV)
    have hp : 0 < (2*T^a/γ V)^(eps*(2-eps)) := by positivity
    rw [derivWithin_congr ih (ih hV),Real.exp_neg]
    change _ = (Real.exp (Real.log ((2*T^a/γ V)^(eps*(2-eps)))))⁻¹ * _
    rw [Real.exp_log hp]

/-- STRIP2J-CLOSE §2.1. Inverse-coordinate comparability transfers the
entire three-term third-lapse datum weight, including the explicit T loss. -/
theorem strip2J_thirdLapseDatum_weightTransfer {B T V W a m : ℝ}
    (hB : 1 ≤ B) (hT : 0 ≤ T) (hV : 0 ≤ V) (hW : 0 ≤ W)
    (ha : (3/4 : ℝ) ≤ a) (hm : 4 ≤ m) (hVW : V ≤ B*W) :
    let P := fun x : ℝ => T^(3*a+3)+x^(m-2-m/(a+2))+x^(m-3)*T^(-(1 : ℝ)/2)
    T^(-(1/(4*m-2)))*P V ≤ B^(2*m)*(T^(-(1/(4*m-2)))*P W) := by
  intro P
  let Q := B^(2*m)
  have hQ : 1 ≤ Q := Real.one_le_rpow hB (by linarith)
  have hq0 : 0 ≤ m/(a+2) := div_nonneg (by linarith) (by linarith)
  have hq : m/(a+2) ≤ m-2 := by
    rw [div_le_iff₀ (by linarith : 0 < a+2)]
    have hp := mul_nonneg (by linarith : 0 ≤ m-4) (by linarith : 0 ≤ a+1)
    nlinarith only [hp,ha]
  have power {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 2*m) : V^s ≤ Q*W^s := by
    calc
      _ ≤ (B*W)^s := Real.rpow_le_rpow hV hVW hs0
      _ = B^s*W^s := Real.mul_rpow (zero_le_one.trans hB) hW
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow_of_exponent_le hB hs1) (Real.rpow_nonneg hW _)
  have hPW : P V ≤ Q*P W := by
    dsimp only [P]
    calc
      _ ≤ Q*T^(3*a+3)+Q*W^(m-2-m/(a+2))+(Q*W^(m-3))*T^(-(1 : ℝ)/2) :=
        add_le_add (add_le_add (le_mul_of_one_le_left (by positivity) hQ)
          (power (by linarith) (by linarith)))
          (mul_le_mul_of_nonneg_right (power (by linarith) (by linarith)) (by positivity))
      _ = _ := by ring
  dsimp only [Q] at hPW
  calc
    _ ≤ T^(-(1/(4*m-2)))*(B^(2*m)*P W) := mul_le_mul_of_nonneg_left hPW (by positivity)
    _ = _ := by ring

end CriticalCollapse.RrChainD
