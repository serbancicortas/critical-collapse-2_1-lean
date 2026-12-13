module

public import CriticalCollapse.Proofs.RrChainC.DTActual

@[expose] public section
namespace CriticalCollapse.RrChainC
open Set GammaCe Rrx294

/-- Graph node STRIP2-DT (STRIP2-CLOSE §§2.1, 3.3): the actual strip
width W <= K T^rho, rho=(a+2)/(2m), supplies exactly the power-width
condition used by the eleven uniform product inequalities, including W=0. -/
theorem strip2Dt_widthFromStrip {K T W a m : ℝ}
    (hK : 0 ≤ K) (hT : 0 ≤ T) (hW : 0 ≤ W)
    (ha : 0 < a+2) (hm : 0 < m)
    (hwidth : W ≤ K*T^((a+2)/(2*m))) :
    W^(m/(a+2)) ≤ K^(m/(a+2))*T^((1 : ℝ)/2) := by
  calc
    _ ≤ (K*T^((a+2)/(2*m)))^(m/(a+2)) :=
      Real.rpow_le_rpow hW hwidth (div_nonneg hm.le ha.le)
    _ = K^(m/(a+2))*(T^((a+2)/(2*m)))^(m/(a+2)) :=
      Real.mul_rpow hK (Real.rpow_nonneg hT _)
    _ = K^(m/(a+2))*T^((1 : ℝ)/2) := by
      rw [← Real.rpow_mul hT]
      congr 2
      field_simp

/-- Graph node STRIP2-DT (source L.2686): the lower bound for the
within-domain Jacobian of the actual integral-defined chart bounds the
inverse factor in every actual data-jet formula. -/
theorem strip2Dt_actualInverseJacobian {uEnd eps Λ vC VC V0 V a lo : ℝ}
    {D : NonCollapsingInteriorData uEnd eps Λ}
    (E : NonCollapsingExteriorData D vC VC V0)
    (hVC : VC ≤ 0) (hV0 : 0 ≤ V0) (hV : V ∈ Icc VC V0)
    (hlo : 0 < lo)
    (hbound : lo ≤ derivWithin
      (tildeV eps a |uEnd| (fun x => E.OmegaSq (uEnd,x)/partialV E.domain E.radius (uEnd,x)))
      (Icc VC V0) V) :
    Real.exp (-coneLogJacobian E a V) ≤ lo⁻¹ := by
  have hder := (renormalizedCoordinate (a := a) E hVC hV0 hV).2.2.2.2
  rw [hder.derivWithin (uniqueDiffOn_Icc E.hVCV0 V hV)] at hbound
  have hp := hlo.trans_le hbound
  dsimp only [coneLogJacobian]
  rw [Real.exp_neg,Real.exp_log hp]
  exact inv_anti₀ hlo hbound

/-- Graph node STRIP2-DT (source L.2689, STRIP2-CLOSE §§3.2–3.3):
the complete tilde-V comparison conclusion supplies both inverse-Jacobian
and coordinate inputs of the quantitative data transfer, with the same
pre-epsilon constant. All four predecessor clauses are retained. -/
theorem strip2Dt_comparisonInputs {uEnd eps Λ vC VC a A : ℝ}
    {D : NonCollapsingInteriorData uEnd eps Λ}
    (E : NonCollapsingExteriorData D vC VC 0) (hA : 1 ≤ A) (ha : 0 ≤ a+2)
    (hTildeVComparability : ∀ V ∈ Icc VC 0,
      A⁻¹*(4 : ℝ)^(-(a+2)) ≤ derivWithin
        (tildeV eps a |uEnd| (fun x => E.OmegaSq (uEnd,x)/partialV E.domain E.radius (uEnd,x)))
        (Icc VC 0) V ∧
      derivWithin
        (tildeV eps a |uEnd| (fun x => E.OmegaSq (uEnd,x)/partialV E.domain E.radius (uEnd,x)))
        (Icc VC 0) V ≤ 4*A ∧
      A⁻¹*(4 : ℝ)^(-(a+2))*|V| ≤
        |tildeV eps a |uEnd| (fun x => E.OmegaSq (uEnd,x)/partialV E.domain E.radius (uEnd,x)) V| ∧
      |tildeV eps a |uEnd| (fun x => E.OmegaSq (uEnd,x)/partialV E.domain E.radius (uEnd,x)) V| ≤
        4*A*|V|) :
    1 ≤ A*(4 : ℝ)^(a+2) ∧ ∀ V ∈ Icc VC 0,
      Real.exp (-coneLogJacobian E a V) ≤ A*(4 : ℝ)^(a+2) ∧
      |V| ≤ (A*(4 : ℝ)^(a+2))*
        |tildeV eps a |uEnd| (fun x => E.OmegaSq (uEnd,x)/partialV E.domain E.radius (uEnd,x)) V| := by
  have hA0 : 0 < A := by linarith only [hA]
  have hlo : 0 < A⁻¹*(4 : ℝ)^(-(a+2)) := by positivity
  have hinv : (A⁻¹*(4 : ℝ)^(-(a+2)))⁻¹ = A*(4 : ℝ)^(a+2) := by
    rw [mul_inv_rev,Real.rpow_neg (by norm_num),inv_inv,inv_inv]
    ring
  have hB : 1 ≤ A*(4 : ℝ)^(a+2) := by
    have hp := Real.one_le_rpow (by norm_num : (1 : ℝ) ≤ 4) ha
    have hb := mul_le_mul hA hp (by norm_num : (0 : ℝ) ≤ 1) hA0.le
    simpa only [one_mul] using hb
  refine ⟨hB,?_⟩
  intro V hV
  refine ⟨?_,?_⟩
  · rw [← hinv]
    exact strip2Dt_actualInverseJacobian E E.hVCV0.le le_rfl hV hlo
      (hTildeVComparability V hV).1
  · calc
      |V| = (A⁻¹*(4 : ℝ)^(-(a+2)))⁻¹*(A⁻¹*(4 : ℝ)^(-(a+2))*|V|) := by
        rw [← mul_assoc,inv_mul_cancel₀ hlo.ne',one_mul]
      _ ≤ (A⁻¹*(4 : ℝ)^(-(a+2)))⁻¹*
          |tildeV eps a |uEnd| (fun x => E.OmegaSq (uEnd,x)/partialV E.domain E.radius (uEnd,x)) V| :=
        mul_le_mul_of_nonneg_left (hTildeVComparability V hV).2.2.1 (inv_nonneg.mpr hlo.le)
      _ = _ := by rw [hinv]

end CriticalCollapse.RrChainC
