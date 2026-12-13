module

public import CriticalCollapse.Proofs.RrChainB.Chart

@[expose] public section
namespace CriticalCollapse.RrChainC
open Set RrChainB

/-- RR-F1-T2 (RR-F1-DOWNSTREAM, T2, lines 173–182). The first three
lapse jet bounds transfer to the corrected chart on each smooth
side. The third derivative retains the exact chart factor on the
Garfinkle leading term. The two anomaly cross terms are absorbed
at the same weight as the second derivative. -/
theorem rrF1T2_curveLapseTransfer {S : Set ℝ} {H L : ℝ → ℝ} {V m K B G : ℝ}
    (hS : UniqueDiffOn ℝ S) (hH : ContDiffOn ℝ 2 H S) (hL : ContDiffOn ℝ 3 L S)
    (hV : V ∈ S) (hW : 0 < |V|) (hW1 : |V| ≤ 1)
    (hK : 0 ≤ K) (hB : 0 ≤ B)
    (hH0 : |H V| ≤ Real.log 2)
    (hH1 : |derivWithin H S V| ≤ B)
    (hH2 : |derivWithin (derivWithin H S) S V| ≤ B / |V|)
    (hL1 : |derivWithin L S V| ≤ K*|V|^(m-1))
    (hL2 : |derivWithin (derivWithin L S) S V| ≤ K*|V|^(m-2))
    (hL3 : |derivWithin (derivWithin (derivWithin L S) S) S V-G| ≤ K*|V|^(m-2)) :
    |hatDerivative H S L V| ≤ 2*K*|V|^(m-1) ∧
    |hatDerivative H S (hatDerivative H S L) V| ≤ 4*(1+B)*K*|V|^(m-2) ∧
    |hatDerivative H S (hatDerivative H S (hatDerivative H S L)) V-
      Real.exp (-3*H V)*G| ≤ 8*(1+4*B+2*B^2)*K*|V|^(m-2) := by
  let w := |V|
  let h₁ := derivWithin H S V
  let h₂ := derivWithin (derivWithin H S) S V
  let l₁ := derivWithin L S V
  let l₂ := derivWithin (derivWithin L S) S V
  let l₃ := derivWithin (derivWithin (derivWithin L S) S) S V
  change 0 < w at hW
  change w ≤ 1 at hW1
  change |l₁| ≤ K*w^(m-1) at hL1
  have hj : Real.exp (-H V) ≤ 2 := by
    have hh : -H V ≤ Real.log 2 := by linarith only [(abs_le.mp hH0).1]
    simpa only [Real.exp_log (by norm_num : 0 < (2 : ℝ))] using Real.exp_le_exp.mpr hh
  have hj2 : Real.exp (-2*H V) ≤ 4 := by
    rw [show -2*H V = -H V + -H V by ring,Real.exp_add]
    exact (mul_le_mul hj hj (Real.exp_nonneg _) (by norm_num : 0 ≤ (2 : ℝ))).trans_eq (by norm_num)
  have hj3 : Real.exp (-3*H V) ≤ 8 := by
    rw [show -3*H V = -2*H V + -H V by ring,Real.exp_add]
    exact (mul_le_mul hj2 hj (Real.exp_nonneg _) (by norm_num : 0 ≤ (4 : ℝ))).trans_eq (by norm_num)
  have hwEq : w^(m-1) = w*w^(m-2) := by
    calc
      _ = w^(1+(m-2)) := by congr 1; ring
      _ = _ := by rw [Real.rpow_add hW,Real.rpow_one]
  have hl₁ : |l₁| ≤ K*w^(m-2) := hL1.trans (by
    rw [hwEq,mul_left_comm]
    exact mul_le_of_le_one_left (by positivity) hW1)
  have hh₁l₁ : |h₁*l₁| ≤ B*K*w^(m-2) := by
    rw [abs_mul,mul_assoc]
    exact mul_le_mul hH1 hl₁ (abs_nonneg _) hB
  have hh₁l₂ : |h₁*l₂| ≤ B*K*w^(m-2) := by
    rw [abs_mul,mul_assoc]
    exact mul_le_mul hH1 hL2 (abs_nonneg _) hB
  have hh₂l₁ : |h₂*l₁| ≤ B*K*w^(m-2) := by
    rw [abs_mul]
    refine (mul_le_mul hH2 hL1 (abs_nonneg _) (by positivity)).trans_eq ?_
    change B/w*(K*w^(m-1)) = _
    rw [hwEq]
    field_simp [hW.ne']
  have hh₁sq : |h₁|^2 ≤ B^2 := pow_le_pow_left₀ (abs_nonneg _) hH1 2
  have hh₁sql₁ : |(h₁^2)*l₁| ≤ B^2*K*w^(m-2) := by
    rw [abs_mul,abs_pow,mul_assoc]
    exact mul_le_mul hh₁sq hl₁ (abs_nonneg _) (sq_nonneg _)
  have hSecond : |l₂-h₁*l₁| ≤ (1+B)*K*w^(m-2) := by
    calc
      _ ≤ |l₂|+|h₁*l₁| := abs_sub _ _
      _ ≤ _ := by linarith only [hL2,hh₁l₁]
  have hThird : |l₃-G-3*h₁*l₂+(2*h₁^2-h₂)*l₁| ≤ (1+4*B+2*B^2)*K*w^(m-2) := by
    rw [show l₃-G-3*h₁*l₂+(2*h₁^2-h₂)*l₁ =
      ((l₃-G)-3*(h₁*l₂))+2*(h₁^2*l₁)-(h₂*l₁) by ring]
    calc
      _ ≤ (|l₃-G|+3*|h₁*l₂|)+2*|h₁^2*l₁|+|h₂*l₁| := by
        apply (abs_sub _ _).trans
        apply add_le_add _ le_rfl
        apply (abs_add_le _ _).trans
        apply add_le_add
        · exact (abs_sub _ _).trans_eq (by rw [abs_mul,abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 3)])
        · rw [abs_mul,abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
      _ ≤ _ := by linarith only [hL3,hh₁l₂,hh₁sql₁,hh₂l₁]
  refine ⟨?_,?_,?_⟩
  · rw [hatDerivative,abs_mul,abs_of_pos (Real.exp_pos _),mul_assoc]
    exact mul_le_mul hj hL1 (abs_nonneg _) (by norm_num)
  · rw [rrF1ChDef_second hS (hH.of_le (by norm_num)) (hL.of_le (by norm_num)) hV]
    change |Real.exp (-2*H V)*(l₂-h₁*l₁)| ≤ _
    rw [abs_mul,abs_of_pos (Real.exp_pos _)]
    exact (mul_le_mul hj2 hSecond (abs_nonneg _) (by norm_num)).trans_eq (by ring)
  · rw [rrF1ChDef_third hS hH hL hV]
    change |Real.exp (-3*H V)*(l₃-3*h₁*l₂+(2*h₁^2-h₂)*l₁)-Real.exp (-3*H V)*G| ≤ _
    rw [← mul_sub,abs_mul,abs_of_pos (Real.exp_pos _)]
    have hRewrite : l₃-3*h₁*l₂+(2*h₁^2-h₂)*l₁-G =
        l₃-G-3*h₁*l₂+(2*h₁^2-h₂)*l₁ := by ring
    rw [hRewrite]
    exact (mul_le_mul hj3 hThird (abs_nonneg _) (by norm_num)).trans_eq (by ring)

end CriticalCollapse.RrChainC
