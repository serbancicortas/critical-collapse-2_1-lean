module

public import CriticalCollapse.Proofs.P5a288.Smallness

@[expose] public section
namespace CriticalCollapse.ExtOwnerD

/-- Graph node P52P, finite smallness step:
a finite family of positive-exponent power requirements has one positive
cutoff, independent of every later interval, width and solution. -/
theorem finite_power_threshold {ι : Type*} [Fintype ι] [Nonempty ι]
    (A θ B : ι → ℝ) (hθ : ∀ i, 0 < θ i) (hB : ∀ i, 0 < B i) :
    ∃ U : ℝ, 0 < U ∧ U ≤ 1 ∧
      ∀ x : ℝ, 0 < x → x ≤ U → ∀ i, A i*x^(θ i) ≤ B i := by
  classical
  have he : ∀ i, ∃ U : ℝ, 0 < U ∧ U ≤ 1 ∧
      ∀ x : ℝ, 0 < x → x ≤ U → A i*x^(θ i) ≤ B i := by
    intro i
    exact P52gData.datar_smallness (hθ i) (hB i) (A i)
  choose cap hcap _hcap1 hsmall using he
  let U := min 1 (Finset.univ.inf' Finset.univ_nonempty cap)
  have hU : 0 < U := lt_min zero_lt_one
    ((Finset.lt_inf'_iff _).mpr (fun i _ => hcap i))
  refine ⟨U,hU,min_le_left _ _,?_⟩
  intro x hx hxU i
  have hUi : U ≤ cap i := (min_le_right _ _).trans
    (Finset.inf'_le cap (Finset.mem_univ i))
  exact hsmall i x hx (hxU.trans hUi)

/-- Graph node P52P: all U-1 through U-9b requirements have a common
positive cutoff after the analytic coefficients have been fixed. There is
no width variable or width-smallness requirement in this selection. -/
theorem generalized_bootstrap_threshold (β δ₁ δ₂ C_H C_L K_r K₄ K₃ K₂ K₁ : ℝ)
    (hδ₁ : 0 < δ₁) (hδ₁₂ : δ₁ < δ₂) (hδ₂ : δ₂ < β) (hCH : 1 ≤ C_H) :
    ∃ U : ℝ, 0 < U ∧ U ≤ 1 ∧
    ∀ x : ℝ, 0 < x → x ≤ U →
      x^δ₁ ≤ (2*C_H)⁻¹ ∧ x^β ≤ 1/2 ∧ x^δ₂ ≤ Real.log 2 ∧
      K_r*x^β ≤ (2*C_H)⁻¹ ∧
      K₄*x^(2*δ₁) ≤ 1/2 ∧ K₃*x^δ₁ ≤ 1/2 ∧
      K₂*x^(β-δ₂) ≤ 1/2 ∧ K₁*x^(δ₂-δ₁) ≤ 1/2 ∧
      C_L*x^β ≤ (2*C_H)⁻¹ ∧ C_H*x^(β-δ₂) ≤ 1/2 := by
  let A : Fin 10 → ℝ := ![1,1,1,K_r,K₄,K₃,K₂,K₁,C_L,C_H]
  let θ : Fin 10 → ℝ := ![δ₁,β,δ₂,β,2*δ₁,δ₁,β-δ₂,δ₂-δ₁,β,β-δ₂]
  let B : Fin 10 → ℝ := ![(2*C_H)⁻¹,1/2,Real.log 2,(2*C_H)⁻¹,1/2,1/2,1/2,1/2,(2*C_H)⁻¹,1/2]
  have hθ : ∀ i, 0 < θ i := by
    intro i
    fin_cases i <;> dsimp [θ] <;> linarith
  have hB : ∀ i, 0 < B i := by
    intro i
    fin_cases i <;> dsimp [B] <;> positivity
  obtain ⟨U,hU,hU1,hsmall⟩ := finite_power_threshold A θ B hθ hB
  refine ⟨U,hU,hU1,?_⟩
  intro x hx hxU
  have hs := hsmall x hx hxU
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · simpa [A,θ,B] using hs 0
  · simpa [A,θ,B] using hs 1
  · simpa [A,θ,B] using hs 2
  · simpa [A,θ,B] using hs 3
  · simpa [A,θ,B] using hs 4
  · simpa [A,θ,B] using hs 5
  · simpa [A,θ,B] using hs 6
  · simpa [A,θ,B] using hs 7
  · simpa [A,θ,B] using hs 8
  · simpa [A,θ,B] using hs 9

end CriticalCollapse.ExtOwnerD
