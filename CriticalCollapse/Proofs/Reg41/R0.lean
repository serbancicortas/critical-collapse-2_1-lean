module

public import CriticalCollapse.Proofs.Reg41.Integrate

@[expose] public section

/-!
# B0-REG41#R0-order01, clause R0.1 (`ℓ`, `Ω̄²`, `φ`)

: "ℓ(u,V) = ℓ(u,V₁) + ∫_{V₁}^V ∂_Vℓ extends continuously, and similarly φ.
Positivity of the limit: Ω̄²(u,0) = e^{ℓ(u,0)} > 0, because ℓ(u,0) is finite."
-/

namespace CriticalCollapse
namespace B0

open Set

/-- Graph node B0-REG41#R0-order01, clause R0.1: under (Q0), (Q1')
(`Reg41Inputs`), `ℓ = log Ω̄²` and `φ` extend continuously from `ℛ^II` to `ℛ^II ∪ C₀⁻`
(chart `(u,V)`), and `Ω̄²` extends continuously as `Ω̄²' = e^{ℓ'}`, so `Ω̄²' > 0` on
`ℛ^II ∪ C₀⁻`, in particular `Ω̄²(u,0) = e^{ℓ(u,0)} > 0` on `C₀⁻`. -/
theorem b0Reg41R0_lapsePhi {n : ℕ} (hn : 4 ≤ n) {Λ : ℝ} (hΛ : Λ < 0) {uIn : ℝ}
    {Ω2 r φ : ℝ × ℝ → ℝ} (h : Reg41Inputs n Λ uIn Ω2 r φ) :
    ∃ l' Ω2' φ' : ℝ × ℝ → ℝ,
      ContinuousOn l' (toUV n '' regionII n Λ uIn ∪ coneC0minus uIn) ∧
      EqOn l' (fun p => Real.log (Ω2 p)) (toUV n '' regionII n Λ uIn) ∧
      ContinuousOn Ω2' (toUV n '' regionII n Λ uIn ∪ coneC0minus uIn) ∧
      EqOn Ω2' Ω2 (toUV n '' regionII n Λ uIn) ∧
      (∀ p, Ω2' p = Real.exp (l' p) ∧ 0 < Ω2' p) ∧
      ContinuousOn φ' (toUV n '' regionII n Λ uIn ∪ coneC0minus uIn) ∧
      EqOn φ' φ (toUV n '' regionII n Λ uIn) := by
  have hn1 : 1 ≤ n := by omega
  obtain ⟨_, _, hΩc, _, hφc, hpos, _⟩ := h.smoothSolution 2 le_rfl
  obtain ⟨⟨Fφ, hFφc, hFφeq⟩, ⟨Fl, hFlc, hFleq⟩⟩ := h.pureVExtensions 1 le_rfl (by norm_num)
  have hld : DifferentiableOn ℝ (fun p => Real.log (Ω2 p)) (toUV n '' regionII n Λ uIn) :=
    (hΩc.log fun p hp => (hpos p hp).ne').differentiableOn (by norm_num)
  have hφd : DifferentiableOn ℝ φ (toUV n '' regionII n Λ uIn) :=
    hφc.differentiableOn (by norm_num)
  obtain ⟨l', hl'c, hl'eq⟩ := reg41_extend_of_partialV hn1 hΛ hld hFlc hFleq
  obtain ⟨φ', hφ'c, hφ'eq⟩ := reg41_extend_of_partialV hn1 hΛ hφd hFφc hFφeq
  refine ⟨l', fun p => Real.exp (l' p), φ', hl'c, hl'eq,
    Real.continuous_exp.comp_continuousOn hl'c, ?_, fun p => ⟨rfl, Real.exp_pos _⟩, hφ'c, hφ'eq⟩
  intro p hp
  simp only
  rw [hl'eq hp, Real.exp_log (hpos p hp)]

end B0
end CriticalCollapse
