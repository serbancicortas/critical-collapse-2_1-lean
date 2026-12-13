module

public import CriticalCollapse.Proofs.CtxHol.ScalarFromBase
public import CriticalCollapse.Proofs.CtxHol2.EdgeBounds

@[expose] public section

namespace CriticalCollapse.CtxHol

open Set ZClass

/-- Graph node CTX-HOL: the pure scalar
part of the level-two sup estimate, using exactly the source size `S_2` and
low-order assumptions. No finite edge-sup, transport, coefficient or higher
regularity premise is added. The constant precedes all rectangles and solutions. -/
theorem ctxHol_scalar_second_sups (r₀ k : ℝ) (hr₀ : 0 < r₀) :
    ∃ C : ℝ, 0 < C ∧
    ∀ Λ u₀ u₁ v₀ v₁ : ℝ, u₀ < u₁ → v₀ < v₁ → u₁-u₀ ≤ 1 → v₁-v₀ ≤ 1 →
    ∀ Ω2 r φ : ℝ × ℝ → ℝ,
    let Q := Icc u₀ u₁ ×ˢ Icc v₀ v₁
    IsDoubleNullSolution 2 Λ Q Ω2 r φ → BaseBounds Λ r₀ k Q Ω2 r φ →
      supNorm Q (partialU Q (partialU Q φ)) ≤
        ENNReal.ofReal C * (1 + edgeTwoSup u₀ u₁ v₀ v₁ Ω2 r φ) ∧
      supNorm Q (partialV Q (partialV Q φ)) ≤
        ENNReal.ofReal C * (1 + edgeTwoSup u₀ u₁ v₀ v₁ Ω2 r φ) := by
  obtain ⟨C,hC,hPure⟩ := ctxHol_scalar_second_pure_sup r₀ k hr₀
  refine ⟨C,hC,?_⟩
  intro Λ u₀ u₁ v₀ v₁ hu hv huLen hvLen Ω2 r φ
  dsimp only
  intro hsol hb
  let S := edgeTwoSup u₀ u₁ v₀ v₁ Ω2 r φ
  have hfin : S ≠ ⊤ := (ctxHol_edgeTwoSup_finite hu hv hsol).ne
  have hsups := ctxHol_scalar_edge_sups_le u₀ u₁ v₀ v₁ Ω2 r φ
  have heU : ∀ u ∈ Icc u₀ u₁,
      |iteratedDerivWithin 2 (fun u => φ (u,v₀)) (Icc u₀ u₁) u| ≤ S.toReal := by
    intro u hu'
    exact (abs_le_supNorm1 (ne_top_of_le_ne_top hfin hsups.1) hu').trans
      (ENNReal.toReal_mono hfin hsups.1)
  have heV : ∀ v ∈ Icc v₀ v₁,
      |iteratedDerivWithin 2 (fun v => φ (u₀,v)) (Icc v₀ v₁) v| ≤ S.toReal := by
    intro v hv'
    exact (abs_le_supNorm1 (ne_top_of_le_ne_top hfin hsups.2) hv').trans
      (ENNReal.toReal_mono hfin hsups.2)
  have hpure := hPure Λ u₀ u₁ v₀ v₁ hu hv huLen hvLen Ω2 r φ hsol hb
    S.toReal ENNReal.toReal_nonneg heU heV
  have hreal : ENNReal.ofReal (C * (1 + S.toReal)) = ENNReal.ofReal C * (1 + S) := by
    rw [ENNReal.ofReal_mul hC.le, ENNReal.ofReal_add (by norm_num) ENNReal.toReal_nonneg,
      ENNReal.ofReal_one, ENNReal.ofReal_toReal hfin]
  constructor
  · rw [← hreal]
    exact supNorm_le_ofReal (fun p hp => (hpure p hp).1)
  · rw [← hreal]
    exact supNorm_le_ofReal (fun p hp => (hpure p hp).2)

end CriticalCollapse.CtxHol
