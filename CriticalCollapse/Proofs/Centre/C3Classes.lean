module

public import CriticalCollapse.Proofs.YClass.Y1

/-!
# C3-CLASSES: the third-order vertex class `𝒴³_α([0,ℓ])` and the embeddings of `C^(3,α)`

Source: §1.3(a), L.80–93. The class `𝒴³_α` itself
(`MemY3`, `y3Semi`, `y3Norm`) is defined in `CriticalCollapse.Proofs.YClass.Defs`
(L.87–91) and is reused here. `f′`, `f‴` are within-domain derivatives on
`[0,ℓ]`. `β = α − ½`, `θ = (1−α)/2`.
-/

@[expose] public section

namespace CriticalCollapse
namespace Centre

open Set YClass

/-- Helper: `f‴ = (f′)″` for within-domain derivatives on any set. -/
theorem iter3_eq_iter2_deriv (ℓ : ℝ) (f : ℝ → ℝ) :
    iteratedDerivWithin 3 f (Icc 0 ℓ) =
      iteratedDerivWithin 2 (derivWithin f (Icc 0 ℓ)) (Icc 0 ℓ) :=
  iteratedDerivWithin_succ'

/-- Helper: the weighted quotient set of `f‴` is that of `(f′)″`. -/
theorem wSet3_eq (α ℓ : ℝ) (f : ℝ → ℝ) :
    wSet 3 α ℓ f = wSet 2 α ℓ (derivWithin f (Icc 0 ℓ)) := by
  simp only [wSet, iter3_eq_iter2_deriv]

/-- Graph node C3-CLASSES: for `f ∈ C³([0,ℓ])`, `ℓ > 0`,
`f ∈ 𝒴³_α ⇔ f′ ∈ 𝒴_α` (CT's `k = 2` class), with the same seminorm `[f]_𝒴³ = [f′]_𝒴`. -/
theorem c3Classes_iff {α ℓ : ℝ} (hℓ : 0 < ℓ) {f : ℝ → ℝ} (hf : ContDiffOn ℝ 3 f (Icc 0 ℓ)) :
    (MemY3 α ℓ f ↔ MemY α ℓ (derivWithin f (Icc 0 ℓ))) ∧
      y3Semi α ℓ f = ySemi α ℓ (derivWithin f (Icc 0 ℓ)) := by
  have hd : ContDiffOn ℝ 2 (derivWithin f (Icc 0 ℓ)) (Icc 0 ℓ) :=
    ((contDiffOn_succ_iff_derivWithin (n := 2) (uniqueDiffOn_Icc hℓ)).1 hf).2.2
  refine ⟨⟨fun h => ⟨hd, (wSet3_eq α ℓ f) ▸ h.2⟩, fun h => ⟨hf, (wSet3_eq α ℓ f) ▸ h.2⟩⟩, ?_⟩
  simp only [y3Semi, ySemi, wSemi, wSet3_eq]

/-- Graph node C3-CLASSES: GT-CT-Y1 applies to `q := f‴` for
`f ∈ 𝒴³_α([0,ℓ])`, `α ∈ (½,1)`, `ℓ > 0`: `|q(x) − q(0)| ≤ c₁[f]_𝒴³ x^β` on `[0,ℓ]`, and
`q ∈ C^(0,β)` with `[q]_β ≤ c₂[f]_𝒴³`. -/
theorem c3Classes_y1 {α ℓ : ℝ} (hα : 1 / 2 < α ∧ α < 1) (hℓ : 0 < ℓ) {f : ℝ → ℝ}
    (hf : MemY3 α ℓ f) :
    (∀ x ∈ Icc (0 : ℝ) ℓ,
      |iteratedDerivWithin 3 f (Icc 0 ℓ) x - iteratedDerivWithin 3 f (Icc 0 ℓ) 0|
        ≤ yc1 α * y3Semi α ℓ f * x ^ (α - 1 / 2)) ∧
      BddAbove (holderSet (α - 1 / 2) ℓ (iteratedDerivWithin 3 f (Icc 0 ℓ))) ∧
      holderSemi (α - 1 / 2) ℓ (iteratedDerivWithin 3 f (Icc 0 ℓ)) ≤ yc2 α * y3Semi α ℓ f := by
  obtain ⟨hiff, hsemi⟩ := c3Classes_iff (α := α) hℓ hf.1
  have hY : MemY α ℓ (derivWithin f (Icc 0 ℓ)) := hiff.1 hf
  have hH := gtCtY1_memC2Holder hα hY
  rw [hsemi, iter3_eq_iter2_deriv]
  exact ⟨fun x hx => gtCtY1_vertexBound hα hY hx, hH.1.2, hH.2⟩

/-- Graph node C3-CLASSES, first embedding:
`C^(3,α)([0,ℓ]) ⊂ 𝒴³_α([0,ℓ])` with `[f]_𝒴³ ≤ ℓ^½ [f‴]_α`. -/
theorem c3Classes_c3alpha_subset {α ℓ : ℝ} (hℓ : 0 < ℓ) {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ 3 f (Icc 0 ℓ))
    (hH : BddAbove (holderSet α ℓ (iteratedDerivWithin 3 f (Icc 0 ℓ)))) :
    MemY3 α ℓ f ∧
      y3Semi α ℓ f ≤ ℓ ^ (1 / 2 : ℝ) * holderSemi α ℓ (iteratedDerivWithin 3 f (Icc 0 ℓ)) := by
  obtain ⟨hiff, hsemi⟩ := c3Classes_iff (α := α) hℓ hf
  have hd : ContDiffOn ℝ 2 (derivWithin f (Icc 0 ℓ)) (Icc 0 ℓ) :=
    ((contDiffOn_succ_iff_derivWithin (n := 2) (uniqueDiffOn_Icc hℓ)).1 hf).2.2
  rw [iter3_eq_iter2_deriv] at hH ⊢
  have := gtCtY1_c2alpha_subset (α := α) (ℓ := ℓ) ⟨hd, hH⟩
  exact ⟨hiff.2 this.1, hsemi ▸ this.2⟩

/-- Graph node C3-CLASSES, second embedding:
`C^(3,1)([0,ℓ]) ⊂ 𝒴³_α([0,ℓ])` for every `α < 1` (`f‴` Lipschitz on `[0,ℓ]`). -/
theorem c3Classes_c31_subset {ℓ : ℝ} {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ 3 f (Icc 0 ℓ))
    (hL : BddAbove (holderSet 1 ℓ (iteratedDerivWithin 3 f (Icc 0 ℓ)))) :
    ∀ α : ℝ, α < 1 → MemY3 α ℓ f := by
  intro α hα
  refine ⟨hf, ?_⟩
  set q := iteratedDerivWithin 3 f (Icc 0 ℓ)
  set L := holderSemi 1 ℓ q
  refine ⟨ℓ ^ (1 / 2 : ℝ) * (L * ℓ ^ (1 - α)), ?_⟩
  rintro r ⟨x, y, hx0, hxl, hy0, hyl, hxy, hxy2, rfl⟩
  have hb : |q x - q y| ≤ L * |x - y| := by
    have h1 : |q x - q y| / |x - y| ^ (1 : ℝ) ≤ L :=
      le_csSup hL ⟨x, ⟨hx0.le, hxl⟩, y, ⟨hy0, hyl⟩, fun h => by simp [h] at hxy, rfl⟩
    rw [Real.rpow_one, div_le_iff₀ hxy] at h1
    exact h1
  have hL0 : 0 ≤ L := Real.sSup_nonneg (by rintro r ⟨x, -, y, -, -, rfl⟩; positivity)
  have hd1 : |x - y| = |x - y| ^ (1 - α) * |x - y| ^ α := by
    rw [← Real.rpow_add hxy]; simp
  have hxyl : |x - y| ≤ ℓ := by linarith
  have hd2 : |x - y| ^ (1 - α) ≤ ℓ ^ (1 - α) :=
    Real.rpow_le_rpow hxy.le hxyl (by linarith)
  have hxl2 : x ^ (1 / 2 : ℝ) ≤ ℓ ^ (1 / 2 : ℝ) :=
    Real.rpow_le_rpow hx0.le hxl (by norm_num)
  have hpa := Real.rpow_pos_of_pos hxy α
  have h0 := Real.rpow_nonneg hx0.le (1 / 2 : ℝ)
  have h3 := Real.rpow_nonneg hxy.le (1 - α)
  have h4 := Real.rpow_nonneg (hx0.le.trans hxl) (1 / 2 : ℝ)
  rw [div_le_iff₀ hpa]
  calc x ^ (1 / 2 : ℝ) * |q x - q y|
      ≤ x ^ (1 / 2 : ℝ) * (L * (|x - y| ^ (1 - α) * |x - y| ^ α)) := by
        rw [← hd1]; gcongr
    _ ≤ ℓ ^ (1 / 2 : ℝ) * (L * (ℓ ^ (1 - α) * |x - y| ^ α)) := by gcongr
    _ = _ := by ring

/-- Graph node C3-CLASSES: the family exponents. For `n = 4`,
`α = 14/23 ∈ (½,1)`, `β = α − ½ = 5/46`, `θ = (1−α)/2 = 9/46`; for `n ≥ 5`, `α = ¾ ∈ (½,1)`. -/
theorem c3Classes_familyExponents :
    ((1 / 2 : ℝ) < 14 / 23 ∧ (14 / 23 : ℝ) < 1 ∧ (14 / 23 : ℝ) - 1 / 2 = 5 / 46 ∧
        (1 - 14 / 23 : ℝ) / 2 = 9 / 46) ∧
      ((1 / 2 : ℝ) < 3 / 4 ∧ (3 / 4 : ℝ) < 1) := by
  norm_num

end Centre
end CriticalCollapse
