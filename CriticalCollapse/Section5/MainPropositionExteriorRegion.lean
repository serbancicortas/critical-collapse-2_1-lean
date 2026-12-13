-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import CriticalCollapse.Model.IsDoubleNullSolution
public import CriticalCollapse.Model.HasTrappedCircle
public import CriticalCollapse.Section3.AlphaC
public import CriticalCollapse.Section4.ConeC0Minus
import CriticalCollapse.Internal.MainPropositionExteriorRegion

@[expose] public section

namespace CriticalCollapse

/-- **Proposition 5.1** (`main proposition exterior region`; `main-2026-12-04.tex` L.1836–1850;
graph node `P:main-proposition-exterior-region`). Let `k ≥ 2` and `n ≥ 4` be integers, `Λ < 0`,
`κ > 0` (`κ_{Λ,n}` in L.1837), and `C_H > 0` (the constant for the background estimates on `C₀⁻`).
Put `c = √((2n - 1)/(2n))` and `α = alphaC c`.

Assume `(Ω², r, φ)` is a `C^k_{u,V}` solution of the double-null system (`IsDoubleNullSolution k`
in `(u, V)` coordinates, where `Ω2` denotes `Ω̄²`) on a past-of-`C₀⁻` domain `S⁻ ⊆ {V ≤ 0}`
containing `C₀⁻ = coneC0Minus u_in` and `[u_in, u₁] × [-δ, 0]` for every `u₁ ∈ [u_in, 0)` (with
some `δ > 0`), and satisfies the `C₀⁻` hypotheses `(phi on C0-)`–`(Omega on C0-)` (L.1839–1842)
for `0 ≤ i ≤ k + 1`, `1 ≤ j ≤ k` with constant `C_H`. Then there exist `U, V_*, C > 0` depending
only on `(k, n, Λ, κ, C_H)` such that for every `u_in ∈ [-U, 0)` and `V₀ ∈ (0, V_*]`, the
solution extends as a `C^k_{u,V}` solution `(Ω̄²_E, r_E, φ_E)` to `ℛ_Ext = [u_in, 0) × [0, V₀]`
(L.1846–1847), with:
* `IsDoubleNullSolution k Λ ℛ_Ext Ω̄²_E r_E φ_E`, plus `ContDiffOn ℝ (k - 1)` for `∂_u ∂_V φ_E`
  and `∂_u ∂_V log Ω̄²_E` and `ContDiffOn ℝ k` for `∂_u ∂_V r_E` on `ℛ_Ext` (so the top mixed
  derivatives are classical under R-MIX, `∂_u ∂_V^m f := ∂_V^{m-1}(∂_u ∂_V f)`);
* agreement with `(Ω², r, φ)` on `C₀⁻` together with matching transverse `V`-jets across `C₀⁻`
  (order `≤ k` for `φ`, `log Ω̄²` and `≤ k + 1` for `r`, node `#jet-matching-on-c0`);
* the quantitative estimates `(phi on C0-)`–`(Omega on C0-)` on all of `ℛ_Ext` with constant `C`;
* `∂_V r_E > 0` on `ℛ_Ext` and `¬ HasTrappedCircle ℛ_Ext r_E` (L.1849–1850, L.2288).

Here `x ≲ y` is read as `|x| ≤ C y`, `x ∼ y` as `C⁻¹ y ≤ x ≤ C y`, `A = B + O(h)` as
`|A - B| ≤ C h`, and `A = B(1 + O(h))` as `|A - B| ≤ C |B| h`, with partial derivatives taken
within `S⁻` (respectively `ℛ_Ext`). The informal clause "represents a locally naked singularity
spacetime" (L.1850) requires the interior region in the model gauge (`IsLocallyNaked`) and is
assembled in Section 7 rather than inside this `(u, V)`-exterior statement. -/
theorem mainPropositionExteriorRegion (k : ℕ) (hk : 2 ≤ k) (n : ℕ) (hn : 4 ≤ n)
    (Λ : ℝ) (hΛ : Λ < 0) (κ : ℝ) (hκ : 0 < κ) (C_H : ℝ) (hCH : 0 < C_H) :
    ∃ U > 0, ∃ Vstar > 0, ∃ C > 0,
      ∀ uIn ∈ Set.Ico (-U) 0, ∀ V0 ∈ Set.Ioc 0 Vstar,
      ∀ (Sminus : Set (ℝ × ℝ)) (Ω2 r φ : ℝ × ℝ → ℝ),
        let c := Real.sqrt ((2 * (n : ℝ) - 1) / (2 * n))
        let α := alphaC c
        let lΩ : ℝ × ℝ → ℝ := fun q => Real.log (Ω2 q)
        (Sminus ⊆ {q : ℝ × ℝ | q.2 ≤ 0}) →
        coneC0Minus uIn ⊆ Sminus →
        (∀ u₁ ∈ Set.Ico uIn 0, ∃ δ > 0, Set.Icc uIn u₁ ×ˢ Set.Icc (-δ) 0 ⊆ Sminus) →
        IsDoubleNullSolution k Λ Sminus Ω2 r φ →
        (∀ u ∈ Set.Ico uIn 0,
          -- `phi on C0-` (L.1839)
          C_H⁻¹ * |Real.log (-u)| ≤ |φ (u, 0)| ∧ |φ (u, 0)| ≤ C_H * |Real.log (-u)| ∧
          C_H⁻¹ * |u|⁻¹ ≤ |partialU Sminus φ (u, 0)| ∧
          |partialU Sminus φ (u, 0)| ≤ C_H * |u|⁻¹ ∧
          (∀ j : ℕ, 1 ≤ j → j ≤ k →
            |((partialV Sminus)^[j] φ) (u, 0)| ≤ C_H * |u| ^ ((j : ℝ) * (c ^ 2 + 1))) ∧
          (∀ j : ℕ, 1 ≤ j → j ≤ k →
            |((partialV Sminus)^[j - 1] (partialU Sminus (partialV Sminus φ))) (u, 0)| ≤
              C_H * |u| ^ ((j : ℝ) * (c ^ 2 + 1) - 1)) ∧
          -- `r on C0-` (L.1840)
          |r (u, 0) - -u / 2| ≤ C_H * |u| ^ (c ^ 2 + 2) ∧
          |partialU Sminus r (u, 0) + 1 / 2| ≤ C_H * |u| ^ (c ^ 2 + 1) ∧
          |partialV Sminus r (u, 0) - κ / 2 * |u| ^ (c ^ 2 + 2)| ≤
            C_H * (|κ / 2 * |u| ^ (c ^ 2 + 2)| * |u| ^ (2 - α)) ∧
          -- `der r on C0-` (L.1841)
          (∀ i : ℕ, i ≤ k + 1 →
            |((partialV Sminus)^[i] r) (u, 0)| ≤ C_H * |u| ^ ((i : ℝ) * (c ^ 2 + 1) + 1)) ∧
          |partialU Sminus r (u, 0)| ≤ C_H ∧
          (∀ i : ℕ, 1 ≤ i → i ≤ k + 1 →
            |((partialV Sminus)^[i - 1] (partialU Sminus (partialV Sminus r))) (u, 0)| ≤
              C_H * |u| ^ ((i : ℝ) * (c ^ 2 + 1))) ∧
          -- `Omega on C0-` (L.1842)
          C_H⁻¹ * |u| ^ (c ^ 2) ≤ Ω2 (u, 0) ∧ Ω2 (u, 0) ≤ C_H * |u| ^ (c ^ 2) ∧
          |partialU Sminus Ω2 (u, 0)| ≤ C_H * |u| ^ (c ^ 2 - 1) ∧
          (∀ j : ℕ, 1 ≤ j → j ≤ k →
            |((partialV Sminus)^[j] lΩ) (u, 0)| ≤ C_H * |u| ^ ((j : ℝ) * (c ^ 2 + 1))) ∧
          (∀ j : ℕ, 1 ≤ j → j ≤ k →
            |((partialV Sminus)^[j - 1] (partialU Sminus (partialV Sminus lΩ))) (u, 0)| ≤
              C_H * |u| ^ ((j : ℝ) * (c ^ 2 + 1) - 1))) →
        ∃ Ω2E rE φE : ℝ × ℝ → ℝ,
          let RExt := Set.Ico uIn 0 ×ˢ Set.Icc 0 V0
          let lΩE : ℝ × ℝ → ℝ := fun q => Real.log (Ω2E q)
          -- (E1) C^k extension on R_Ext (L.1845–1848)
          IsDoubleNullSolution k Λ RExt Ω2E rE φE ∧
          ContDiffOn ℝ (k - 1 : ℕ) (partialU RExt (partialV RExt φE)) RExt ∧
          ContDiffOn ℝ (k - 1 : ℕ) (partialU RExt (partialV RExt lΩE)) RExt ∧
          ContDiffOn ℝ k (partialU RExt (partialV RExt rE)) RExt ∧
          -- (E2) agrees on C_0^- and matches transverse V-jets (L.1845; `#jet-matching-on-c0`)
          (∀ u ∈ Set.Ico uIn 0,
            Ω2E (u, 0) = Ω2 (u, 0) ∧ rE (u, 0) = r (u, 0) ∧ φE (u, 0) = φ (u, 0) ∧
            (∀ j : ℕ, j ≤ k →
              ((partialV RExt)^[j] φE) (u, 0) = ((partialV Sminus)^[j] φ) (u, 0)) ∧
            (∀ j : ℕ, j ≤ k →
              ((partialV RExt)^[j] lΩE) (u, 0) = ((partialV Sminus)^[j] lΩ) (u, 0)) ∧
            (∀ i : ℕ, i ≤ k + 1 →
              ((partialV RExt)^[i] rE) (u, 0) = ((partialV Sminus)^[i] r) (u, 0))) ∧
          -- (E3) quantitative estimates `(phi on C0-)`–`(Omega on C0-)` on R_Ext (L.1849)
          (∀ p ∈ RExt,
            C⁻¹ * |Real.log (-p.1)| ≤ |φE p| ∧ |φE p| ≤ C * |Real.log (-p.1)| ∧
            C⁻¹ * |p.1|⁻¹ ≤ |partialU RExt φE p| ∧ |partialU RExt φE p| ≤ C * |p.1|⁻¹ ∧
            (∀ j : ℕ, 1 ≤ j → j ≤ k →
              |((partialV RExt)^[j] φE) p| ≤ C * |p.1| ^ ((j : ℝ) * (c ^ 2 + 1))) ∧
            (∀ j : ℕ, 1 ≤ j → j ≤ k →
              |((partialV RExt)^[j - 1] (partialU RExt (partialV RExt φE))) p| ≤
                C * |p.1| ^ ((j : ℝ) * (c ^ 2 + 1) - 1)) ∧
            |rE p - -p.1 / 2| ≤ C * |p.1| ^ (c ^ 2 + 2) ∧
            |partialU RExt rE p + 1 / 2| ≤ C * |p.1| ^ (c ^ 2 + 1) ∧
            |partialV RExt rE p - κ / 2 * |p.1| ^ (c ^ 2 + 2)| ≤
              C * (|κ / 2 * |p.1| ^ (c ^ 2 + 2)| * |p.1| ^ (2 - α)) ∧
            (∀ i : ℕ, i ≤ k + 1 →
              |((partialV RExt)^[i] rE) p| ≤ C * |p.1| ^ ((i : ℝ) * (c ^ 2 + 1) + 1)) ∧
            |partialU RExt rE p| ≤ C ∧
            (∀ i : ℕ, 1 ≤ i → i ≤ k + 1 →
              |((partialV RExt)^[i - 1] (partialU RExt (partialV RExt rE))) p| ≤
                C * |p.1| ^ ((i : ℝ) * (c ^ 2 + 1))) ∧
            C⁻¹ * |p.1| ^ (c ^ 2) ≤ Ω2E p ∧ Ω2E p ≤ C * |p.1| ^ (c ^ 2) ∧
            |partialU RExt Ω2E p| ≤ C * |p.1| ^ (c ^ 2 - 1) ∧
            (∀ j : ℕ, 1 ≤ j → j ≤ k →
              |((partialV RExt)^[j] lΩE) p| ≤ C * |p.1| ^ ((j : ℝ) * (c ^ 2 + 1))) ∧
            (∀ j : ℕ, 1 ≤ j → j ≤ k →
              |((partialV RExt)^[j - 1] (partialU RExt (partialV RExt lΩE))) p| ≤
                C * |p.1| ^ ((j : ℝ) * (c ^ 2 + 1) - 1))) ∧
          -- (E4) no trapped surfaces in R_Ext (L.1849–1850, L.2288)
          (∀ p ∈ RExt, 0 < partialV RExt rE p) ∧
          ¬ HasTrappedCircle RExt rE :=
-- FROZEN_ANCHOR_PROOF_BEGIN
  by exact CriticalCollapse.Internal.mainPropositionExteriorRegion k hk n hn Λ hΛ κ hκ C_H hCH
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end CriticalCollapse
-- FROZEN_ANCHOR_SUFFIX_END
