module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import CriticalCollapse.Model.IsDoubleNullSolution
public import CriticalCollapse.Section3.AlphaC
public import CriticalCollapse.Section4.ConeC0Minus
public import CriticalCollapse.Proofs.SealP52.Main

/-!
# Provider for `CriticalCollapse.mainPropositionAuxiliaryExteriorRegion`

This module restates the frozen statement verbatim and proves it using
the theorem `CriticalCollapse.SealP52.mainPropositionAuxiliaryExteriorRegion_proof`
(`CriticalCollapse/Proofs/SealP52/Main.lean`).
It must not import the frozen anchor `CriticalCollapse.Section5.MainPropositionAuxiliaryExteriorRegion`.
-/

public section

namespace CriticalCollapse.Internal

theorem mainPropositionAuxiliaryExteriorRegion (k : ℕ) (hk : 2 ≤ k) (n : ℕ) (hn : 4 ≤ n)
    (Λ : ℝ) (hΛ : Λ < 0) (κ : ℝ) (hκ : 0 < κ) (C_H : ℝ) (hCH : 0 < C_H)
    (δ₁ δ₂ : ℝ) (hδ₁ : 1 < δ₁) (hδ₁₂ : δ₁ < δ₂) :
    let c := Real.sqrt ((2 * (n : ℝ) - 1) / (2 * n))
    let α := alphaC c
    δ₂ < c ^ 2 + 1 →
    ∃ U > 0, ∃ Vstar > 0, ∃ C > 0,
      ∀ uIn ∈ Set.Ico (-U) 0, ∀ V0 ∈ Set.Ioc 0 Vstar,
      ∀ (Sminus : Set (ℝ × ℝ)) (Ω2 r φ : ℝ × ℝ → ℝ),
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
        ∀ ε ∈ Set.Ioo 0 (-uIn),
        ∃ Ω2a ra φa : ℝ × ℝ → ℝ,
          let RExtEps := Set.Icc uIn (-ε) ×ˢ Set.Icc 0 V0
          let lΩa : ℝ × ℝ → ℝ := fun q => Real.log (Ω2a q)
          let lra : ℝ × ℝ → ℝ := fun q => Real.log (ra q)
          let ψa : ℝ × ℝ → ℝ := fun q =>
            φa q - ∑ j ∈ Finset.range (k + 1),
              q.2 ^ j / (Nat.factorial j : ℝ) * ((partialV Sminus)^[j] φ) (q.1, 0)
          let mixedPsi : ℕ → ℝ × ℝ → ℝ := fun m q =>
            derivWithin (fun u' => ((partialV RExtEps)^[m] ψa) (u', q.2))
              (Set.Icc uIn (-ε)) q.1
          let Fa : ℕ → ℝ × ℝ → ℝ := fun i q =>
            2 * mixedPsi (i + 1) q +
              (partialU RExtEps ra q / ra q) * ((partialV RExtEps)^[i + 1] ψa) q +
              (partialV RExtEps ra q / ra q) * mixedPsi i q +
              ∑ j ∈ Finset.Icc 1 i, (Nat.choose i j : ℝ) *
                (partialU RExtEps ((partialV RExtEps)^[j] lra) q *
                    ((partialV RExtEps)^[i - j + 1] ψa) q +
                  ((partialV RExtEps)^[j + 1] lra) q * mixedPsi (i - j) q)
          -- Existence and C^k regularity on R_{Ext,ε} (L.1987, L.2126)
          IsDoubleNullSolution k Λ RExtEps Ω2a ra φa ∧
          (∀ p ∈ RExtEps, 0 < ra p) ∧
          ContDiffOn ℝ (k - 1 : ℕ) (partialU RExtEps (partialV RExtEps φa)) RExtEps ∧
          ContDiffOn ℝ (k - 1 : ℕ) (partialU RExtEps (partialV RExtEps lΩa)) RExtEps ∧
          ContDiffOn ℝ k (partialU RExtEps (partialV RExtEps ra)) RExtEps ∧
          -- Definition 5.1 characteristic data on I_ε and N_ε (L.1950–1964)
          (∀ u ∈ Set.Icc uIn (-ε),
            ra (u, 0) = r (u, 0) ∧ Ω2a (u, 0) = Ω2 (u, 0) ∧ φa (u, 0) = φ (u, 0)) ∧
          (∀ V ∈ Set.Icc 0 V0,
            φa (-ε, V) = ∑ j ∈ Finset.range (k + 1),
              V ^ j / (Nat.factorial j : ℝ) * ((partialV Sminus)^[j] φ) (-ε, 0) ∧
            lΩa (-ε, V) = ∑ j ∈ Finset.range (k + 1),
              V ^ j / (Nat.factorial j : ℝ) * ((partialV Sminus)^[j] lΩ) (-ε, 0) ∧
            partialV RExtEps (partialV RExtEps ra) (-ε, V) =
              partialV RExtEps lΩa (-ε, V) * partialV RExtEps ra (-ε, V) -
                ra (-ε, V) * partialV RExtEps φa (-ε, V) ^ 2) ∧
          ra (-ε, 0) = r (-ε, 0) ∧
          partialV RExtEps ra (-ε, 0) = partialV Sminus r (-ε, 0) ∧
          -- Quantitative estimates in §§5.1.2–5.1.3 uniform in ε (L.1987–1988)
          ∀ p ∈ RExtEps,
            -- (A1 exterior)–(A4 exterior) (L.2048–2051), 0 ≤ i ≤ k - 1
            (∀ i : ℕ, i ≤ k - 1 →
              |((partialV RExtEps)^[i + 1] ra) p - ((partialV Sminus)^[i + 1] r) (p.1, 0)| ≤
                p.2 * |p.1| ^ (((i : ℝ) + 1) * (c ^ 2 + 1) + 1 + δ₁) ∧
              |((partialV RExtEps)^[i] lΩa) p - ((partialV Sminus)^[i] lΩ) (p.1, 0)| ≤
                p.2 * |p.1| ^ ((i : ℝ) * (c ^ 2 + 1) + δ₂) ∧
              (∫ u' in p.1..(-ε),
                  |u'| * partialU RExtEps ((partialV RExtEps)^[i] ψa) (u', p.2) ^ 2) ≤
                p.2 ^ 2 * |p.1| ^ (2 * ((i : ℝ) + 1) * (c ^ 2 + 1)) ∧
              (∫ V' in (0 : ℝ)..p.2, ((partialV RExtEps)^[i + 1] ψa) (p.1, V') ^ 2) +
                (∫ u' in p.1..(-ε), ∫ V' in (0 : ℝ)..p.2,
                  |u'|⁻¹ * ((partialV RExtEps)^[i + 1] ψa) (u', V') ^ 2) ≤
                p.2 ^ 2 * |p.1| ^ (2 * ((i : ℝ) + 1) * (c ^ 2 + 1))) ∧
            -- (preliminary aux 1) (L.2064)
            |partialV RExtEps ra p - κ / 2 * |p.1| ^ (c ^ 2 + 2)| ≤
              C * (|κ / 2 * |p.1| ^ (c ^ 2 + 2)| * |p.1| ^ (2 - α)) ∧
            |ra p - -p.1 / 2| ≤ C * |p.1| ^ (c ^ 2 + 2) ∧
            -- (preliminary aux 2) (L.2065)
            (∀ i : ℕ, i ≤ k - 1 →
              |((partialV RExtEps)^[i + 1] ra) p| ≤
                C * |p.1| ^ (((i : ℝ) + 1) * (c ^ 2 + 1) + 1) ∧
              |((partialV RExtEps)^[i] ra) p - ((partialV Sminus)^[i] r) (p.1, 0)| ≤
                C * (p.2 * |p.1| ^ (((i : ℝ) + 1) * (c ^ 2 + 1) + 1))) ∧
            -- (preliminary aux 3) (L.2066)
            C⁻¹ * |p.1| ^ (c ^ 2) ≤ Ω2a p ∧ Ω2a p ≤ C * |p.1| ^ (c ^ 2) ∧
            (∀ j : ℕ, 1 ≤ j → j ≤ k - 1 →
              |((partialV RExtEps)^[j] lΩa) p| ≤ C * |p.1| ^ ((j : ℝ) * (c ^ 2 + 1))) ∧
            -- (preliminary aux 4) (L.2067)
            |partialU RExtEps ra p + 1 / 2| ≤ C * |p.1| ^ (c ^ 2 + 1) ∧
            (∀ i : ℕ, i ≤ k - 1 →
              |partialU RExtEps ((partialV RExtEps)^[i] ra) p -
                  partialU Sminus ((partialV Sminus)^[i] r) (p.1, 0)| ≤
                C * (p.2 * |p.1| ^ (((i : ℝ) + 1) * (c ^ 2 + 1)))) ∧
            -- (bound for F aux epsilon) (L.2071)
            (∀ i : ℕ, i ≤ k - 1 →
              |Fa i p| ≤ C * (p.2 * |p.1| ^ (((i : ℝ) + 1) * (c ^ 2 + 1) + δ₁ - 1))) ∧
            -- δ₁ = δ₂ = c² + 1 bounds asserted at L.2126
            (∀ i : ℕ, i ≤ k - 1 →
              |((partialV RExtEps)^[i + 1] ra) p - ((partialV Sminus)^[i + 1] r) (p.1, 0)| ≤
                C * (p.2 * |p.1| ^ (((i : ℝ) + 2) * (c ^ 2 + 1) + 1)) ∧
              |((partialV RExtEps)^[i] lΩa) p - ((partialV Sminus)^[i] lΩ) (p.1, 0)| ≤
                C * (p.2 * |p.1| ^ (((i : ℝ) + 1) * (c ^ 2 + 1))) ∧
              |Fa i p| ≤ C * (p.2 * |p.1| ^ (((i : ℝ) + 2) * (c ^ 2 + 1) - 1))) ∧
            -- (pointwise dV phi low exterior) (L.2133)
            (∀ i : ℕ, i ≤ k - 1 →
              |((partialV RExtEps)^[i] φa) p - ((partialV Sminus)^[i] φ) (p.1, 0)| ≤
                C * (p.2 * |p.1| ^ (((i : ℝ) + 1) * (c ^ 2 + 1)))) ∧
            -- (pointwise du phi exterior) (L.2143)
            (∀ i : ℕ, i ≤ k - 1 →
              |partialU RExtEps ((partialV RExtEps)^[i] φa) p -
                  partialU Sminus ((partialV Sminus)^[i] φ) (p.1, 0)| ≤
                C * (p.2 * |p.1| ^ (((i : ℝ) + 1) * (c ^ 2 + 1) - 1))) ∧
            -- (pointwise dVk phi exterior) (L.2149)
            |((partialV RExtEps)^[k] φa) p| ≤ C * |p.1| ^ ((k : ℝ) * (c ^ 2 + 1)) ∧
            -- (pointwise dVk lapse exterior) (L.2154)
            |((partialV RExtEps)^[k] lΩa) p| ≤ C * |p.1| ^ ((k : ℝ) * (c ^ 2 + 1)) ∧
            -- (pointwise dVk r exterior) (L.2159)
            |((partialV RExtEps)^[k + 1] ra) p| ≤
              C * |p.1| ^ (((k : ℝ) + 1) * (c ^ 2 + 1) + 1) :=
  by exact CriticalCollapse.SealP52.mainPropositionAuxiliaryExteriorRegion_proof k hk n hn Λ hΛ κ hκ C_H hCH δ₁ δ₂ hδ₁ hδ₁₂

end CriticalCollapse.Internal

end
