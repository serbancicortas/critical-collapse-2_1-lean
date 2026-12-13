-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import CriticalCollapse.Model.IsDoubleNullSolution
public import CriticalCollapse.Section3.AlphaC
public import CriticalCollapse.Section4.ConeC0Minus
import CriticalCollapse.Internal.MainPropositionAuxiliaryExteriorRegion

@[expose] public section

namespace CriticalCollapse

/-- **Proposition 5.2** (`main proposition auxiliary exterior region`; `main-2026-12-04.tex`
L.1985–1988, made precise in §5.1.2 L.2042–2127 and §5.1.3 L.2128–2163; graph node
`P:main-proposition-auxiliary-exterior-region`). Let `k ≥ 2` and `n ≥ 4` be integers, `Λ < 0`,
`κ > 0`, `C_H > 0`, and `1 < δ₁ < δ₂ < c² + 1` where `c = √((2n - 1)/(2n))` and `α = alphaC c`.

There exist `U, V_*, C > 0` depending only on `(k, n, Λ, κ, C_H, δ₁, δ₂)` (independent of `ε`)
such that for every `u_in ∈ [-U, 0)`, `V₀ ∈ (0, V_*]`, any background `(Ω², r, φ)` on `S⁻`
satisfying the `C₀⁻` hypotheses of Proposition 5.1 (L.1837–1842) with constant `C_H`, and every
`ε ∈ (0, -u_in)`, the auxiliary solution `(Ω̄²_{aux,ε}, r_{aux,ε}, φ_{aux,ε})` of Definition 5.1
(L.1948–1967) exists on `ℛ_{Ext,ε} = [u_in, -ε] × [0, V₀]` as a `C^k_{u,V}` solution
(`IsDoubleNullSolution k Λ ℛ_{Ext,ε} Ω̄²_a r_a φ_a` with `r_a > 0` and classical mixed derivatives
`∂_u ∂_V φ_a, ∂_u ∂_V log Ω̄²_a ∈ C^{k-1}`, `∂_u ∂_V r_a ∈ C^k`), satisfies the characteristic data
equations `(data on V=0 ext)`–`(data r on u=-epsilon ext)` (L.1950–1964), and satisfies with
constant `C` (independent of `ε`):
* `(A1 exterior)`–`(A4 exterior)` (L.2048–2051), `(preliminary aux 1)`–`(preliminary aux 4)`
  (L.2064–2067), and `(bound for F aux epsilon)` (L.2071) for `ψ_{aux,ε}` (L.1998) and the
  commuted-wave residual `F^i_{aux,ε}` of Lemma 5.2 (L.2008–2011), where `∂_u ∂_V^m ψ_{aux,ε}`
  is the `u`-slice derivative on `[u_in, -ε]` (classical up to `m = k` by R-MIX);
* the `δ₁ = δ₂ = c² + 1` forms of `(A1 exterior)`, `(A2 exterior)` and `(bound for F aux epsilon)`
  with constant `C` asserted at L.2126;
* the pointwise estimates `(pointwise dV phi low exterior)` (L.2133), `(pointwise du phi exterior)`
  (L.2143), `(pointwise dVk phi exterior)` (L.2149), `(pointwise dVk lapse exterior)` (L.2154), and
  `(pointwise dVk r exterior)` (L.2159). -/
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
-- FROZEN_ANCHOR_PROOF_BEGIN
  by exact CriticalCollapse.Internal.mainPropositionAuxiliaryExteriorRegion k hk n hn Λ hΛ κ hκ C_H hCH δ₁ δ₂ hδ₁ hδ₁₂
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end CriticalCollapse
-- FROZEN_ANCHOR_SUFFIX_END
