module

public import Mathlib
public import CriticalCollapse.Proofs.Loc4b.D1Ident

/-!
# GT-CT-D1, clauses `k ≥ 1`

For `H ∈ C^k(Δ_J)`, `k ≥ 1`: `D[H] ∈ C^{k+1}(Δ_J)` solves `D_ρρ − D_tt = H` classically, with
`D = D_ρ = 0` at `ρ = 0`; it is the unique `C²(Δ_J)` solution with these data; and
`∂_ρ²D = H` on `Γ`.
-/

@[expose] public section

namespace CriticalCollapse
namespace Loc4b

open Set Loc4 Abel

theorem d1Dom_sideTriangle (t₀ : ℝ) {δ : ℝ} (hδ : 0 < δ) : D1Dom (sideTriangle t₀ δ) where
  compact := (sideTriangle_facts t₀ hδ).1
  convex := (sideTriangle_facts t₀ hδ).2.1
  udiff := (sideTriangle_facts t₀ hδ).2.2.1
  rstar := (sideTriangle_facts t₀ hδ).2.2.2.1
  cplus := charStar_sideTriangle t₀ δ abs_one_le
  cminus := charStar_sideTriangle t₀ δ abs_neg_one_le

/-- Graph node GT-CT-D1 ( clauses `k ≥ 1`): let
`Δ_J = sideTriangle t₀ δ` (`0 < δ`), `k = n + 1 ≥ 1` and `H ∈ C^k(Δ_J)`. Then
(a) `D[H] ∈ C^{k+1}(Δ_J)`;
(b) `∂_ρ²D[H] − ∂_t²D[H] = H` on `Δ_J` (within-`Δ_J` partials);
(c) `D[H] = ∂_ρD[H] = 0` at every `(0,t) ∈ Δ_J`;
(d) `D[H]` is the unique `C²(Δ_J)` solution of `X_ρρ − X_tt = H` with `X = X_ρ = 0` at `ρ = 0`;
(e) `∂_ρ²D[H] = H` on `Γ ∩ Δ_J`. -/
theorem gtCtD1_kge1 (t₀ : ℝ) {δ : ℝ} (hδ : 0 < δ) (n : ℕ) {H : ℝ × ℝ → ℝ}
    (hH : ContDiffOn ℝ (n + 1 : ℕ) H (sideTriangle t₀ δ)) :
    ContDiffOn ℝ (n + 1 + 1 : ℕ) (sideD H) (sideTriangle t₀ δ) ∧
    (∀ p ∈ sideTriangle t₀ δ,
      partialU (sideTriangle t₀ δ) (partialU (sideTriangle t₀ δ) (sideD H)) p -
        partialV (sideTriangle t₀ δ) (partialV (sideTriangle t₀ δ) (sideD H)) p = H p) ∧
    (∀ t : ℝ, ((0 : ℝ), t) ∈ sideTriangle t₀ δ →
      sideD H (0, t) = 0 ∧ partialU (sideTriangle t₀ δ) (sideD H) (0, t) = 0) ∧
    (∀ X : ℝ × ℝ → ℝ, ContDiffOn ℝ 2 X (sideTriangle t₀ δ) →
      (∀ p ∈ sideTriangle t₀ δ,
        partialU (sideTriangle t₀ δ) (partialU (sideTriangle t₀ δ) X) p -
          partialV (sideTriangle t₀ δ) (partialV (sideTriangle t₀ δ) X) p = H p) →
      (∀ t : ℝ, ((0 : ℝ), t) ∈ sideTriangle t₀ δ →
        X (0, t) = 0 ∧ partialU (sideTriangle t₀ δ) X (0, t) = 0) →
      EqOn X (sideD H) (sideTriangle t₀ δ)) ∧
    (∀ t : ℝ, ((0 : ℝ), t) ∈ sideTriangle t₀ δ →
      partialU (sideTriangle t₀ δ) (partialU (sideTriangle t₀ δ) (sideD H)) (0, t) = H (0, t)) := by
  set Δ := sideTriangle t₀ δ with hΔ
  have hDD := d1Dom_sideTriangle t₀ hδ
  have hH1 : ContDiffOn ℝ 1 H Δ := hH.of_le (by exact_mod_cast Nat.le_add_left 1 n)
  have heq : EqOn (sideD H) (solW H) Δ := fun p hp => sideD_eq_solW hH.continuousOn hp
  have hU : EqOn (partialU Δ (sideD H)) (partialU Δ (solW H)) Δ := partialU_congr heq
  have hV : EqOn (partialV Δ (sideD H)) (partialV Δ (solW H)) Δ := partialV_congr heq
  have hUU : EqOn (partialU Δ (partialU Δ (sideD H))) (partialU Δ (partialU Δ (solW H))) Δ :=
    partialU_congr hU
  have hVV : EqOn (partialV Δ (partialV Δ (sideD H))) (partialV Δ (partialV Δ (solW H))) Δ :=
    partialV_congr hV
  have hC : ContDiffOn ℝ (n + 1 + 1 : ℕ) (sideD H) Δ :=
    (contDiffOn_solW hDD n hH).congr fun p hp => heq hp
  have hwave : ∀ p ∈ Δ, partialU Δ (partialU Δ (sideD H)) p -
      partialV Δ (partialV Δ (sideD H)) p = H p := fun p hp => by
    rw [hUU hp, hVV hp]; exact solW_wave hDD hH1 hp
  have hdata : ∀ t : ℝ, ((0 : ℝ), t) ∈ Δ → sideD H (0, t) = 0 ∧ partialU Δ (sideD H) (0, t) = 0 :=
    fun t ht => ⟨by rw [heq ht]; exact solW_zero H t,
      by rw [hU ht]; exact partialU_solW_zero hDD hH1 ht⟩
  refine ⟨hC, hwave, hdata, ?_, ?_⟩
  · intro X hX hXeq hX0
    exact gtCtD1_uniqueness hδ hX (hC.of_le (by exact_mod_cast (by omega : 2 ≤ n + 1 + 1)))
      hXeq hwave hX0 hdata
  · intro t ht
    rw [hUU ht]; exact solW_gamma hDD hH1 ht

end Loc4b
end CriticalCollapse
