module

public import CriticalCollapse.Proofs.CovRootA.Exterior

@[expose] public section

namespace CriticalCollapse.CovRootA

open Set Filter Topology B0 B0x287 Elem

/-- Graph node COV-GAP: both endpoint-inclusive
radial gaps, with the complete D6-CUTOFFS predecessor. The U_kappa bound is
the separate source hypothesis of this node, not a replacement for D6. -/
theorem covGap_graph_of_inputs {n : ℕ} (hn : 4 ≤ n) {Λ κ C_E uIn V0 κ1 V6 Vsharp Vflat r0 : ℝ}
    {rhoStar vStar rInCone : ℝ → ℝ}
    {Ω2 r φ Ωminus rminus φminus : ℝ × ℝ → ℝ}
    (hκ : 0 < κ) (hCE : 0 < C_E)
    (hUKappa : |uIn| ≤ min (1 / 2) ((κ / (4 * C_E)) ^ (1 / (2 - b0alpha n))))
    (hD6CUTOFFS :
      κ1 = min (1 : ℝ) (κ / (2 * C_E)) * (4 : ℝ) ^ (-(b0c n ^ 2 + 2)) ∧
      V6 = V0 ∧ Vsharp = min (κ1 * V0 / 2) V6 ∧
      Vsharp = κ1 * V0 / 2 ∧ Vflat = Vsharp / 2 ∧ Vflat ∈ Ioo 0 V0 ∧
      r0 = r (uIn, Vflat) ∧ 0 < r0 ∧
      ∀ u1 ∈ Ico uIn 0,
        rhoStar u1 = r (u1, 0) ∧ vStar u1 = 2 * rhoStar u1 ∧
        rInCone u1 = r (u1, Vflat))
    (hB0IN51 :
      IsDoubleNullSolution 3 Λ (regionExt uIn V0) Ω2 r φ ∧
      EqOn Ω2 Ωminus (coneC0minus uIn) ∧ EqOn r rminus (coneC0minus uIn) ∧
      EqOn φ φminus (coneC0minus uIn) ∧
      ∀ p ∈ regionExt uIn V0,
        C_E⁻¹ * |Real.log (-p.1)| ≤ |φ p| ∧ |φ p| ≤ C_E * |Real.log (-p.1)| ∧
        C_E⁻¹ * |p.1|⁻¹ ≤ |partialU (regionExt uIn V0) φ p| ∧
        |partialU (regionExt uIn V0) φ p| ≤ C_E * |p.1|⁻¹ ∧
        (∀ j : ℕ, 1 ≤ j → j ≤ 3 →
          |((partialV (regionExt uIn V0))^[j] φ) p| ≤
            C_E * |p.1| ^ ((j : ℝ) * (b0c n ^ 2 + 1))) ∧
        (∀ j : ℕ, 1 ≤ j → j ≤ 3 →
          |((partialV (regionExt uIn V0))^[j - 1]
            (partialU (regionExt uIn V0) (partialV (regionExt uIn V0) φ))) p| ≤
              C_E * |p.1| ^ ((j : ℝ) * (b0c n ^ 2 + 1) - 1)) ∧
        |r p + p.1 / 2| ≤ C_E * |p.1| ^ (b0c n ^ 2 + 2) ∧
        |partialU (regionExt uIn V0) r p + 1 / 2| ≤
          C_E * |p.1| ^ (b0c n ^ 2 + 1) ∧
        |partialV (regionExt uIn V0) r p - κ / 2 * |p.1| ^ (b0c n ^ 2 + 2)| ≤
          C_E * |p.1| ^ (b0c n ^ 2 + 2) * |p.1| ^ (2 - b0alpha n) ∧
        (∀ i : ℕ, i ≤ 4 → |((partialV (regionExt uIn V0))^[i] r) p| ≤
          C_E * |p.1| ^ ((i : ℝ) * (b0c n ^ 2 + 1) + 1)) ∧
        |partialU (regionExt uIn V0) r p| ≤ C_E ∧
        (∀ i : ℕ, 1 ≤ i → i ≤ 4 →
          |((partialV (regionExt uIn V0))^[i - 1]
            (partialU (regionExt uIn V0) (partialV (regionExt uIn V0) r))) p| ≤
              C_E * |p.1| ^ ((i : ℝ) * (b0c n ^ 2 + 1))) ∧
        C_E⁻¹ * |p.1| ^ (b0c n ^ 2) ≤ Ω2 p ∧ Ω2 p ≤ C_E * |p.1| ^ (b0c n ^ 2) ∧
        |partialU (regionExt uIn V0) Ω2 p| ≤ C_E * |p.1| ^ (b0c n ^ 2 - 1) ∧
        (∀ j : ℕ, 1 ≤ j → j ≤ 3 →
          |((partialV (regionExt uIn V0))^[j] (fun q => Real.log (Ω2 q))) p| ≤
            C_E * |p.1| ^ ((j : ℝ) * (b0c n ^ 2 + 1))) ∧
        (∀ j : ℕ, 1 ≤ j → j ≤ 3 →
          |((partialV (regionExt uIn V0))^[j - 1]
            (partialU (regionExt uIn V0)
              (partialV (regionExt uIn V0) (fun q => Real.log (Ω2 q))))) p| ≤
            C_E * |p.1| ^ ((j : ℝ) * (b0c n ^ 2 + 1) - 1))) :
    ∀ V' V'' : ℝ, 0 ≤ V' → V' < V'' → V'' ≤ V0 →
      ∀ u ∈ Ico uIn 0,
        κ / 4 * (V'' - V') * |u| ^ (b0c n ^ 2 + 2) ≤ r (u, V'') - r (u, V') ∧
        r (u, V'') - r (u, V') ≤ κ * (V'' - V') * |u| ^ (b0c n ^ 2 + 2) := by
  have hVflat := hD6CUTOFFS.2.2.2.2.2.1
  have hPositiveWidth : 0 < V0 := hVflat.1.trans hVflat.2
  exact covGap_of_inputs hn hκ hCE hUKappa hB0IN51

end CriticalCollapse.CovRootA
