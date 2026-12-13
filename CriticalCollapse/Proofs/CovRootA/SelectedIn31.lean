module

public import CriticalCollapse.Proofs.CovRootA.RegionIInterior
public import CriticalCollapse.Proofs.CovRootA.Restriction

@[expose] public section

set_option autoImplicit false

namespace CriticalCollapse.CovRootA

open Set Filter Topology B0 B0x287 Elem Ria279 Riasm275
open scoped ContDiff

/-- Graph node COV-RESTRICT-BG(a): recover the
complete selected B0-IN31 conclusion from the full selected Region I parent.
Smoothness follows from the all-orders solution clause; the landed centre-gauge
lemma supplies the centre jets, with no second existential solution chosen. -/
theorem covRestrictBg_in31_fromSelected {n : ℕ} (hn : 4 ≤ n)
    {Λ C uIn : ℝ} {Ω2 r φ : ℝ × ℝ → ℝ}
    (hΛ : Λ < 0) (huIn : uIn < 0)
    (hP1 : b0K n Λ * |uIn| ^ (b0c n ^ 2 + 1) < 1)
    (hSelectedRegionI :
      let R := B0.regionI n Λ uIn
      let α := alphaC (b0c n)
      let e₁ := 1 + α / (2 * (b0c n) ^ 2) - α
      let φt : ℝ × ℝ → ℝ := fun q => φ q - garfinklePhi (b0c n) q
      let γ : ℝ × ℝ → ℝ := fun q => Ω2 q / partialV R r q
      let γG := garfinkleGamma (b0c n)
      let lΩ : ℝ × ℝ → ℝ := fun q => Real.log (Ω2 q)
      let lΩG : ℝ × ℝ → ℝ := fun q => Real.log (garfinkleOmega2 (b0c n) q)
      (∀ k : ℕ, 2 ≤ k → IsDoubleNullSolution k Λ R Ω2 r φ) ∧
      HasCenterData R (phiCenterLog (b0c n)) Ω2 r φ ∧
      (∀ p ∈ R,
        -- `prelim est I`
        |γ p - γG p| ≤ C * (|p.1| ^ ((2 - α) / 2) * |γG p|) ∧
        C⁻¹ * |γG p| ≤ |γ p| ∧ |γ p| ≤ C * |γG p| ∧
        |r p - garfinkleR p| ≤ C * (|p.1| ^ ((2 - α) / 2) * |p.2 - p.1|) ∧
        C⁻¹ * (|p.1| - |p.2|) ≤ r p ∧ r p ≤ C * (|p.1| - |p.2|) ∧
        -- `improved bound for dv r I`
        |partialV R r p - partialV R garfinkleR p| ≤ C * (r p ^ 2 * |p.1 / p.2| ^ ((b0c n) ^ 2)) ∧
        |partialV R r p - partialV R garfinkleR p| ≤ C * |p.1| ^ (2 - α) ∧
        -- `bound for du r I`, `bound for r I`
        |partialU R r p - partialU R garfinkleR p| ≤
          C * min (r p ^ 2 * |p.1 / p.2| ^ ((b0c n) ^ 2)) (r p * |p.1|) ∧
        |r p - garfinkleR p| ≤ C * min (r p ^ 3 * |p.1 / p.2| ^ ((b0c n) ^ 2)) (r p ^ 2 * |p.1|) ∧
        -- `energy estimate phi I`
        (∫ v' in p.1..p.2, partialV R φt (p.1, v') ^ 2) +
            (∫ u' in p.1..p.2, partialU R φt (u', p.2) ^ 2) ≤
          C * (r p * |p.1| ^ (2 - α + α * ((1 - (b0c n) ^ 2) / (b0c n) ^ 2))) ∧
        -- `estimates for gamma I`
        |Real.log (γ p) - Real.log (γG p)| ≤ C * |p.1| ^ (2 - α) ∧
        C⁻¹ * |p.1 / p.2| ^ ((b0c n) ^ 2) ≤ Ω2 p ∧ Ω2 p ≤ C * |p.1 / p.2| ^ ((b0c n) ^ 2) ∧
        C⁻¹ * |p.1 / p.2| ^ ((b0c n) ^ 2) ≤ γ p ∧ γ p ≤ C * |p.1 / p.2| ^ ((b0c n) ^ 2) ∧
        -- `C0 phi I`
        |φt p| ≤ C * (r p * |p.1| ^ e₁) ∧
        -- `C1 phi I`
        |partialU R φt p| ≤ C * |p.1| ^ e₁ ∧
        |partialV R φt p| ≤ C * (|p.1| ^ ((b0c n) ^ 2 + 1) * |p.2| ^ (-(b0c n) ^ 2) + |p.1| ^ e₁) ∧
        -- `C1 v lapse I`, `C1 u lapse I`
        |partialV R lΩ p - partialV R lΩG p| ≤
          C * (|p.1| ^ (3 / 2 + α / (2 * (b0c n) ^ 2) - α) / |p.2| ^ (1 / 2 : ℝ)) ∧
        |partialU R lΩ p - partialU R lΩG p| ≤ C * |p.1| ^ e₁ ∧
        -- L.1147
        |partialV R Ω2 p| ≤ C * (|p.1| ^ ((b0c n) ^ 2) * |p.2| ^ (-(b0c n) ^ 2 - 1)) ∧
        -- `C1 r I`
        |partialU R (partialV R (partialV R r)) p| ≤ C * |p.1 / p.2| ^ ((b0c n) ^ 2 + 1) ∧
        |partialU R (partialU R (partialV R r)) p| ≤ C * |p.1 / p.2| ^ ((b0c n) ^ 2) ∧
        |partialV R (partialV R r) p| ≤ C * (r p * |p.1 / p.2| ^ ((b0c n) ^ 2 + 1)) ∧
        |partialU R (partialU R r) p| ≤ C * |p.1| ∧
        -- `C0 phi I improved r`, `C1 u phi I improved r`
        |φt p| ≤ C * min (r p ^ 3 * |p.1| ^ ((b0c n) ^ 2 - 1 / 2) * |p.2| ^ (-(b0c n) ^ 2 - 1 / 2))
          (r p ^ 2 * |p.1| ^ ((b0c n) ^ 2 - 1 / 2) * |p.2| ^ (-(b0c n) ^ 2 + 1 / 2)) ∧
        |partialU R φt p| ≤ C * min (r p ^ 2 * |p.1| ^ ((b0c n) ^ 2 - 1 / 2) * |p.2| ^ (-(b0c n) ^ 2 - 1 / 2))
          (r p * |p.1| ^ ((b0c n) ^ 2 - 1 / 2) * |p.2| ^ (-(b0c n) ^ 2 + 1 / 2)) ∧
        -- `C1 v phi I improved r`
        |partialV R φt p| ≤ C * (r p ^ 2 * |p.1| ^ ((b0c n) ^ 2 - 1 / 2) * |p.2| ^ (-(b0c n) ^ 2 - 1 / 2)) ∧
        |partialU R (partialV R φt) p| ≤
          C * (r p * |p.1| ^ ((b0c n) ^ 2 - 1 / 2) * |p.2| ^ (-(b0c n) ^ 2 - 1 / 2)) ∧
        -- `C1 lapse I improved r`
        |partialV R lΩ p - partialV R lΩG p| ≤
          C * (r p * |p.1| ^ ((b0c n) ^ 2 + 1 / 2) * |p.2| ^ (-(b0c n) ^ 2 - 1 / 2)) ∧
        |Ω2 p - garfinkleOmega2 (b0c n) p| ≤
          C * (r p * |p.1| ^ (2 * (b0c n) ^ 2 + 1 / 2) * |p.2| ^ (-2 * (b0c n) ^ 2 + 1 / 2)) ∧
        -- `C2 phi I`
        |partialV R (partialV R φt) p| ≤ C * (r p * |p.1| ^ ((b0c n) ^ 2) * |p.2| ^ (-(b0c n) ^ 2 - 1)) ∧
        |partialU R (partialV R (partialV R φt)) p| ≤
          C * (|p.1| ^ ((b0c n) ^ 2) * |p.2| ^ (-(b0c n) ^ 2 - 1)) ∧
        -- `C1 u C2 v lapse I`
        |partialU R (partialV R (partialV R lΩ)) p - partialU R (partialV R (partialV R lΩG)) p| ≤
          C * (|p.1| ^ ((b0c n) ^ 2) * |p.2| ^ (-(b0c n) ^ 2 - 1)) ∧
        -- `C2v lapse I`
        |partialV R (partialV R lΩ) p - partialV R (partialV R lΩG) p + Λ / 2| ≤
          C * |p.1 / p.2| ^ ((b0c n) ^ 2 + 1) ∧
        |partialV R (partialV R Ω2) p - partialV R (partialV R (garfinkleOmega2 (b0c n))) p| ≤
          C * |p.1 / p.2| ^ (2 * (b0c n) ^ 2 + 3 / 2) ∧
        -- `C3 r I`
        |partialV R (partialV R (partialV R r)) p| ≤
          C * (|p.1| ^ ((b0c n) ^ 2 + 2) * |p.2| ^ (-(b0c n) ^ 2 - 2)) ∧
        -- `C3 phi I`
        (p.1 < p.2 →
          |partialU R (partialV R (partialV R (partialV R
              (fun q => Real.sqrt (r q) * φt q)))) p| ≤
            C * (r p ^ (-(1 / 2) : ℝ) * |p.1| ^ ((b0c n) ^ 2 + 1) * |p.2| ^ (-(b0c n) ^ 2 - 2))) ∧
        |partialV R (partialV R (partialV R φt)) p| ≤
          C * (|p.1| ^ ((b0c n) ^ 2 + 1) * |p.2| ^ (-(b0c n) ^ 2 - 2)) ∧
        -- `C3 lapse I`
        |partialV R (partialV R (partialV R lΩ)) p - partialV R (partialV R (partialV R lΩG)) p| ≤
          C * (|p.1| ^ ((b0c n) ^ 2 + 1) * |p.2| ^ (-(b0c n) ^ 2 - 2))) ∧
      Tendsto (fun u : ℝ => |φ (u, u)|) (𝓝[<] 0) atTop) :

      (∀ k : ℕ, 2 ≤ k → IsDoubleNullSolution k Λ (B0.regionI n Λ uIn) Ω2 r φ) ∧
      ContDiffOn ℝ ∞ Ω2 (B0.regionI n Λ uIn) ∧
      ContDiffOn ℝ ∞ r (B0.regionI n Λ uIn) ∧
      ContDiffOn ℝ ∞ φ (B0.regionI n Λ uIn) ∧
      HasCenterData (B0.regionI n Λ uIn) (phiCenterLog (b0c n)) Ω2 r φ ∧
      (∀ t ∈ Ico uIn 0, (t,t) ∈ B0.regionI n Λ uIn) ∧
      ∀ p ∈ B0.regionI n Λ uIn, p.1 = p.2 →
        partialU (B0.regionI n Λ uIn) r p = -(1 / 2) ∧
        hawkingMass Λ (B0.regionI n Λ uIn) Ω2 r p = 0 := by
  have hs := hSelectedRegionI.1
  have hd := hSelectedRegionI.2.1
  have heq : B0.regionI n Λ uIn = Ri211.regionK (b0c n ^ 2) (b0K n Λ) uIn := by
    rw [B0in286.b0RegionI_eq_regionI hn, Ria279.regionI_eq_regionK
      (by have hc := b0Par_c_pos n hn; positivity)]
    rfl
  refine ⟨hs, ?_, ?_, ?_, hd, ?_, ?_⟩
  · apply contDiffOn_infty.mpr
    intro k
    exact (hs (max k 2) (le_max_right _ _)).2.2.1.of_le (by exact_mod_cast le_max_left k 2)
  · apply contDiffOn_infty.mpr
    intro k
    exact (hs (max k 2) (le_max_right _ _)).2.2.2.1.of_le
      (by exact_mod_cast (le_max_left k 2).trans (Nat.le_succ (max k 2)))
  · apply contDiffOn_infty.mpr
    intro k
    exact (hs (max k 2) (le_max_right _ _)).2.2.2.2.1.of_le (by exact_mod_cast le_max_left k 2)
  · intro t ht
    rw [heq]
    exact riaSg_diagonal_mem (sq_nonneg _) (b0K_pos n hΛ) huIn hP1 ht
  · have hs2 := hs 2 le_rfl
    rw [heq] at hs2 hd ⊢
    exact B0in286.b0In31_centerGauge (sq_nonneg _) (b0K_pos n hΛ) huIn hP1 hs2 hd

end CriticalCollapse.CovRootA
