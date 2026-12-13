module

public import CriticalCollapse.Proofs.CovRootA.RadiusComparison
public import CriticalCollapse.Proofs.Ria279.OwnerSeven

@[expose] public section

set_option autoImplicit false

namespace CriticalCollapse.CovRootA

open Set Filter Topology B0 Elem B0x287

/-- Graph node COV-RESTRICT-BG(e) (arXiv v1 L.1118-1126,
L.2351-2358): restrict the cited Region I interior estimates from the complete
selected Proposition 3.1 conclusion. Every source clause remains in the input.
The middle radius comparison is proved, with a fixed explicit source coefficient,
rather than appended to the predecessor conclusion. -/
theorem covRestrictBg_regionIInterior_of_selected {n : ℕ} (hn : 4 ≤ n)
    {Λ C uIn : ℝ} {Ω2 r φ : ℝ × ℝ → ℝ}
    (hΛ : Λ < 0) (hC : 0 < C) (huIn : uIn < 0)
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
    ∀ u1 ∈ Ico uIn 0,
      let R := B0.regionI n Λ u1
      let γ : ℝ × ℝ → ℝ := fun p => Ω2 p / partialV R r p
      let α := b0alpha n
      ∀ p ∈ R,
        |γ p - garfinkleGamma (b0c n) p| ≤
          C * (|p.1| ^ ((2 - α) / 2) * |garfinkleGamma (b0c n) p|) ∧
        C⁻¹ * |garfinkleGamma (b0c n) p| ≤ |γ p| ∧
        |γ p| ≤ C * |garfinkleGamma (b0c n) p| ∧
        |r p - garfinkleR p| ≤ C * (|p.1| ^ ((2 - α) / 2) * |p.2 - p.1|) ∧
        C⁻¹ * (|p.1| - |p.2|) ≤ r p ∧ r p ≤ C * (|p.1| - |p.2|) ∧
        |partialV R r p - partialV R garfinkleR p| ≤
          C * (r p ^ 2 * |p.1 / p.2| ^ (b0c n ^ 2)) ∧
        |partialV R r p - partialV R garfinkleR p| ≤ C * |p.1| ^ (2 - α) ∧
        r p ^ 2 * |p.1 / p.2| ^ (b0c n ^ 2) ≤
          (C ^ 2 * b0K n Λ ^ (-(b0c n ^ 2))) * |p.1| ^ (2 - α) := by
  obtain ⟨hs, hdata, hest, _⟩ := hSelectedRegionI
  have hOriginalRadius : ∀ p ∈ B0.regionI n Λ uIn, 0 ≤ r p ∧ r p ≤ C * |p.1| := by
    intro p hp
    refine ⟨(hdata.1 p hp).1, (hest p hp).2.2.2.2.2.1.trans ?_⟩
    exact mul_le_mul_of_nonneg_left (by linarith only [abs_nonneg p.2]) hC.le
  have hMiddle := covRestrictBg_radiusComparison hΛ hOriginalRadius
  have hG : ContDiff ℝ 1 garfinkleR := by unfold garfinkleR; fun_prop
  have hr : ContDiffOn ℝ 1 r (B0.regionI n Λ uIn) :=
    (hs 2 le_rfl).2.2.2.1.of_le (by norm_num)
  intro u1 hu1 R γ α p hp
  have hsub : R ⊆ B0.regionI n Λ uIn := fun p hp => ⟨hu1.1.trans hp.1, hp.2⟩
  have habs : |u1| ≤ |uIn| := by
    rw [abs_of_neg hu1.2, abs_of_neg huIn]
    linarith only [hu1.1]
  have hp1 : b0K n Λ * |u1| ^ (b0c n ^ 2 + 1) < 1 :=
    (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (abs_nonneg _) habs (by positivity))
      (b0K_pos n hΛ).le).trans_lt hP1
  have hQ : UniqueDiffOn ℝ R := by
    dsimp only [R]
    rw [B0in286.b0RegionI_eq_regionI hn,
      Ria279.regionI_eq_regionK (sq_pos_of_pos (b0Par_c_pos n hn))]
    exact Riabc272.riaBc_region_uniqueDiff (sq_nonneg _) (b0K_pos n hΛ) hu1.2 hp1
  have hv := Model2.partialV_subset hsub hQ hp
    (hr.differentiableOn (by norm_num) p (hsub hp))
  have hvg := Model2.partialV_subset hsub hQ hp
    (hG.differentiable (by norm_num) p).differentiableWithinAt
  have hm := hMiddle u1 hu1 p hp
  dsimp only [γ, α]
  rw [hv, hvg]
  obtain ⟨h1,h2,h3,h4,h5,h6,h7,h8,_⟩ := hest p (hsub hp)
  exact ⟨h1,h2,h3,h4,h5,h6,h7,h8,hm⟩

end CriticalCollapse.CovRootA
