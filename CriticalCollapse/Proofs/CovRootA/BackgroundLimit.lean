module

public import CriticalCollapse.Proofs.CovRootA.Exterior
public import CriticalCollapse.Proofs.CovRootA.BackgroundCore
public import CriticalCollapse.Proofs.CovRootA.Gauge
public import CriticalCollapse.Section4.HasCurveCData

@[expose] public section

set_option autoImplicit false

namespace CriticalCollapse.CovRootA

open Set Filter Topology B0 B0x287 Elem
open scoped ContDiff

section

variable {n : ℕ} {Λ κ C_I C_E uIn V0 Vflat : ℝ}
    {Ω2 r φ Ωminus rminus φminus ΩC rC φC : ℝ × ℝ → ℝ}
    {dΩC drC dφC : (ℝ × ℝ) → ((ℝ × ℝ) →L[ℝ] ℝ)}
    (huIn : uIn < 0) (hVflat : Vflat ∈ Ioo 0 V0)
    (hCOVBGPOS : ∀ u ∈ Ico uIn 0, 0 < r (u, Vflat))

variable (hB0BG :
      let Ωp : ℝ × ℝ → ℝ := paperLapse n Ω2
      let rp : ℝ × ℝ → ℝ := fun p => r (toUV n p)
      let φp : ℝ × ℝ → ℝ := fun p => φ (toUV n p)

      (IsDoubleNullSolution 3 Λ (b0P n uIn V0) Ω2 r φ ∧
      (∀ k : ℕ,
        ContDiffOn ℝ k Ωp (b0D uIn) ∧
        ContDiffOn ℝ k rp (b0D uIn) ∧
        ContDiffOn ℝ k φp (b0D uIn)) ∧
      ∀ u ∈ Ico uIn 0,
        r (u, b0VGamma n u) = 0 ∧
        hawkingMass Λ (b0P n uIn V0) Ω2 r (u, b0VGamma n u) = 0 ∧
        φ (u, b0VGamma n u) = -b0c n * Real.log (-u) ∧
        partialV (b0P n uIn V0) r (u, b0VGamma n u) /
          (2 * (n : ℝ) * |b0VGamma n u| ^ (2 * (n : ℝ) - 1)) = 1 / 2) ∧
      (∀ p ∈ b0D uIn,
      partialV (b0D uIn) rp p = 1 / 2 + (|Λ| / 2) *
        ∫ u' in p.1..p.2, Ωp (u', p.2) * rp (u', p.2) ∧
      1 / 2 ≤ partialV (b0D uIn) rp p ∧ (p.2 - p.1) / 2 ≤ rp p) ∧
      (∀ p ∈ regionExt uIn V0,
      κ / 4 * |p.1| ^ (b0c n ^ 2 + 2) ≤ partialV (regionExt uIn V0) r p ∧
      0 < κ / 4 * |p.1| ^ (b0c n ^ 2 + 2)) ∧
      ((∀ p ∈ b0P n uIn V0 \ B0x287.gammaP n uIn, 0 < r p) ∧
      ∀ p ∈ regionExt uIn V0,
        r (p.1, 0) ≤ r p ∧ |p.1| / 2 ≤ r (p.1, 0) ∧ 0 < |p.1| / 2) ∧
      (let F : ℝ → ℝ := gaugeF uIn r
      let Vin : ℝ := b0VGamma n uIn
      let R : ℝ := r (uIn, V0)
      let data : ℝ → ℝ := fun ρ => φ (uIn, Function.invFunOn F (Icc Vin V0) (2 * ρ))
      ContDiffOn ℝ 3 data (Icc 0 R) ∧
      derivWithin data (Icc 0 R) 0 = b0c n / |uIn|) ∧
      (let D : Set (ℝ × ℝ) := toUV n '' B0.regionII n Λ uIn
      let uC : ℝ → ℝ := fun V => uCurve (b0c n) Λ (b0vOfV n V)
      let dVa : ℝ × ℝ → ℝ := fun p : ℝ × ℝ =>
        (n : ℝ) * |p.2| ^ (2 * n - 1) + (n : ℝ) * (4 : ℝ) ^ (-2 * b0c n ^ 2 - 1 / 2) *
          (|Λ| / (b0c n ^ 2 + 2)) * |p.2| ^ (2 * (n : ℝ) - 1 - 2 * (n : ℝ) * b0c n ^ 2) *
            |p.1| ^ (b0c n ^ 2 + 2)
      (∀ k : ℕ, 2 ≤ k → IsDoubleNullSolution k Λ D Ω2 r φ) ∧
      (∀ p ∈ toUV n '' B0.curveC n Λ uIn,
        Ω2 p = ΩC p ∧ r p = rC p ∧ φ p = φC p ∧
        fderivWithin ℝ Ω2 D p = dΩC p ∧ fderivWithin ℝ r D p = drC p ∧
        fderivWithin ℝ φ D p = dφC p) ∧
      (∀ j : ℕ, 1 ≤ j → j ≤ 3 →
        Reg41Ext D (coneC0minus uIn) (reg41PureVWord D j φ) ∧
        Reg41Ext D (coneC0minus uIn) (reg41PureVWord D j (fun p => Real.log (Ω2 p)))) ∧
      ∀ p ∈ D,
      C_I⁻¹ * |p.1| ≤ r p ∧ r p ≤ C_I * |p.1| ∧
      C_I⁻¹ * (|p.1| ^ (b0c n ^ 2 + 2) + |p.2| ^ (2 * n - 1)) ≤ partialV D r p ∧
      partialV D r p ≤ C_I * (|p.1| ^ (b0c n ^ 2 + 2) + |p.2| ^ (2 * n - 1)) ∧
      C_I⁻¹ * |p.1| ^ (b0c n ^ 2) ≤ Ω2 p ∧ Ω2 p ≤ C_I * |p.1| ^ (b0c n ^ 2) ∧
      |partialU D φ p - b0c n / (|p.1|)| ≤ C_I * |p.1| ^ (1 - b0alpha n) ∧
      |partialV D φ p| ≤ C_I * (|p.2| ^ (n - 1) * |p.1| ^ (-(1 / 2 : ℝ)) +
        |p.1| ^ (b0c n ^ 2 + 1)) ∧
      |partialU D (partialV D φ) p| ≤
        C_I * (|p.2| ^ (n - 1) * |p.1| ^ (-(3 / 2 : ℝ)) + |p.1| ^ (b0c n ^ 2)) ∧
      |partialU D (fun q => Real.log (Ω2 q)) p| ≤ C_I * |p.1|⁻¹ ∧
      |partialV D (fun q => Real.log (Ω2 q)) p| ≤ C_I *
        (|p.1| ^ (b0c n ^ 2 + 1) + |p.2| ^ (n - 1) * |uC p.2| ^ (-(1 / 2 : ℝ))) ∧
      |(partialV D)^[2] r p| ≤ C_I * (|p.1| ^ (2 * b0c n ^ 2 + 3) +
        |p.1| ^ (b0c n ^ 2 + 2) * |p.2| ^ (n - 1) * |uC p.2| ^ (-(1 / 2 : ℝ)) +
        |p.2| ^ (2 * n - 2)) ∧
      |Real.sqrt (r p) * (partialV D)^[2] φ p| ≤
        C_I * (|p.2| ^ (n - 2) + |p.1| ^ (2 * b0c n ^ 2 + 5 / 2)) ∧
      |partialV D (partialU D (partialV D φ)) p| ≤
        C_I * (|p.1| ^ (-(3 / 2 : ℝ)) * |p.2| ^ (n - 2) +
          |p.1| ^ (2 * b0c n ^ 2 + 1)) ∧
      |partialU D (partialV D (fun q => Real.log (Ω2 q))) p| ≤
        C_I * (|p.1| ^ (b0c n ^ 2) + |p.2| ^ (n - 1) * |p.1| ^ (-(3 / 2 : ℝ))) ∧
      |(partialV D)^[2] (fun q => Real.log (Ω2 q)) p| ≤ C_I *
        (|p.1| ^ (2 * b0c n ^ 2 + 2) + |p.2| ^ (n - 2) * |uC p.2| ^ (-(1 / 2 : ℝ))) ∧
      |partialV D (partialU D (partialV D r)) p| ≤ C_I *
        (|p.1| ^ (2 * b0c n ^ 2 + 2) + |p.2| ^ (n - 1) *
          |uC p.2| ^ (-(1 / 2 : ℝ)) * |p.1| ^ (b0c n ^ 2 + 1)) ∧
      |(partialV D)^[3] r p| ≤ C_I * (|p.1| ^ (3 * b0c n ^ 2 + 4) +
        |p.1| ^ (b0c n ^ 2 + 2) * |p.2| ^ (n - 2) * |uC p.2| ^ (-(1 / 2 : ℝ)) +
        |p.2| ^ (2 * n - 3)) ∧
      |Real.sqrt (r p) * (partialV D)^[3] φ p| ≤ C_I *
        (|p.1| ^ (3 * b0c n ^ 2 + 7 / 2) + |p.2| ^ (n - 3) +
          |p.2| ^ (n - 2) * |uC p.2| ^ (-(1 / 2 : ℝ)) * |p.1| ^ (b0c n ^ 2 + 3 / 2)) ∧
      |(partialV D)^[3] (fun q => Real.log (Ω2 q)) p| ≤ C_I *
        (|p.1| ^ (3 * b0c n ^ 2 + 3) + |p.2| ^ (n - 2) * |uC p.2| ^ (-(1 / 2 : ℝ)) +
          |p.2| ^ (n - 3) * |p.1| ^ (-(1 / 2 : ℝ))) ∧
      |(partialV D)^[4] r p| ≤ C_I * (|p.1| ^ (4 * b0c n ^ 2 + 5) +
        |p.1| ^ (b0c n ^ 2 + 2) * |p.2| ^ (n - 2) * |uC p.2| ^ (-(1 / 2 : ℝ)) +
        |p.2| ^ (n - 3)) ∧
      |r p + p.1 / 2| ≤ C_I * |p.1| ^ (b0c n ^ 2 + 2) ∧
      |partialU D r p + 1 / 2| ≤ C_I * |p.1| ^ (2 : ℕ) ∧
      |partialV D r p - dVa p| ≤ C_I * |dVa p| * |p.1| ^ (2 - b0alpha n)) ∧
      (IsDoubleNullSolution 3 Λ (regionExt uIn V0) Ω2 r φ ∧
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
            C_E * |p.1| ^ ((j : ℝ) * (b0c n ^ 2 + 1) - 1))))

variable (hB0IN51 :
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
            C_E * |p.1| ^ ((j : ℝ) * (b0c n ^ 2 + 1) - 1)))

include huIn hVflat hCOVBGPOS hB0BG hB0IN51 in
/-- Graph node COV-BG-LIM: both quantitative
bounds and collapse, retaining the entire standing B0-BG source hypothesis and
both complete declared predecessor conclusions. The quantitative lower bound is
projected from B0-BG's RPOS clause, not silently identified with COV-BG-POS's
strict positivity conclusion. B0-BG is explicitly a source hypothesis of this node. -/
theorem covBgLim_fromStandingBackground_of_inputs :
    (∀ u ∈ Ico uIn 0,
      |u| / 2 ≤ r (u, Vflat) ∧
        r (u, Vflat) ≤ |u| / 2 + C_E * |u| ^ (b0c n ^ 2 + 2)) ∧
    Tendsto (fun u => r (u, Vflat)) (𝓝[<] 0) (𝓝 0) := by
  obtain ⟨_, _, _, hRPOS, _, _, _⟩ := hB0BG
  exact covBgLim_of_inputs huIn hVflat hRPOS hB0IN51

end

end CriticalCollapse.CovRootA
