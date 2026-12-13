module

public import CriticalCollapse.Proofs.CovRootA.CanonicalCutoffs
public import CriticalCollapse.Proofs.CovRootA.ExteriorHyp51
public import CriticalCollapse.Proofs.CovRootA.DerivedFromSolution

@[expose] public section
set_option autoImplicit false
namespace CriticalCollapse.CovRootA
open Set B0 B0x287 Elem
open scoped ContDiff
section

variable {n : ℕ} {Λ κ C_I C_E uIn u1 V0 : ℝ}
    {Ω2 r φ Ωminus rminus φminus ΩC rC φC : ℝ × ℝ → ℝ}
    {dΩC drC dφC : (ℝ × ℝ) → ((ℝ × ℝ) →L[ℝ] ℝ)}
    (hu1 : u1 ∈ Ico uIn 0) (hV0 : 0 < V0)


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

include hu1 hV0 hB0BG in
/-- Graph node COV-RESTRICT-DERIVED: all eight
clauses on the same restricted background, using the original choice C_H=C_E.
The complete standing B0-BG supplies the cone estimates internally. REG41,
JET and CLASS(a1) follow from SOL; no selected Region II premise remains. -/
theorem covRestrictDerived_fromStandingBackground_of_inputs (hn : 4 ≤ n)
    (hΛ : Λ < 0) (hP1 : b0K n Λ * |uIn| ^ (b0c n ^ 2 + 1) < 1) :
    ((Reg41WordExtensions (toUV n '' regionII n Λ u1) (coneC0minus u1) 3 φ ∧
      Reg41WordExtensions (toUV n '' regionII n Λ u1) (coneC0minus u1) 3
        (fun p => Real.log (Ω2 p)) ∧
      Reg41WordExtensions (toUV n '' regionII n Λ u1) (coneC0minus u1) 4 r) ∧
      (      ∃ Ω2' r' φ' : ℝ × ℝ → ℝ,
      EqOn Ω2' Ω2 (toUV n '' regionII n Λ u1) ∧ EqOn r' r (toUV n '' regionII n Λ u1) ∧
      EqOn φ' φ (toUV n '' regionII n Λ u1) ∧
      ContinuousOn Ω2' (toUV n '' regionII n Λ u1 ∪ coneC0minus u1) ∧
      ContinuousOn r' (toUV n '' regionII n Λ u1 ∪ coneC0minus u1) ∧
      ContinuousOn φ' (toUV n '' regionII n Λ u1 ∪ coneC0minus u1) ∧
      (∀ p ∈ coneC0minus u1, 0 < Ω2' p) ∧
      ∀ uEnd : ℝ, uEnd < 0 → ∀ V1 ∈ Ioo (b0VC n Λ uEnd) 0,
        ContDiffOn ℝ 3 φ' (Icc u1 uEnd ×ˢ Icc V1 0) ∧
        ContDiffOn ℝ 3 (fun p => Real.log (Ω2' p)) (Icc u1 uEnd ×ˢ Icc V1 0) ∧
        ContDiffOn ℝ 4 r' (Icc u1 uEnd ×ˢ Icc V1 0) ∧
        ContDiffOn ℝ 3 Ω2' (Icc u1 uEnd ×ˢ Icc V1 0))) ∧
    (let D := toUV n '' regionII n Λ u1 ∪ coneC0minus u1
      let I := Ico u1 0
      ∀ u ∈ I,
      C_E⁻¹ * |Real.log (-u)| ≤ |φ (u, 0)| ∧
      |φ (u, 0)| ≤ C_E * |Real.log (-u)| ∧
      C_E⁻¹ * |u|⁻¹ ≤ |partialU D φ (u, 0)| ∧
      |partialU D φ (u, 0)| ≤ C_E * |u|⁻¹ ∧
      (∀ j : ℕ, 1 ≤ j → j ≤ 3 →
        |(partialV D)^[j] φ (u, 0)| ≤ C_E * |u| ^ ((j : ℝ) * (b0c n ^ 2 + 1))) ∧
      (∀ j : ℕ, 1 ≤ j → j ≤ 3 →
        DifferentiableWithinAt ℝ (fun t => (partialV D)^[j] φ (t, 0)) I u ∧
        |derivWithin (fun t => (partialV D)^[j] φ (t, 0)) I u| ≤
          C_E * |u| ^ ((j : ℝ) * (b0c n ^ 2 + 1) - 1)) ∧
      |r (u, 0) + u / 2| ≤ C_E * |u| ^ (b0c n ^ 2 + 2) ∧
      |partialU D r (u, 0) + 1 / 2| ≤ C_E * |u| ^ (b0c n ^ 2 + 1) ∧
      |partialV D r (u, 0) - κ / 2 * |u| ^ (b0c n ^ 2 + 2)| ≤
        C_E * |u| ^ (b0c n ^ 2 + 2) * |u| ^ (2 - b0alpha n) ∧
      (∀ i : ℕ, i ≤ 4 →
        |(partialV D)^[i] r (u, 0)| ≤ C_E * |u| ^ ((i : ℝ) * (b0c n ^ 2 + 1) + 1)) ∧
      |partialU D r (u, 0)| ≤ C_E ∧
      (∀ i : ℕ, 1 ≤ i → i ≤ 4 →
        DifferentiableWithinAt ℝ (fun t => (partialV D)^[i] r (t, 0)) I u ∧
        |derivWithin (fun t => (partialV D)^[i] r (t, 0)) I u| ≤
          C_E * |u| ^ ((i : ℝ) * (b0c n ^ 2 + 1))) ∧
      C_E⁻¹ * |u| ^ (b0c n ^ 2) ≤ Ω2 (u, 0) ∧
      Ω2 (u, 0) ≤ C_E * |u| ^ (b0c n ^ 2) ∧
      |partialU D Ω2 (u, 0)| ≤ C_E * |u| ^ (b0c n ^ 2 - 1) ∧
      (∀ j : ℕ, 1 ≤ j → j ≤ 3 →
        |(partialV D)^[j] (fun p => Real.log (Ω2 p)) (u, 0)| ≤
          C_E * |u| ^ ((j : ℝ) * (b0c n ^ 2 + 1))) ∧
      (∀ j : ℕ, 1 ≤ j → j ≤ 3 →
        DifferentiableWithinAt ℝ
          (fun t => (partialV D)^[j] (fun p => Real.log (Ω2 p)) (t, 0)) I u ∧
        |derivWithin (fun t => (partialV D)^[j] (fun p => Real.log (Ω2 p)) (t, 0)) I u| ≤
          C_E * |u| ^ ((j : ℝ) * (b0c n ^ 2 + 1) - 1))) ∧
    (∀ u ∈ Ico u1 0,
      Ω2 (u, 0) = Ω2 (u, 0) ∧ r (u, 0) = r (u, 0) ∧
      φ (u, 0) = φ (u, 0) ∧
      (∀ j : ℕ, 1 ≤ j → j ≤ 3 →
        (partialV (regionExt u1 V0))^[j] φ (u, 0) =
          (partialV (toUV n '' regionII n Λ u1 ∪ coneC0minus u1))^[j] φ (u, 0) ∧
        (partialV (regionExt u1 V0))^[j] (fun p => Real.log (Ω2 p)) (u, 0) =
          (partialV (toUV n '' regionII n Λ u1 ∪ coneC0minus u1))^[j]
            (fun p => Real.log (Ω2 p)) (u, 0)) ∧
      ∀ i : ℕ, 1 ≤ i → i ≤ 4 →
        (partialV (regionExt u1 V0))^[i] r (u, 0) =
          (partialV (toUV n '' regionII n Λ u1 ∪ coneC0minus u1))^[i] r (u, 0)) ∧
    (IsDoubleNullSolution 3 Λ (b0P n u1 V0) Ω2 r φ ∧
      (∀ k : ℕ,
        ContDiffOn ℝ k (paperLapse n Ω2) (b0D u1) ∧
        ContDiffOn ℝ k (fun p => r (toUV n p)) (b0D u1) ∧
        ContDiffOn ℝ k (fun p => φ (toUV n p)) (b0D u1)) ∧
      ∀ u ∈ Ico u1 0,
        r (u, b0VGamma n u) = 0 ∧
        hawkingMass Λ (b0P n u1 V0) Ω2 r (u, b0VGamma n u) = 0 ∧
        φ (u, b0VGamma n u) = -b0c n * Real.log (-u) ∧
        partialV (b0P n u1 V0) r (u, b0VGamma n u) /
          (2 * (n : ℝ) * |b0VGamma n u| ^ (2 * (n : ℝ) - 1)) = 1 / 2) ∧
    (∀ p ∈ b0D u1,
      partialV (b0D u1) (fun p => r (toUV n p)) p = 1 / 2 + (|Λ| / 2) *
        ∫ u' in p.1..p.2, (paperLapse n Ω2) (u', p.2) * (fun p => r (toUV n p)) (u', p.2) ∧
      1 / 2 ≤ partialV (b0D u1) (fun p => r (toUV n p)) p ∧ (p.2 - p.1) / 2 ≤ (fun p => r (toUV n p)) p) ∧
    (∀ p ∈ regionExt u1 V0,
      κ / 4 * |p.1| ^ (b0c n ^ 2 + 2) ≤ partialV (regionExt u1 V0) r p ∧
      0 < κ / 4 * |p.1| ^ (b0c n ^ 2 + 2)) ∧
    ((∀ p ∈ b0P n u1 V0 \ B0x287.gammaP n u1, 0 < r p) ∧
      ∀ p ∈ regionExt u1 V0,
        r (p.1, 0) ≤ r p ∧ |p.1| / 2 ≤ r (p.1, 0) ∧ 0 < |p.1| / 2) ∧
    (ContDiffOn ℝ ∞ (paperLapse n Ω2) (b0D u1) ∧
      ContDiffOn ℝ ∞ (fun p => r (toUV n p)) (b0D u1) ∧ ContDiffOn ℝ ∞ (fun p => φ (toUV n p)) (b0D u1)) := by
  have huIn : uIn < 0 := hu1.1.trans_lt hu1.2
  have hsmall : |uIn| < b0K n Λ ^ (-(1 / (b0c n ^ 2 + 1))) := by
    have hK := b0K_pos n hΛ
    have hw : 0 < b0c n ^ 2 + 1 := by positivity
    have h1 : |uIn| ^ (b0c n ^ 2 + 1) < (b0K n Λ)⁻¹ := by
      rw [← one_div, lt_div_iff₀ hK]
      simpa only [mul_comm] using hP1
    have h2 : b0K n Λ ^ (-(1 / (b0c n ^ 2 + 1))) =
        ((b0K n Λ)⁻¹) ^ ((b0c n ^ 2 + 1)⁻¹) := by
      rw [one_div, Real.rpow_neg hK.le, Real.inv_rpow hK.le]
    rw [h2]
    exact (Real.lt_rpow_inv_iff_of_pos (abs_nonneg uIn)
      (inv_nonneg.mpr hK.le) hw).2 h1
  have hHYP := covHyp51_fromStandingExterior_of_inputs huIn hV0 hB0BG hn hΛ hP1
  exact covRestrictDerived_fromSolution_of_inputs hn hΛ hu1 hV0 hsmall
    hHYP hB0BG.1 hB0BG.2.1 hB0BG.2.2.1 hB0BG.2.2.2.1

end
end CriticalCollapse.CovRootA
