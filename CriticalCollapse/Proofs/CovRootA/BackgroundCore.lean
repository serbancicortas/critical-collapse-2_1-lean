module

public import CriticalCollapse.Proofs.CovRootA.Restriction
public import CriticalCollapse.Proofs.CovRootA.In41Full
public import CriticalCollapse.Proofs.CovRootA.In51Restriction
public import CriticalCollapse.Proofs.CovRootA.Hyp51Restriction
public import CriticalCollapse.Proofs.CovRootA.SolRestriction

@[expose] public section

namespace CriticalCollapse.CovRootA

open Set B0 B0x287 Elem
open scoped ContDiff

/-- Graph node COV-RESTRICT-BG(a)-(d): the first
four complete source clauses restrict simultaneously on the same selected
background, with unchanged C_I, C_E and C_H. SOL supplies the regularity of
the actual selected fields on the closed interior; no extension adapter is an
additional premise. The proof-internal estimates in clause (e) are separate. -/
theorem covRestrictBg_core_of_inputs {n : ℕ} (hn : 4 ≤ n)
    {Λ κ C_I C_E C_H uIn u1 V0 : ℝ}
    {Ω2 r φ Ωminus rminus φminus ΩC rC φC : ℝ × ℝ → ℝ}
    {dΩC drC dφC : (ℝ × ℝ) → ((ℝ × ℝ) →L[ℝ] ℝ)}
    (hΛ : Λ < 0) (hu1 : u1 ∈ Ico uIn 0) (hV0 : 0 < V0)
    (hP1 : b0K n Λ * |uIn| ^ (b0c n ^ 2 + 1) < 1)
    (hB0IN31 :
      (∀ k : ℕ, 2 ≤ k → IsDoubleNullSolution k Λ (B0.regionI n Λ uIn) (paperLapse n Ω2) (fun p => r (toUV n p)) (fun p => φ (toUV n p))) ∧
      ContDiffOn ℝ ∞ (paperLapse n Ω2) (B0.regionI n Λ uIn) ∧
      ContDiffOn ℝ ∞ (fun p => r (toUV n p)) (B0.regionI n Λ uIn) ∧
      ContDiffOn ℝ ∞ (fun p => φ (toUV n p)) (B0.regionI n Λ uIn) ∧
      HasCenterData (B0.regionI n Λ uIn) (phiCenterLog (b0c n)) (paperLapse n Ω2) (fun p => r (toUV n p)) (fun p => φ (toUV n p)) ∧
      (∀ t ∈ Ico uIn 0, (t,t) ∈ B0.regionI n Λ uIn) ∧
      ∀ p ∈ B0.regionI n Λ uIn, p.1 = p.2 →
        partialU (B0.regionI n Λ uIn) (fun p => r (toUV n p)) p = -(1 / 2) ∧
        hawkingMass Λ (B0.regionI n Λ uIn) (paperLapse n Ω2) (fun p => r (toUV n p)) p = 0)
    (hB0IN41 :
      let D := toUV n '' regionII n Λ uIn
      let uC := fun V => uCurve (b0c n) Λ (b0vOfV n V)
      let dVa := fun p : ℝ × ℝ =>
        (n : ℝ) * |p.2| ^ (2 * n - 1) + (n : ℝ) * (4 : ℝ) ^ (-2 * b0c n ^ 2 - 1 / 2) *
          (|Λ| / (b0c n ^ 2 + 2)) * |p.2| ^ (2 * (n : ℝ) - 1 - 2 * (n : ℝ) * b0c n ^ 2) *
            |p.1| ^ (b0c n ^ 2 + 2)
      (∀ k : ℕ, 2 ≤ k → IsDoubleNullSolution k Λ D Ω2 r φ) ∧
      (∀ p ∈ toUV n '' curveC n Λ uIn,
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
      |partialV D r p - dVa p| ≤ C_I * |dVa p| * |p.1| ^ (2 - b0alpha n))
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
            C_E * |p.1| ^ ((j : ℝ) * (b0c n ^ 2 + 1) - 1)))
    (hB0HYP51 :
      let D := toUV n '' regionII n Λ uIn ∪ coneC0minus uIn
      let I := Ico uIn 0
      ∀ u ∈ I,
      C_H⁻¹ * |Real.log (-u)| ≤ |φ (u, 0)| ∧
      |φ (u, 0)| ≤ C_H * |Real.log (-u)| ∧
      C_H⁻¹ * |u|⁻¹ ≤ |partialU D φ (u, 0)| ∧
      |partialU D φ (u, 0)| ≤ C_H * |u|⁻¹ ∧
      (∀ j : ℕ, 1 ≤ j → j ≤ 3 →
        |(partialV D)^[j] φ (u, 0)| ≤ C_H * |u| ^ ((j : ℝ) * (b0c n ^ 2 + 1))) ∧
      (∀ j : ℕ, 1 ≤ j → j ≤ 3 →
        DifferentiableWithinAt ℝ (fun t => (partialV D)^[j] φ (t, 0)) I u ∧
        |derivWithin (fun t => (partialV D)^[j] φ (t, 0)) I u| ≤
          C_H * |u| ^ ((j : ℝ) * (b0c n ^ 2 + 1) - 1)) ∧
      |r (u, 0) + u / 2| ≤ C_H * |u| ^ (b0c n ^ 2 + 2) ∧
      |partialU D r (u, 0) + 1 / 2| ≤ C_H * |u| ^ (b0c n ^ 2 + 1) ∧
      |partialV D r (u, 0) - κ / 2 * |u| ^ (b0c n ^ 2 + 2)| ≤
        C_H * |u| ^ (b0c n ^ 2 + 2) * |u| ^ (2 - b0alpha n) ∧
      (∀ i : ℕ, i ≤ 4 →
        |(partialV D)^[i] r (u, 0)| ≤ C_H * |u| ^ ((i : ℝ) * (b0c n ^ 2 + 1) + 1)) ∧
      |partialU D r (u, 0)| ≤ C_H ∧
      (∀ i : ℕ, 1 ≤ i → i ≤ 4 →
        DifferentiableWithinAt ℝ (fun t => (partialV D)^[i] r (t, 0)) I u ∧
        |derivWithin (fun t => (partialV D)^[i] r (t, 0)) I u| ≤
          C_H * |u| ^ ((i : ℝ) * (b0c n ^ 2 + 1))) ∧
      C_H⁻¹ * |u| ^ (b0c n ^ 2) ≤ Ω2 (u, 0) ∧
      Ω2 (u, 0) ≤ C_H * |u| ^ (b0c n ^ 2) ∧
      |partialU D Ω2 (u, 0)| ≤ C_H * |u| ^ (b0c n ^ 2 - 1) ∧
      (∀ j : ℕ, 1 ≤ j → j ≤ 3 →
        |(partialV D)^[j] (fun p => Real.log (Ω2 p)) (u, 0)| ≤
          C_H * |u| ^ ((j : ℝ) * (b0c n ^ 2 + 1))) ∧
      (∀ j : ℕ, 1 ≤ j → j ≤ 3 →
        DifferentiableWithinAt ℝ
          (fun t => (partialV D)^[j] (fun p => Real.log (Ω2 p)) (t, 0)) I u ∧
        |derivWithin (fun t => (partialV D)^[j] (fun p => Real.log (Ω2 p)) (t, 0)) I u| ≤
          C_H * |u| ^ ((j : ℝ) * (b0c n ^ 2 + 1) - 1)))
    (hB0SOL :
      IsDoubleNullSolution 3 Λ (b0P n uIn V0) Ω2 r φ ∧
      (∀ k : ℕ,
        ContDiffOn ℝ k (paperLapse n Ω2) (b0D uIn) ∧
        ContDiffOn ℝ k (fun p => r (toUV n p)) (b0D uIn) ∧
        ContDiffOn ℝ k (fun p => φ (toUV n p)) (b0D uIn)) ∧
      ∀ u ∈ Ico uIn 0,
        r (u, b0VGamma n u) = 0 ∧
        hawkingMass Λ (b0P n uIn V0) Ω2 r (u, b0VGamma n u) = 0 ∧
        φ (u, b0VGamma n u) = -b0c n * Real.log (-u) ∧
        partialV (b0P n uIn V0) r (u, b0VGamma n u) /
          (2 * (n : ℝ) * |b0VGamma n u| ^ (2 * (n : ℝ) - 1)) = 1 / 2)
    (hB0RPOS :
      (∀ p ∈ b0P n uIn V0 \ B0x287.gammaP n uIn, 0 < r p) ∧
      ∀ p ∈ regionExt uIn V0,
        r (p.1, 0) ≤ r p ∧ |p.1| / 2 ≤ r (p.1, 0) ∧ 0 < |p.1| / 2) :
    ((∀ k : ℕ, 2 ≤ k → IsDoubleNullSolution k Λ (B0.regionI n Λ u1) (paperLapse n Ω2) (fun p => r (toUV n p)) (fun p => φ (toUV n p))) ∧
      ContDiffOn ℝ ∞ (paperLapse n Ω2) (B0.regionI n Λ u1) ∧
      ContDiffOn ℝ ∞ (fun p => r (toUV n p)) (B0.regionI n Λ u1) ∧
      ContDiffOn ℝ ∞ (fun p => φ (toUV n p)) (B0.regionI n Λ u1) ∧
      HasCenterData (B0.regionI n Λ u1) (phiCenterLog (b0c n)) (paperLapse n Ω2) (fun p => r (toUV n p)) (fun p => φ (toUV n p)) ∧
      (∀ t ∈ Ico u1 0, (t,t) ∈ B0.regionI n Λ u1) ∧
      ∀ p ∈ B0.regionI n Λ u1, p.1 = p.2 →
        partialU (B0.regionI n Λ u1) (fun p => r (toUV n p)) p = -(1 / 2) ∧
        hawkingMass Λ (B0.regionI n Λ u1) (paperLapse n Ω2) (fun p => r (toUV n p)) p = 0) ∧
    (let D := toUV n '' regionII n Λ u1
      let uC := fun V => uCurve (b0c n) Λ (b0vOfV n V)
      let dVa := fun p : ℝ × ℝ =>
        (n : ℝ) * |p.2| ^ (2 * n - 1) + (n : ℝ) * (4 : ℝ) ^ (-2 * b0c n ^ 2 - 1 / 2) *
          (|Λ| / (b0c n ^ 2 + 2)) * |p.2| ^ (2 * (n : ℝ) - 1 - 2 * (n : ℝ) * b0c n ^ 2) *
            |p.1| ^ (b0c n ^ 2 + 2)
      (∀ k : ℕ, 2 ≤ k → IsDoubleNullSolution k Λ D Ω2 r φ) ∧
      (∀ p ∈ toUV n '' curveC n Λ u1,
        Ω2 p = ΩC p ∧ r p = rC p ∧ φ p = φC p ∧
        fderivWithin ℝ Ω2 D p = dΩC p ∧ fderivWithin ℝ r D p = drC p ∧
        fderivWithin ℝ φ D p = dφC p) ∧
      (∀ j : ℕ, 1 ≤ j → j ≤ 3 →
        Reg41Ext D (coneC0minus u1) (reg41PureVWord D j φ) ∧
        Reg41Ext D (coneC0minus u1) (reg41PureVWord D j (fun p => Real.log (Ω2 p)))) ∧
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
    (IsDoubleNullSolution 3 Λ (regionExt u1 V0) Ω2 r φ ∧
      EqOn Ω2 Ωminus (coneC0minus u1) ∧ EqOn r rminus (coneC0minus u1) ∧
      EqOn φ φminus (coneC0minus u1) ∧
      ∀ p ∈ regionExt u1 V0,
        C_E⁻¹ * |Real.log (-p.1)| ≤ |φ p| ∧ |φ p| ≤ C_E * |Real.log (-p.1)| ∧
        C_E⁻¹ * |p.1|⁻¹ ≤ |partialU (regionExt u1 V0) φ p| ∧
        |partialU (regionExt u1 V0) φ p| ≤ C_E * |p.1|⁻¹ ∧
        (∀ j : ℕ, 1 ≤ j → j ≤ 3 →
          |((partialV (regionExt u1 V0))^[j] φ) p| ≤
            C_E * |p.1| ^ ((j : ℝ) * (b0c n ^ 2 + 1))) ∧
        (∀ j : ℕ, 1 ≤ j → j ≤ 3 →
          |((partialV (regionExt u1 V0))^[j - 1]
            (partialU (regionExt u1 V0) (partialV (regionExt u1 V0) φ))) p| ≤
              C_E * |p.1| ^ ((j : ℝ) * (b0c n ^ 2 + 1) - 1)) ∧
        |r p + p.1 / 2| ≤ C_E * |p.1| ^ (b0c n ^ 2 + 2) ∧
        |partialU (regionExt u1 V0) r p + 1 / 2| ≤
          C_E * |p.1| ^ (b0c n ^ 2 + 1) ∧
        |partialV (regionExt u1 V0) r p - κ / 2 * |p.1| ^ (b0c n ^ 2 + 2)| ≤
          C_E * |p.1| ^ (b0c n ^ 2 + 2) * |p.1| ^ (2 - b0alpha n) ∧
        (∀ i : ℕ, i ≤ 4 → |((partialV (regionExt u1 V0))^[i] r) p| ≤
          C_E * |p.1| ^ ((i : ℝ) * (b0c n ^ 2 + 1) + 1)) ∧
        |partialU (regionExt u1 V0) r p| ≤ C_E ∧
        (∀ i : ℕ, 1 ≤ i → i ≤ 4 →
          |((partialV (regionExt u1 V0))^[i - 1]
            (partialU (regionExt u1 V0) (partialV (regionExt u1 V0) r))) p| ≤
              C_E * |p.1| ^ ((i : ℝ) * (b0c n ^ 2 + 1))) ∧
        C_E⁻¹ * |p.1| ^ (b0c n ^ 2) ≤ Ω2 p ∧ Ω2 p ≤ C_E * |p.1| ^ (b0c n ^ 2) ∧
        |partialU (regionExt u1 V0) Ω2 p| ≤ C_E * |p.1| ^ (b0c n ^ 2 - 1) ∧
        (∀ j : ℕ, 1 ≤ j → j ≤ 3 →
          |((partialV (regionExt u1 V0))^[j] (fun q => Real.log (Ω2 q))) p| ≤
            C_E * |p.1| ^ ((j : ℝ) * (b0c n ^ 2 + 1))) ∧
        (∀ j : ℕ, 1 ≤ j → j ≤ 3 →
          |((partialV (regionExt u1 V0))^[j - 1]
            (partialU (regionExt u1 V0)
              (partialV (regionExt u1 V0) (fun q => Real.log (Ω2 q))))) p| ≤
            C_E * |p.1| ^ ((j : ℝ) * (b0c n ^ 2 + 1) - 1))) ∧
    (let D := toUV n '' regionII n Λ u1 ∪ coneC0minus u1
      let I := Ico u1 0
      ∀ u ∈ I,
      C_H⁻¹ * |Real.log (-u)| ≤ |φ (u, 0)| ∧
      |φ (u, 0)| ≤ C_H * |Real.log (-u)| ∧
      C_H⁻¹ * |u|⁻¹ ≤ |partialU D φ (u, 0)| ∧
      |partialU D φ (u, 0)| ≤ C_H * |u|⁻¹ ∧
      (∀ j : ℕ, 1 ≤ j → j ≤ 3 →
        |(partialV D)^[j] φ (u, 0)| ≤ C_H * |u| ^ ((j : ℝ) * (b0c n ^ 2 + 1))) ∧
      (∀ j : ℕ, 1 ≤ j → j ≤ 3 →
        DifferentiableWithinAt ℝ (fun t => (partialV D)^[j] φ (t, 0)) I u ∧
        |derivWithin (fun t => (partialV D)^[j] φ (t, 0)) I u| ≤
          C_H * |u| ^ ((j : ℝ) * (b0c n ^ 2 + 1) - 1)) ∧
      |r (u, 0) + u / 2| ≤ C_H * |u| ^ (b0c n ^ 2 + 2) ∧
      |partialU D r (u, 0) + 1 / 2| ≤ C_H * |u| ^ (b0c n ^ 2 + 1) ∧
      |partialV D r (u, 0) - κ / 2 * |u| ^ (b0c n ^ 2 + 2)| ≤
        C_H * |u| ^ (b0c n ^ 2 + 2) * |u| ^ (2 - b0alpha n) ∧
      (∀ i : ℕ, i ≤ 4 →
        |(partialV D)^[i] r (u, 0)| ≤ C_H * |u| ^ ((i : ℝ) * (b0c n ^ 2 + 1) + 1)) ∧
      |partialU D r (u, 0)| ≤ C_H ∧
      (∀ i : ℕ, 1 ≤ i → i ≤ 4 →
        DifferentiableWithinAt ℝ (fun t => (partialV D)^[i] r (t, 0)) I u ∧
        |derivWithin (fun t => (partialV D)^[i] r (t, 0)) I u| ≤
          C_H * |u| ^ ((i : ℝ) * (b0c n ^ 2 + 1))) ∧
      C_H⁻¹ * |u| ^ (b0c n ^ 2) ≤ Ω2 (u, 0) ∧
      Ω2 (u, 0) ≤ C_H * |u| ^ (b0c n ^ 2) ∧
      |partialU D Ω2 (u, 0)| ≤ C_H * |u| ^ (b0c n ^ 2 - 1) ∧
      (∀ j : ℕ, 1 ≤ j → j ≤ 3 →
        |(partialV D)^[j] (fun p => Real.log (Ω2 p)) (u, 0)| ≤
          C_H * |u| ^ ((j : ℝ) * (b0c n ^ 2 + 1))) ∧
      (∀ j : ℕ, 1 ≤ j → j ≤ 3 →
        DifferentiableWithinAt ℝ
          (fun t => (partialV D)^[j] (fun p => Real.log (Ω2 p)) (t, 0)) I u ∧
        |derivWithin (fun t => (partialV D)^[j] (fun p => Real.log (Ω2 p)) (t, 0)) I u| ≤
          C_H * |u| ^ ((j : ℝ) * (b0c n ^ 2 + 1) - 1))) := by
  have hR : toUV n '' regionII n Λ uIn ⊆ b0P n uIn V0 := by
    rintro p ⟨q,hq,rfl⟩
    have hqD : q ∈ b0D uIn := by
      have hK := b0K_pos n hΛ
      have habs : |q.1| ≤ |uIn| := by
        rw [abs_of_neg hq.2.1,abs_of_neg (hq.1.trans_lt hq.2.1)]
        linarith [hq.1]
      have hp := (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (abs_nonneg q.1) habs (by positivity)) hK.le).trans_lt hP1
      have he : |q.1| ^ (b0c n ^ 2 + 2) = |q.1| ^ (b0c n ^ 2 + 1) * |q.1| := by
        rw [show b0c n ^ 2 + 2 = (b0c n ^ 2 + 1) + 1 by ring,
          Real.rpow_add (abs_pos.mpr hq.2.1.ne), Real.rpow_one]
      have hvc : q.1 < b0vC n Λ q.1 := by
        dsimp only [b0vC]
        rw [he]
        have hmul := mul_lt_mul_of_pos_right hp (abs_pos.mpr hq.2.1.ne)
        rw [abs_of_neg hq.2.1] at hmul ⊢
        nlinarith only [hmul]
      exact ⟨hq.1,hvc.le.trans hq.2.2.1,hq.2.2.2⟩
    exact ⟨hq.1,hq.2.1,
      (b0Vchart_le_iff (by omega) hq.2.1 hq.2.2.2).2 hqD.2.1,
      (b0Vchart_neg hq.2.2.2).le.trans hV0.le⟩
  have hC : coneC0minus uIn ⊆ b0P n uIn V0 := by
    intro p hp
    exact ⟨hp.1,hp.2.1,by rw [hp.2.2]; exact (b0Vchart_neg hp.2.1).le,
      by rw [hp.2.2]; exact hV0.le⟩
  have hRC := union_subset hR hC
  have hInterior :
      ContDiffOn ℝ 3 Ω2 (toUV n '' regionII n Λ uIn ∪ coneC0minus uIn) ∧
      ContDiffOn ℝ 4 r (toUV n '' regionII n Λ uIn ∪ coneC0minus uIn) ∧
      ContDiffOn ℝ 3 φ (toUV n '' regionII n Λ uIn ∪ coneC0minus uIn) ∧
      ∀ p ∈ toUV n '' regionII n Λ uIn ∪ coneC0minus uIn, 0 < Ω2 p :=
    ⟨hB0SOL.1.2.2.1.mono hRC,hB0SOL.1.2.2.2.1.mono hRC,
      hB0SOL.1.2.2.2.2.1.mono hRC,
      fun p hp => hB0SOL.1.2.2.2.2.2.1 p (hRC hp)⟩
  exact ⟨covRestrictBg_in31 hn hΛ hu1 hP1 hB0IN31,
    covRestrictBg_in41_of_inputs hn hΛ hu1.1 hB0IN41,
    covRestrictBg_in51_of_inputs hu1 hV0 hB0RPOS hB0IN51,
    covRestrictDerived_hyp51_of_inputs hn hΛ hu1.1 hInterior hB0HYP51⟩

end CriticalCollapse.CovRootA
