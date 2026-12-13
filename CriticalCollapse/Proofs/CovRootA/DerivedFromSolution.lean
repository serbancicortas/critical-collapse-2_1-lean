module

public import CriticalCollapse.Proofs.CovRootA.SolutionClosure

@[expose] public section

namespace CriticalCollapse.CovRootA

open Set B0 B0x287 Elem
open scoped ContDiff

/-- Graph node COV-RESTRICT-DERIVED: direct
eight-clause assembly with REG41, JET and CLASS(a1) derived from the selected
SOL fields. Only the original quantitative inputs remain explicit, together with
the monotonicity fact in the standing background. -/
theorem covRestrictDerived_fromSolution_of_inputs {n : ℕ} (hn : 4 ≤ n)
    {Λ κ C_H uIn u1 V0 : ℝ} {Ω2 r φ : ℝ × ℝ → ℝ}
    (hΛ : Λ < 0) (hu1 : u1 ∈ Ico uIn 0) (hV0 : 0 < V0)
    (hP1 : |uIn| < b0K n Λ ^ (-(1 / (b0c n ^ 2 + 1))))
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
    (hB0MONO :
      ∀ p ∈ b0D uIn,
      partialV (b0D uIn) (fun p => r (toUV n p)) p = 1 / 2 + (|Λ| / 2) *
        ∫ u' in p.1..p.2, (paperLapse n Ω2) (u', p.2) * (fun p => r (toUV n p)) (u', p.2) ∧
      1 / 2 ≤ partialV (b0D uIn) (fun p => r (toUV n p)) p ∧ (p.2 - p.1) / 2 ≤ (fun p => r (toUV n p)) p)
    (hB0EXTPOS :
      ∀ p ∈ regionExt uIn V0,
      κ / 4 * |p.1| ^ (b0c n ^ 2 + 2) ≤ partialV (regionExt uIn V0) r p ∧
      0 < κ / 4 * |p.1| ^ (b0c n ^ 2 + 2))
    (hB0RPOS :
      (∀ p ∈ b0P n uIn V0 \ B0x287.gammaP n uIn, 0 < r p) ∧
      ∀ p ∈ regionExt uIn V0,
        r (p.1, 0) ≤ r p ∧ |p.1| / 2 ≤ r (p.1, 0) ∧ 0 < |p.1| / 2) :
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
          C_H * |u| ^ ((j : ℝ) * (b0c n ^ 2 + 1) - 1))) ∧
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
  have huIn := hu1.1.trans_lt hu1.2
  have hREG := covRestrictDerived_reg41_fromSolution hn hΛ huIn hV0 hP1 hB0SOL.1
  have hJET := covRestrictDerived_jet_fromSolution hn hΛ huIn hV0 hP1 hB0SOL.1
  exact covRestrictDerived_of_inputs hn hΛ hu1 hV0 hP1 hREG hB0HYP51 hJET
    hB0SOL hB0MONO hB0EXTPOS hB0RPOS

end CriticalCollapse.CovRootA
