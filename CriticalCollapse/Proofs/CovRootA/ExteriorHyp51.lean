module

public import CriticalCollapse.Proofs.CovRootA.CanonicalCutoffs
public import CriticalCollapse.Proofs.CovRootA.ExteriorConeSlices

@[expose] public section
set_option autoImplicit false
namespace CriticalCollapse.CovRootA
open Set B0 B0x287 Elem
open scoped ContDiff
section

variable {n : ℕ} {Λ κ C_I C_E uIn V0 : ℝ}
    {Ω2 r φ Ωminus rminus φminus ΩC rC φC : ℝ × ℝ → ℝ}
    {dΩC drC dφC : (ℝ × ℝ) → ((ℝ × ℝ) →L[ℝ] ℝ)}
    (huIn : uIn < 0) (hV0 : 0 < V0)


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

include huIn hV0 hB0BG in
/-- Graph nodes COV-RESTRICT-BG and COV-RESTRICT-DERIVED
: the complete standing exterior estimates give
all H1-H13 on the same solution's inner cone with the initial choice C_H=C_E.
This choice is fixed before restricting the cone. The top mixed derivatives
are actual u-slice derivatives, obtained from the PDE and the landed mixed
rectangle theorem, with no extra regularity or HYP51 premise. -/
theorem covHyp51_fromStandingExterior_of_inputs (hn : 4 ≤ n)
    (hΛ : Λ < 0) (hP1 : b0K n Λ * |uIn| ^ (b0c n ^ 2 + 1) < 1) :
      let D := toUV n '' regionII n Λ uIn ∪ coneC0minus uIn
      let I := Ico uIn 0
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
          C_E * |u| ^ ((j : ℝ) * (b0c n ^ 2 + 1) - 1)) := by
  let D := toUV n '' B0.regionII n Λ uIn ∪ coneC0minus uIn
  let E := regionExt uIn V0
  let P := b0P n uIn V0
  have hs := hB0BG.1.1
  have hsE := hB0BG.2.2.2.2.2.2.1
  have hE : E ⊆ P := fun p hp =>
    ⟨hp.1, hp.2.1, (b0Vchart_neg hp.2.1).le.trans hp.2.2.1, hp.2.2.2⟩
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
  have hR : toUV n '' B0.regionII n Λ uIn ⊆ P := by
    intro p hp
    change p ∈ b0P n uIn V0
    rw [← B0.regions_union_eq_P (by omega) hΛ
      ((b0Par_P1 n hn hΛ huIn).2 hsmall) hV0]
    exact Or.inl (image_mono subset_union_right hp)
  have hC : coneC0minus uIn ⊆ P := by
    intro p hp
    exact ⟨hp.1, hp.2.1, by rw [hp.2.2]; exact (b0Vchart_neg hp.2.1).le,
      by rw [hp.2.2]; exact hV0.le⟩
  have hD : D ⊆ P := union_subset hR hC
  have hQD := uniqueDiffOn_regionIIClosure hn (uIn := uIn) hΛ
  have hQE := uniqueDiffOn_regionExt (uIn := uIn) hV0
  have hl : ContDiffOn ℝ 3 (fun p => Real.log (Ω2 p)) P :=
    hs.2.2.1.log (fun p hp => (hs.2.2.2.2.2.1 p hp).ne')
  have hpos : ∀ p ∈ E, r p ≠ 0 := by
    intro p hp
    have hh := (hB0BG.2.2.2.1.2 p hp).2.2
    exact (hh.trans_le ((hB0BG.2.2.2.1.2 p hp).2.1.trans
      (hB0BG.2.2.2.1.2 p hp).1)).ne'
  obtain ⟨hmφ, hmr, hml⟩ := mixedJetRegularity hsE hpos
  have hpure {N : ℕ} {f : ℝ × ℝ → ℝ}
      (hf : ContDiffOn ℝ N f P) (j : ℕ) (hj : j ≤ N)
      (u : ℝ) (hu : u ∈ Ico uIn 0) :
      (partialV D)^[j] f (u, 0) = (partialV E)^[j] f (u, 0) :=
    iteratePartialV_eq_of_commonDomain hD hE hs.2.1 hQD hQE hf hj
      (Or.inr ⟨hu.1, hu.2, rfl⟩) ⟨hu.1, hu.2, le_rfl, hV0.le⟩
  have hU {f : ℝ × ℝ → ℝ} (hf : ContDiffOn ℝ 1 f P)
      (u : ℝ) (hu : u ∈ Ico uIn 0) : partialU D f (u, 0) = partialU E f (u, 0) := by
    have hpD : (u, 0) ∈ D := Or.inr ⟨hu.1, hu.2, rfl⟩
    have hpE : (u, 0) ∈ E := ⟨hu.1, hu.2, le_rfl, hV0.le⟩
    exact (Model2.partialU_subset hD hQD hpD (hf.differentiableOn one_ne_zero _ (hD hpD))).trans
      (Model2.partialU_subset hE hQE hpE (hf.differentiableOn one_ne_zero _ (hE hpE))).symm
  have hslice {k : ℕ} (hk : 1 ≤ k) {f : ℝ × ℝ → ℝ}
      (hf : ContDiffOn ℝ (k + 1 : ℕ) f P)
      (hm : ContDiffOn ℝ k (partialU E (partialV E f)) E)
      (j : ℕ) (hj : 1 ≤ j) (hjk : j ≤ k + 1) (u : ℝ) (hu : u ∈ Ico uIn 0) :
      HasDerivWithinAt (fun t => (partialV D)^[j] f (t, 0))
        ((partialV E)^[j - 1] (partialU E (partialV E f)) (u, 0)) (Ico uIn 0) u := by
    have hd := exteriorConeJet_hasDerivWithinAt huIn hV0 hk (hf.mono hE) hm hj hjk hu
    exact hd.congr_of_mem (fun t ht => hpure hf j hjk t ht) hu
  intro D' I u hu
  change u ∈ Ico uIn 0 at hu
  obtain ⟨h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17⟩ :=
    hB0BG.2.2.2.2.2.2.2.2.2.2 (u, 0) ⟨hu.1, hu.2, le_rfl, hV0.le⟩
  refine ⟨h1, h2, ?_, ?_, ?_, ?_, h7, ?_, ?_, ?_, ?_, ?_, h13, h14, ?_, ?_, ?_⟩
  · rw [hU (hs.2.2.2.2.1.of_le (by norm_num)) u hu]; exact h3
  · rw [hU (hs.2.2.2.2.1.of_le (by norm_num)) u hu]; exact h4
  · intro j hj hj3
    rw [hpure hs.2.2.2.2.1 j hj3 u hu]; exact h5 j hj hj3
  · intro j hj hj3
    have hd := hslice (by norm_num : 1 ≤ 2) hs.2.2.2.2.1 hmφ j hj hj3 u hu
    exact ⟨hd.differentiableWithinAt, by rw [hd.derivWithin (uniqueDiffOn_Ico uIn 0 u hu)]; exact h6 j hj hj3⟩
  · rw [hU (hs.2.2.2.1.of_le (by norm_num)) u hu]; exact h8
  · have he := hpure hs.2.2.2.1 1 (by norm_num) u hu
    simp only [Function.iterate_one] at he
    rw [he]; exact h9
  · intro i hi
    rw [hpure hs.2.2.2.1 i hi u hu]; exact h10 i hi
  · rw [hU (hs.2.2.2.1.of_le (by norm_num)) u hu]; exact h11
  · intro i hi hi4
    have hd := hslice (by norm_num : 1 ≤ 3) hs.2.2.2.1 hmr i hi hi4 u hu
    exact ⟨hd.differentiableWithinAt, by rw [hd.derivWithin (uniqueDiffOn_Ico uIn 0 u hu)]; exact h12 i hi hi4⟩
  · rw [hU (hs.2.2.1.of_le (by norm_num)) u hu]; exact h15
  · intro j hj hj3
    rw [hpure hl j hj3 u hu]; exact h16 j hj hj3
  · intro j hj hj3
    have hd := hslice (by norm_num : 1 ≤ 2) hl hml j hj hj3 u hu
    exact ⟨hd.differentiableWithinAt, by rw [hd.derivWithin (uniqueDiffOn_Ico uIn 0 u hu)]; exact h17 j hj hj3⟩

end
end CriticalCollapse.CovRootA
