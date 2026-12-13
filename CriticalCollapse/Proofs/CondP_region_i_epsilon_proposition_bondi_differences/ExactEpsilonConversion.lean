module

public import CriticalCollapse.Proofs.CondP_region_i_epsilon_proposition_bondi_differences.ChartGeometry
public import CriticalCollapse.Proofs.CondP_region_i_epsilon_proposition_bondi_differences.RadialConversion
public import CriticalCollapse.Proofs.Model2.Displays

@[expose] public section

namespace CriticalCollapse.Cond

open Set DoubleNull
open scoped Function

/-- The exact radial and one-null conversion portions of the Bondi node.
The image and inverse here are formed on the literal epsilon region. -/
theorem epsilon_bondi_conversions {uIn t c Λ ε : ℝ}
    {Ω r φ : ℝ × ℝ → ℝ}
    (hs : IsDoubleNullSolution 3 Λ (NCData.regionIEps uIn t c Λ ε) Ω r φ)
    (hmargin : ∀ p ∈ NCData.regionIEps uIn t c Λ ε, 1/4 ≤ partialV (NCData.regionIEps uIn t c Λ ε) r p) :
    let D := NCData.regionIEps uIn t c Λ ε
    let γ := Model2.renormLapse D Ω r
    let γbar := Gt36.bondiGammabar D r
    let chart := Gt36.bondiMap r
    let inv := Function.invFunOn chart D
    let B := chart '' D
    let N := fun q => BondiConv2.bondiN B (γbar (inv q)) (φ ∘ inv) q
    ∀ p ∈ D,
      (∀ a ∈ ({φ, γ, γbar} : Set (ℝ × ℝ → ℝ)),
        let A := a ∘ inv
        let r₁ := partialV D r p
        let r₂ := partialV D (partialV D r) p
        let r₃ := partialV D (partialV D (partialV D r)) p
        let a₁ := partialV D a p
        let a₂ := partialV D (partialV D a) p
        let a₃ := partialV D (partialV D (partialV D a)) p
        A (chart p) = a p ∧
        partialV B A (chart p) = a₁ / r₁ ∧
        ((partialV B)^[2] A) (chart p) = a₂ / r₁^2 - r₂ * a₁ / r₁^3 ∧
        ((partialV B)^[3] A) (chart p) =
          a₃ / r₁^3 - 3 * r₂ * a₂ / r₁^4 - r₃ * a₁ / r₁^4 + 3 * r₂^2 * a₁ / r₁^5 ∧
        |partialV B A (chart p)| ≤ 4 * |a₁| ∧
        |((partialV B)^[2] A) (chart p)| ≤ 16 * |a₂| + 64 * |r₂| * |a₁| ∧
        |((partialV B)^[3] A) (chart p)| ≤
          64 * |a₃| + 768 * |r₂| * |a₂| + 256 * |r₃| * |a₁| + 3072 * |r₂|^2 * |a₁|) ∧
      N (chart p) = partialU D φ p ∧
      partialV B N (chart p) = partialV D (partialU D φ) p / partialV D r p ∧
      ((partialV B)^[2] N) (chart p) =
        partialV D (partialV D (partialU D φ)) p / (partialV D r p)^2 -
          partialV D (partialV D r) p * partialV D (partialU D φ) p / (partialV D r p)^3 := by
  intro D γ γbar chart inv B N p hp
  obtain ⟨hcompact, hsections⟩ := epsilonRegion_compact_slices uIn t c Λ ε
  have hD := hs.2.1
  have hr : ContDiffOn ℝ 3 r D := hs.2.2.2.1.of_le (by norm_num)
  have hφ : ContDiffOn ℝ 3 φ D := hs.2.2.2.2.1
  have hv (q : ℝ × ℝ) (hq : q ∈ D) : 0 < partialV D r q :=
    (by norm_num : (0 : ℝ) < 1/4).trans_le (hmargin q hq)
  have hγ : ContDiffOn ℝ 3 γ D := by
    unfold γ Model2.renormLapse
    exact hs.2.2.1.div (contDiffOn_partialV hs.2.2.2.1 hD) (fun q hq => (hv q hq).ne')
  have hbar : ContDiffOn ℝ 3 γbar D :=
    contDiffOn_const.mul (contDiffOn_partialU hs.2.2.2.1 hD)
  refine ⟨?_, ?_⟩
  · intro a ha
    have ha3 : ContDiffOn ℝ 3 a D := by
      simp only [mem_insert_iff, mem_singleton_iff] at ha
      rcases ha with rfl | rfl | rfl
      · exact hφ
      · exact hγ
      · exact hbar
    exact (bcl_on_compactBondiImage hD hcompact hsections hr ha3 hmargin).2 p hp
  · exact (bondi_oneN_on_compactImage hD hcompact hsections hr hφ hv).2 p hp

end CriticalCollapse.Cond
