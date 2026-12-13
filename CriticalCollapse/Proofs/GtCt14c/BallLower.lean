module

public import CriticalCollapse.Proofs.GtCt14c.Start

/-!
# GT-CT-14, step 1: lower-order bounds on the ball `𝔅(M)`

: on `𝔅(M)`, `ω` and `∂ω` vanish on Γ and `|∂²ω| ≤ M`, so
`|∂ω| ≤ Mρ` and `|ω| ≤ M(δ/2)ρ`; `φ − A[F]` and its first partials vanish on Γ with
`|∂²(φ − A[F])| ≤ 1`, so `|∂(φ − A[F])| ≤ ρ`. With FL-A (`centreA_pd_le`, `centreA_pd2_le`) this
gives `|∂φ| ≤ ‖F‖_{C²} + ρ` and `|∂²φ| ≤ ‖F‖_{C²} + 1`.
-/

@[expose] public section

namespace CriticalCollapse.GtCt14

open Set Filter Topology Abel Loc4 Loc4b S0R Flat

theorem ball_M_nonneg {Λ t₀ δ M : ℝ} {F : ℝ → ℝ} (hδ : 0 < δ) {X : Triple}
    (hX : X ∈ gtCt14Ball Λ t₀ δ F M) : 0 ≤ M := by
  have hmid : ((δ / 4, t₀ + δ / 2) : ℝ × ℝ) ∈ deltaJ t₀ δ :=
    ⟨by positivity, by linarith, by linarith, by linarith⟩
  exact (abs_nonneg _).trans (hX.2.2.2.1 _ hmid true true)

/-- `|∂ω| ≤ Mρ` on `𝔅(M)`. -/
theorem ball_lapse_pd {Λ t₀ δ M : ℝ} {F : ℝ → ℝ} (hδ : 0 < δ) {X : Triple}
    (hX : X ∈ gtCt14Ball Λ t₀ δ F M) (d : Bool) {p : ℝ × ℝ} (hp : p ∈ deltaJ t₀ δ) :
    |pd (deltaJ t₀ δ) d X.2.1 p| ≤ M * p.1 := by
  obtain ⟨⟨-, hω, -⟩, hG, hB⟩ := hX
  set D := deltaJ t₀ δ with hD
  have hu : UniqueDiffOn ℝ D := uniqueDiffOn_deltaJ t₀ hδ
  have hc : ContDiffOn ℝ 1 (pd D d X.2.1) D := by
    cases d
    · exact Calc.contDiffOn_partialV hu hω
    · exact Calc.contDiffOn_partialU hu hω
  have h0 : ∀ t, ((0 : ℝ), t) ∈ D → pd D d X.2.1 (0, t) = 0 := by
    intro t ht
    cases d
    · exact centre_tangent_zero hδ (hω.differentiableOn two_ne_zero)
        (fun t' ht' => (hG t' ht').2.2.2.2.1) ht
    · exact (hG t ht).2.2.2.2.2.1
  exact radial_bound hδ hc h0 (fun q hq => hB.2.1 q hq true d) hp

/-- `|ω| ≤ M(δ/2)ρ` on `𝔅(M)`. -/
theorem ball_lapse_abs {Λ t₀ δ M : ℝ} {F : ℝ → ℝ} (hδ : 0 < δ) {X : Triple}
    (hX : X ∈ gtCt14Ball Λ t₀ δ F M) {p : ℝ × ℝ} (hp : p ∈ deltaJ t₀ δ) :
    |X.2.1 p| ≤ M * (δ / 2) * p.1 := by
  have hM := ball_M_nonneg hδ hX
  have hpd := ball_lapse_pd hδ hX
  obtain ⟨⟨-, hω, -⟩, hG, -⟩ := hX
  refine radial_bound hδ (hω.of_le (by norm_num)) (fun t ht => (hG t ht).2.2.2.2.1)
    (fun q hq => ?_) hp
  have h := hpd true hq
  exact h.trans (mul_le_mul_of_nonneg_left hq.2.1 hM)

/-- `|∂(φ − A[F])| ≤ ρ` on `𝔅(M)`. -/
theorem ball_scalar_pd_sub {Λ t₀ δ M : ℝ} {F : ℝ → ℝ} (hδ : 0 < δ)
    (hF : ContDiffOn ℝ 2 F (Icc t₀ (t₀ + δ))) {X : Triple}
    (hX : X ∈ gtCt14Ball Λ t₀ δ F M) (d : Bool) {p : ℝ × ℝ} (hp : p ∈ deltaJ t₀ δ) :
    |pd (deltaJ t₀ δ) d X.2.2 p - pd (deltaJ t₀ δ) d (centreA F) p| ≤ p.1 := by
  obtain ⟨⟨-, -, hφ⟩, hG, hB⟩ := hX
  set D := deltaJ t₀ δ with hD
  have hu : UniqueDiffOn ℝ D := uniqueDiffOn_deltaJ t₀ hδ
  obtain ⟨hA, hA0, -⟩ := centreA_props hδ hF
  set g := fun q => X.2.2 q - centreA F q with hg
  have hgc : ContDiffOn ℝ 2 g D := hφ.sub hA
  have hpdg : EqOn (pd D d g) (fun q => pd D d X.2.2 q - pd D d (centreA F) q) D :=
    pd_sub hu d (hφ.differentiableOn two_ne_zero) (hA.differentiableOn two_ne_zero)
  have hc : ContDiffOn ℝ 1 (pd D d g) D := by
    cases d
    · exact Calc.contDiffOn_partialV hu hgc
    · exact Calc.contDiffOn_partialU hu hgc
  have hg0 : ∀ t, ((0 : ℝ), t) ∈ D → g (0, t) = 0 := by
    intro t ht
    simp only [hg, (hG t ht).2.2.2.2.2.2.2.1, (hA0 t ht).1, sub_self]
  have h0 : ∀ t, ((0 : ℝ), t) ∈ D → pd D d g (0, t) = 0 := by
    intro t ht
    cases d
    · exact centre_tangent_zero hδ (hgc.differentiableOn two_ne_zero) hg0 ht
    · rw [hpdg ht]
      have a := (hG t ht).2.2.2.2.2.2.2.2.1
      have b := (hA0 t ht).2
      show partialU (deltaJ t₀ δ) X.2.2 (0, t) - partialU (deltaJ t₀ δ) (centreA F) (0, t) = 0
      rw [a, b]
      ring
  have hK : ∀ q ∈ D, |partialU D (pd D d g) q| ≤ 1 := by
    intro q hq
    have e := pd2_sub hu true d hφ hA hq
    have hb := hB.2.2 q hq true d
    change |pd D true (pd D d (fun q => X.2.2 q - centreA F q)) q| ≤ 1
    rw [e]
    exact hb
  have h := radial_bound hδ hc h0 hK hp
  rw [hpdg hp] at h
  simpa using h

/-- `|∂φ| ≤ ‖F‖_{C²} + ρ` on `𝔅(M)`. -/
theorem ball_scalar_pd {Λ t₀ δ M : ℝ} {F : ℝ → ℝ} (hδ : 0 < δ)
    (hF : ContDiffOn ℝ 2 F (Icc t₀ (t₀ + δ))) {X : Triple}
    (hX : X ∈ gtCt14Ball Λ t₀ δ F M) (d : Bool) {p : ℝ × ℝ} (hp : p ∈ deltaJ t₀ δ) :
    |pd (deltaJ t₀ δ) d X.2.2 p| ≤ fC2Norm t₀ δ F + p.1 := by
  have h1 := ball_scalar_pd_sub hδ hF hX d hp
  have h2 := centreA_pd_le hδ hF d hp
  have := abs_sub_abs_le_abs_sub (pd (deltaJ t₀ δ) d X.2.2 p) (pd (deltaJ t₀ δ) d (centreA F) p)
  linarith

/-- `|∂²φ| ≤ ‖F‖_{C²} + 1` on `𝔅(M)`. -/
theorem ball_scalar_pd2 {Λ t₀ δ M : ℝ} {F : ℝ → ℝ} (hδ : 0 < δ)
    (hF : ContDiffOn ℝ 2 F (Icc t₀ (t₀ + δ))) {X : Triple}
    (hX : X ∈ gtCt14Ball Λ t₀ δ F M) (d₁ d₂ : Bool) {p : ℝ × ℝ} (hp : p ∈ deltaJ t₀ δ) :
    |pd (deltaJ t₀ δ) d₁ (pd (deltaJ t₀ δ) d₂ X.2.2) p| ≤ fC2Norm t₀ δ F + 1 := by
  have h1 := hX.2.2.2.2 p hp d₁ d₂
  have h2 := centreA_pd2_le hδ hF d₁ d₂ hp
  have := abs_sub_abs_le_abs_sub (pd (deltaJ t₀ δ) d₁ (pd (deltaJ t₀ δ) d₂ X.2.2) p)
    (pd (deltaJ t₀ δ) d₁ (pd (deltaJ t₀ δ) d₂ (centreA F)) p)
  linarith

end CriticalCollapse.GtCt14
