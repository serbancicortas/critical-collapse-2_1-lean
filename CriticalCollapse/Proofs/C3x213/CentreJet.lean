module

public import CriticalCollapse.Proofs.C3xCont212.ScalarFinalSemi3

@[expose] public section
namespace CriticalCollapse.C3x213
open Set Loc4 Loc4b GtCt14

/-- Radial product rule for within-domain partials (specialisation of `GtCt14.pd_mul`). -/
theorem partialU_mul_at {D : Set (ℝ × ℝ)} (hu : UniqueDiffOn ℝ D) {f g : ℝ × ℝ → ℝ}
    (hf : DifferentiableOn ℝ f D) (hg : DifferentiableOn ℝ g D) {p : ℝ × ℝ}
    (hp : p ∈ D) : partialU D (fun q => f q * g q) p =
      partialU D f p * g p + f p * partialU D g p := by
  simpa [pd] using pd_mul hu hf hg true hp

/-- Graph node C3-X, proof step 4: the radial average `R` of a
class-`U_J` solution has vanishing radial derivative on the centre, because
`r = ρR` and `∂_ρ²r = 0` on `Γ`. -/
theorem c3x_loc4R_rhoCentre {Λ t₀ δ : ℝ} {F : ℝ → ℝ} (hδ : 0 < δ) {X : Triple}
    (hX : X ∈ classUJ Λ F t₀ δ) :
    ∀ t, ((0:ℝ),t) ∈ deltaJ t₀ δ →
      partialU (deltaJ t₀ δ) (loc4R t₀ δ X.1) (0,t) = 0 := by
  let D := deltaJ t₀ δ
  let R := loc4R t₀ δ X.1
  obtain ⟨hR, hfac, _⟩ := SmallSet2.Unique.ctxRepr_radiusFactor hδ hX
  have hu : UniqueDiffOn ℝ D := uniqueDiffOn_deltaJ t₀ hδ
  have hjets := SmallSet2.gtCt14Uniqueness_secondCentreJets hδ hX
  have hR1 : DifferentiableOn ℝ R D := hR.differentiableOn (by norm_num)
  have hfst : DifferentiableOn ℝ (fun q : ℝ × ℝ => q.1) D := differentiableOn_fst
  have hRU : ContDiffOn ℝ 1 (partialU D R) D := Calc.contDiffOn_partialU (n := 1) hu hR
  have hRU1 : DifferentiableOn ℝ (partialU D R) D := hRU.differentiableOn one_ne_zero
  have hrU : EqOn (partialU D X.1) (fun q => q.1 * partialU D R q + R q) D := by
    intro q hq
    rw [Loc4b.partialU_congr hfac hq]
    rw [partialU_mul_at hu hfst hR1 hq, partialU_fst hu hq]
    ring
  intro t ht
  have hrr : partialU D (partialU D X.1) (0,t) = 0 := (hjets t ht).1
  have dprod : DifferentiableOn ℝ (fun q : ℝ × ℝ => q.1 * partialU D R q) D := hfst.mul hRU1
  rw [Loc4b.partialU_congr hrU ht, partialU_add hu dprod hR1 ht] at hrr
  simp only at hrr
  rw [partialU_mul_at hu hfst hRU1 ht, partialU_fst hu ht] at hrr
  change partialU D R (0,t) = 0
  simp only [one_mul, zero_mul] at hrr
  linarith

/-- Graph node C3-X, proof step 4: the nonlinear scalar
source vanishes to second order on the centre: `N_ρ = QW_ρ = 0` on `Γ`,
because `φ_ρ = R_ρ = R_t = R_ρt = 0` there. -/
theorem c3x_scalarSource_rhoCentre {Λ t₀ δ : ℝ} {F : ℝ → ℝ} (hδ : 0 < δ) {X : Triple}
    (hX : X ∈ classUJ Λ F t₀ δ) :
    ∀ t, ((0:ℝ),t) ∈ deltaJ t₀ δ →
      partialU (deltaJ t₀ δ) (SmallSet2.Unique.scalarSource t₀ δ X) (0,t) = 0 := by
  let D := deltaJ t₀ δ
  let R := loc4R t₀ δ X.1
  let φ := X.2.2
  obtain ⟨hR, _, hRpos⟩ := SmallSet2.Unique.ctxRepr_radiusFactor hδ hX
  have hu : UniqueDiffOn ℝ D := uniqueDiffOn_deltaJ t₀ hδ
  have hcl := subset_closure_interior_deltaJ t₀ hδ
  have hc := hX.2.2.2.2.2.2.2
  have hφ : ContDiffOn ℝ 2 φ D := hX.2.2.1
  have hRρ := c3x_loc4R_rhoCentre hδ hX
  have hR0 : ∀ t, ((0:ℝ),t) ∈ D → R (0,t) = 1 := by
    intro t ht
    have hj := (hc (0,t) ⟨ht,rfl⟩).2.1
    simp only [R, loc4R, mul_zero, hj, intervalIntegral.integral_const, sub_zero, one_smul]
  have hRt : ∀ t, ((0:ℝ),t) ∈ D → partialV D R (0,t) = 0 := by
    intro t ht
    exact SmallSet2.gtCt14Uniqueness_centreConstant hδ (hR.of_le (by norm_num)) hR0 ht
  have hRU : ContDiffOn ℝ 1 (partialU D R) D := Calc.contDiffOn_partialU (n := 1) hu hR
  have hRV : ContDiffOn ℝ 1 (partialV D R) D := Calc.contDiffOn_partialV (n := 1) hu hR
  have hφU : ContDiffOn ℝ 1 (partialU D φ) D := Calc.contDiffOn_partialU (n := 1) hu hφ
  have hφV : ContDiffOn ℝ 1 (partialV D φ) D := Calc.contDiffOn_partialV (n := 1) hu hφ
  have hRtρ : ∀ t, ((0:ℝ),t) ∈ D → partialU D (partialV D R) (0,t) = 0 := by
    intro t ht
    rw [← Loc4b.partialV_partialU_comm hu hcl hR ht]
    exact SmallSet2.gtCt14Uniqueness_centreConstant hδ hRU hRρ ht
  have dRU := hRU.differentiableOn one_ne_zero
  have dRV := hRV.differentiableOn one_ne_zero
  have dφU := hφU.differentiableOn one_ne_zero
  have dφV := hφV.differentiableOn one_ne_zero
  have dR : DifferentiableOn ℝ R D := hR.differentiableOn (by norm_num)
  have dQ : DifferentiableOn ℝ (fun q => (R q)⁻¹) D :=
    dR.inv (fun q hq => (hRpos q hq).ne')
  let W : ℝ × ℝ → ℝ := fun q =>
    -partialU D R q * partialU D φ q + partialV D R q * partialV D φ q
  have dNeg : DifferentiableOn ℝ (fun q => -partialU D R q) D := dRU.neg
  have dA : DifferentiableOn ℝ (fun q => -partialU D R q * partialU D φ q) D :=
    dNeg.mul dφU
  have dB : DifferentiableOn ℝ (fun q => partialV D R q * partialV D φ q) D := dRV.mul dφV
  have dW : DifferentiableOn ℝ W D := dA.add dB
  intro t ht
  have hφρ : partialU D φ (0,t) = 0 := (hc (0,t) ⟨ht,rfl⟩).2.2.2.2.2
  have hW0 : W (0,t) = 0 := by
    simp only [W, hφρ, hRt t ht, mul_zero, zero_mul, add_zero]
  have hWρ : partialU D W (0,t) = 0 := by
    have h1 := partialU_add hu dA dB ht
    simp only at h1
    have h2 := partialU_mul_at hu dNeg dφU ht
    have h3 := partialU_mul_at hu dRV dφV ht
    have hneg : partialU D (fun q => -partialU D R q) (0,t) = -partialU D (partialU D R) (0,t) := by
      show fderivWithin ℝ (fun q => -partialU D R q) D (0,t) (1,0) =
        -(fderivWithin ℝ (partialU D R) D (0,t) (1,0))
      rw [fderivWithin_fun_neg (hu _ ht)]
      rfl
    change partialU D (fun q => -partialU D R q * partialU D φ q +
      partialV D R q * partialV D φ q) (0,t) = 0
    rw [h1, h2, h3, hneg, hφρ, hRρ t ht, hRtρ t ht, hRt t ht]
    ring
  change partialU D (fun q => (R q)⁻¹ * W q) (0,t) = 0
  rw [partialU_mul_at hu dQ dW ht, hW0, hWρ]
  ring

end CriticalCollapse.C3x213
