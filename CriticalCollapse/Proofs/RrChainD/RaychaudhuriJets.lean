module

public import CriticalCollapse.Model.IsDoubleNullSolution
public import CriticalCollapse.Proofs.DoubleNull.Calculus
public import CriticalCollapse.Proofs.GT03.ConstraintPropagation

@[expose] public section
namespace CriticalCollapse.RrChainD
open Set DoubleNull

/-- Graph node STRIP2-G, REG projection (STRIP2-CLOSE section 4.6):
an actual classical C3 solution has jointly C3 scalar and log squared lapse,
and jointly C4 radius, within its domain. No extension across an edge is used. -/
theorem strip2G_regularity {Λ : ℝ} {D : Set (ℝ × ℝ)}
    {Ω r φ : ℝ × ℝ → ℝ} (hsol : IsDoubleNullSolution 3 Λ D Ω r φ) :
    ContDiffOn ℝ 3 φ D ∧ ContDiffOn ℝ 3 (fun p => Real.log (Ω p)) D ∧
      ContDiffOn ℝ 4 r D := by
  exact ⟨hsol.2.2.2.2.1,
    hsol.2.2.1.log (fun p hp => (hsol.2.2.2.2.2.1 p hp).ne'), hsol.2.2.2.1⟩

/-- Graph node STRIP2-G, G2 identity (STRIP2-CLOSE section 4.3):
Raychaudhuri in the outgoing coordinate, expanded using the logarithmic
lapse. All derivatives use the frozen within-domain partialV. -/
theorem strip2G_radiusRaychaudhuri {Λ : ℝ} {D : Set (ℝ × ℝ)}
    {Ω r φ : ℝ × ℝ → ℝ} (hsol : IsDoubleNullSolution 3 Λ D Ω r φ)
    {p : ℝ × ℝ} (hp : p ∈ D) :
    partialV D (partialV D r) p =
      partialV D r p * partialV D (fun q => Real.log (Ω q)) p -
        r p * (partialV D φ p) ^ 2 := by
  have hD := hsol.2.1
  have hΩ := hsol.2.2.1
  have hΩd := hΩ.differentiableOn (by norm_num) p hp
  have hΩne := (hsol.2.2.2.2.2.1 p hp).ne'
  have hr2 : ContDiffOn ℝ 2 r D := hsol.2.2.2.1.of_le (by norm_num)
  have hrd := differentiableWithinAt_partialV hr2 hD hp
  have hilog : partialV D (fun q => Real.log (Ω q)) p =
      partialV D Ω p / Ω p := by
    have H := (Real.hasDerivAt_log hΩne).comp_hasFDerivWithinAt p hΩd.hasFDerivWithinAt
    have HH := congrArg (fun L : (ℝ × ℝ) →L[ℝ] ℝ => L (0, 1)) (H.fderivWithin (hD p hp))
    simpa [partialV, div_eq_mul_inv, Function.comp_def, mul_comm] using HH
  have hiinv : partialV D (fun q => (Ω q)⁻¹) p =
      -(Ω p)⁻¹ ^ 2 * partialV D Ω p := by
    have H := (hasFDerivAt_inv' hΩne).comp_hasFDerivWithinAt p hΩd.hasFDerivWithinAt
    have HH := congrArg (fun L : (ℝ × ℝ) →L[ℝ] ℝ => L (0, 1)) (H.fderivWithin (hD p hp))
    simpa [partialV, Function.comp_def, pow_two, mul_comm, mul_left_comm, mul_assoc] using HH
  have H := (hsol.2.2.2.2.2.2 p hp).2.2.2.2
  rw [partialV_mul (f := fun q => (Ω q)⁻¹) (g := partialV D r)
    (hD p hp) (hΩd.inv hΩne) hrd, hiinv] at H
  rw [hilog]
  field_simp [hΩne] at H ⊢
  nlinarith [H]

/-- Graph node STRIP2-G, G4-radius identity (STRIP2-CLOSE section 4.5):
differentiate Raychaudhuri once on the closed domain. This is a jet identity,
not the unproved weighted transport estimate. -/
theorem strip2G_radiusThird {Λ : ℝ} {D : Set (ℝ × ℝ)}
    {Ω r φ : ℝ × ℝ → ℝ} (hsol : IsDoubleNullSolution 3 Λ D Ω r φ)
    {p : ℝ × ℝ} (hp : p ∈ D) :
    partialV D (partialV D (partialV D r)) p =
      partialV D (partialV D r) p * partialV D (fun q => Real.log (Ω q)) p +
      partialV D r p * partialV D (partialV D (fun q => Real.log (Ω q))) p -
      partialV D r p * (partialV D φ p) ^ 2 -
      2 * r p * partialV D φ p * partialV D (partialV D φ) p := by
  have hD := hsol.2.1
  obtain ⟨hφ, hω, hr⟩ := strip2G_regularity hsol
  have hr1 : ContDiffOn ℝ 3 (partialV D r) D := contDiffOn_partialV (n := 3) hr hD
  have hφ1 : ContDiffOn ℝ 2 (partialV D φ) D := contDiffOn_partialV (n := 2) hφ hD
  have hω1 : ContDiffOn ℝ 2 (partialV D (fun q => Real.log (Ω q))) D :=
    contDiffOn_partialV (n := 2) hω hD
  have dr := hr.differentiableOn (by norm_num) p hp
  have dr1 := hr1.differentiableOn (by norm_num) p hp
  have dφ1 := hφ1.differentiableOn (by norm_num) p hp
  have dω1 := hω1.differentiableOn (by norm_num) p hp
  have H := partialV_congr (fun q hq => strip2G_radiusRaychaudhuri hsol hq) hp
  rw [partialV_sub
    (f := fun q => partialV D r q * partialV D (fun q => Real.log (Ω q)) q)
    (g := fun q => r q * (partialV D φ q) ^ 2)
    (hD p hp) (dr1.mul dω1) (dr.mul (dφ1.pow 2)),
    partialV_mul (f := partialV D r) (g := partialV D (fun q => Real.log (Ω q)))
      (hD p hp) dr1 dω1,
    partialV_mul (f := r) (g := fun q => (partialV D φ q) ^ 2)
      (hD p hp) dr (dφ1.pow 2),
    partialV_sq (hD p hp) dφ1] at H
  linear_combination H

/-- Graph node STRIP2-J, J4 identity (STRIP2-CLOSE section 5.2):
the fourth outgoing radius jet is expressed using scalar jets through order
three and logarithmic lapse jets through order three. This differentiates
the source equation within the closed domain and assumes no fourth scalar jet. -/
theorem strip2J_radiusFourth {Λ : ℝ} {D : Set (ℝ × ℝ)}
    {Ω r φ : ℝ × ℝ → ℝ} (hsol : IsDoubleNullSolution 3 Λ D Ω r φ)
    {p : ℝ × ℝ} (hp : p ∈ D) :
    let V := partialV D
    let lΩ := fun q => Real.log (Ω q)
    V (V (V (V r))) p =
      V (V (V r)) p * V lΩ p + 2 * V (V r) p * V (V lΩ) p +
      V r p * V (V (V lΩ)) p - V (V r) p * (V φ p) ^ 2 -
      4 * V r p * V φ p * V (V φ) p - 2 * r p * (V (V φ) p) ^ 2 -
      2 * r p * V φ p * V (V (V φ)) p := by
  let V := partialV D
  let lΩ := fun q => Real.log (Ω q)
  have hD := hsol.2.1
  obtain ⟨hφ, hω, hr⟩ := strip2G_regularity hsol
  have hr1 : ContDiffOn ℝ 3 (V r) D := contDiffOn_partialV (n := 3) hr hD
  have hr2 : ContDiffOn ℝ 2 (V (V r)) D := contDiffOn_partialV (n := 2) hr1 hD
  have hφ1 : ContDiffOn ℝ 2 (V φ) D := contDiffOn_partialV (n := 2) hφ hD
  have hφ2 : ContDiffOn ℝ 1 (V (V φ)) D := contDiffOn_partialV (n := 1) hφ1 hD
  have hω1 : ContDiffOn ℝ 2 (V lΩ) D := contDiffOn_partialV (n := 2) hω hD
  have hω2 : ContDiffOn ℝ 1 (V (V lΩ)) D := contDiffOn_partialV (n := 1) hω1 hD
  have dr := hr.differentiableOn (by norm_num) p hp
  have dr1 := hr1.differentiableOn (by norm_num) p hp
  have dr2 := hr2.differentiableOn (by norm_num) p hp
  have df1 := hφ1.differentiableOn (by norm_num) p hp
  have df2 := hφ2.differentiableOn (by norm_num) p hp
  have dl1 := hω1.differentiableOn (by norm_num) p hp
  have dl2 := hω2.differentiableOn (by norm_num) p hp
  have H := partialV_congr (fun q hq => strip2G_radiusThird hsol hq) hp
  change V (V (V (V r))) p = V (fun q =>
    V (V r) q * V lΩ q + V r q * V (V lΩ) q -
      V r q * (V φ q) ^ 2 - 2 * r q * V φ q * V (V φ) q) p at H
  have e1 := partialV_sub
    (f := fun q => V (V r) q * V lΩ q + V r q * V (V lΩ) q - V r q * (V φ q) ^ 2)
    (g := fun q => 2 * r q * V φ q * V (V φ) q)
    (hD p hp) (((dr2.mul dl1).add (dr1.mul dl2)).sub (dr1.mul (df1.pow 2)))
    ((((dr.const_mul 2).mul df1).mul df2))
  have e2 := partialV_sub
    (f := fun q => V (V r) q * V lΩ q + V r q * V (V lΩ) q)
    (g := fun q => V r q * (V φ q) ^ 2)
    (hD p hp) ((dr2.mul dl1).add (dr1.mul dl2)) (dr1.mul (df1.pow 2))
  have e3 := partialV_add
    (f := fun q => V (V r) q * V lΩ q)
    (g := fun q => V r q * V (V lΩ) q)
    (hD p hp) (dr2.mul dl1) (dr1.mul dl2)
  have e4 := partialV_mul (f := V (V r)) (g := V lΩ) (hD p hp) dr2 dl1
  have e5 := partialV_mul (f := V r) (g := V (V lΩ)) (hD p hp) dr1 dl2
  have e6 := partialV_mul (f := V r) (g := fun q => (V φ q) ^ 2)
    (hD p hp) dr1 (df1.pow 2)
  have e7 := partialV_sq (f := V φ) (hD p hp) df1
  have e8 := partialV_mul (f := fun q => 2 * r q * V φ q) (g := V (V φ))
    (hD p hp) ((dr.const_mul 2).mul df1) df2
  have e9 := partialV_mul (f := fun q => 2 * r q) (g := V φ)
    (hD p hp) (dr.const_mul 2) df1
  have e10 := GT03.partialV_const_mul (g := r) 2 (hD p hp) dr
  change V (V (V (V r))) p =
    V (V (V r)) p * V lΩ p + 2 * V (V r) p * V (V lΩ) p +
      V r p * V (V (V lΩ)) p - V (V r) p * (V φ p) ^ 2 -
      4 * V r p * V φ p * V (V φ) p - 2 * r p * (V (V φ) p) ^ 2 -
      2 * r p * V φ p * V (V (V φ)) p
  dsimp only [V] at H e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 ⊢
  rw [e1, e2, e3, e4, e5, e6, e7, e8, e9, e10] at H
  linear_combination H

end CriticalCollapse.RrChainD
