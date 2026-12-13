module

public import CriticalCollapse.Proofs.Bnc04d.Local

@[expose] public section

namespace CriticalCollapse.Bnc04e

open Set Bnc04b Ode4

/-- Graph node BNC09-04, : one v
commutation of the scalar wave equation, including the missing (0,1) case.
Every derivative is a within-domain derivative. -/
theorem bnc0904_commuted01_function {D : Set (ℝ × ℝ)} {r φ : ℝ × ℝ → ℝ}
    (hD : UniqueDiffOn ℝ D) (hr : ContDiffOn ℝ 3 r D) (hφ : ContDiffOn ℝ 3 φ D)
    (hWave : ∀ p ∈ D, 2*r p*partialU D (partialV D φ) p +
      partialU D r p*partialV D φ p + partialV D r p*partialU D φ p = 0)
    {p : ℝ × ℝ} (hp : p ∈ D) (hpi : p ∈ closure (interior D)) :
    2*r p*partialU D (partialV D (partialV D φ)) p =
      -partialU D r p*partialV D (partialV D φ) p -
      3*partialV D r p*partialU D (partialV D φ) p -
      partialU D (partialV D r) p*partialV D φ p -
      partialV D (partialV D r) p*partialU D φ p := by
  have hru := DoubleNull.contDiffOn_partialU (n := 2) hr hD
  have hrv := DoubleNull.contDiffOn_partialV (n := 2) hr hD
  have hP := DoubleNull.contDiffOn_partialU (n := 2) hφ hD
  have hQ := DoubleNull.contDiffOn_partialV (n := 2) hφ hD
  have hM := DoubleNull.contDiffOn_partialU (n := 1) hQ hD
  have dr := hr.differentiableOn (by norm_num)
  have dru := hru.differentiableOn (by norm_num)
  have drv := hrv.differentiableOn (by norm_num)
  have dP := hP.differentiableOn (by norm_num)
  have dQ := hQ.differentiableOn (by norm_num)
  have dM := hM.differentiableOn (by norm_num)
  have heq : EqOn (fun q => 2*(r q*partialU D (partialV D φ) q))
      (fun q => -1*(partialU D r q*partialV D φ q +
        partialV D r q*partialU D φ q)) D := by
    intro q hq
    linear_combination hWave q hq
  have hh := jetPartial_congr heq hp (0,1)
  rw [jetPartial_const_mul (f := fun q => r q*partialU D (partialV D φ) q) (hD p hp) ((dr p hp).mul (dM p hp)),
    jetPartial_const_mul (f := fun q => partialU D r q*partialV D φ q + partialV D r q*partialU D φ q) (hD p hp) (((dru p hp).mul (dQ p hp)).add
      ((drv p hp).mul (dP p hp))),
    jetPartial_mul (hD p hp) (dr p hp) (dM p hp),
    jetPartial_add (f := fun q => partialU D r q*partialV D φ q) (g := fun q => partialV D r q*partialU D φ q) (hD p hp) ((dru p hp).mul (dQ p hp)) ((drv p hp).mul (dP p hp)),
    jetPartial_mul (hD p hp) (dru p hp) (dQ p hp),
    jetPartial_mul (hD p hp) (drv p hp) (dP p hp)] at hh
  have hrcomm := jetPartial_comm (hr.of_le (by norm_num) : ContDiffOn ℝ 2 r D)
    hD hp hpi (0,1) (1,0)
  have hφcomm := jetPartial_comm (hφ.of_le (by norm_num) : ContDiffOn ℝ 2 φ D)
    hD hp hpi (0,1) (1,0)
  have hQcomm := jetPartial_comm hQ hD hp hpi (0,1) (1,0)
  change partialV D (partialU D r) p = partialU D (partialV D r) p at hrcomm
  change partialV D (partialU D φ) p = partialU D (partialV D φ) p at hφcomm
  change partialV D (partialU D (partialV D φ)) p =
    partialU D (partialV D (partialV D φ)) p at hQcomm
  change 2*(partialV D r p*partialU D (partialV D φ) p +
    r p*partialV D (partialU D (partialV D φ)) p) =
    -1*((partialV D (partialU D r) p*partialV D φ p +
      partialU D r p*partialV D (partialV D φ) p) +
    (partialV D (partialV D r) p*partialU D φ p +
      partialV D r p*partialV D (partialU D φ) p)) at hh
  rw [hrcomm,hφcomm,hQcomm] at hh
  linear_combination hh

/-- Graph node BNC09-04, : the (0,1)
local identity on the punctured quadrant under precisely the local source
hypotheses. Positivity is unnecessary for this first commutation. -/
theorem bnc0904_local01 {uEdge η : ℝ} (hη : 0 < η) {r φ : ℝ × ℝ → ℝ}
    (hr : ContDiffOn ℝ 3 r (bncPuncturedQuadrant uEdge η))
    (hφ : ContDiffOn ℝ 3 φ (bncPuncturedQuadrant uEdge η))
    (hWave : ∀ p ∈ bncPuncturedQuadrant uEdge η,
      2*r p*partialU (bncPuncturedQuadrant uEdge η) (partialV (bncPuncturedQuadrant uEdge η) φ) p +
      partialU (bncPuncturedQuadrant uEdge η) r p*partialV (bncPuncturedQuadrant uEdge η) φ p +
      partialV (bncPuncturedQuadrant uEdge η) r p*partialU (bncPuncturedQuadrant uEdge η) φ p = 0) :
    let D := bncPuncturedQuadrant uEdge η
    let U := partialU D
    let V := partialV D
    ∀ p ∈ D, 2*r p*U (V (V φ)) p = -U r p*V (V φ) p -
      3*V r p*U (V φ) p - U (V r) p*V φ p - V (V r) p*U φ p := by
  obtain ⟨hD,hcl⟩ := bnc0904_punctured_calculus uEdge hη
  dsimp only
  intro p hp
  exact bnc0904_commuted01_function hD hr hφ hWave hp (hcl hp)

/-- Graph node BNC09-04, : one u
commutation of the scalar wave equation, the (1,0) case.
Every derivative is a within-domain derivative. -/
theorem bnc0904_commuted10_function {D : Set (ℝ × ℝ)} {r φ : ℝ × ℝ → ℝ}
    (hD : UniqueDiffOn ℝ D) (hr : ContDiffOn ℝ 3 r D) (hφ : ContDiffOn ℝ 3 φ D)
    (hWave : ∀ p ∈ D, 2*r p*partialU D (partialV D φ) p +
      partialU D r p*partialV D φ p + partialV D r p*partialU D φ p = 0)
    {p : ℝ × ℝ} (hp : p ∈ D) :
    2*r p*partialU D (partialU D (partialV D φ)) p =
      -3*partialU D r p*partialU D (partialV D φ) p -
      partialV D r p*partialU D (partialU D φ) p -
      partialU D (partialU D r) p*partialV D φ p -
      partialU D (partialV D r) p*partialU D φ p := by
  have hru := DoubleNull.contDiffOn_partialU (n := 2) hr hD
  have hrv := DoubleNull.contDiffOn_partialV (n := 2) hr hD
  have hP := DoubleNull.contDiffOn_partialU (n := 2) hφ hD
  have hQ := DoubleNull.contDiffOn_partialV (n := 2) hφ hD
  have hM := DoubleNull.contDiffOn_partialU (n := 1) hQ hD
  have dr := hr.differentiableOn (by norm_num)
  have dru := hru.differentiableOn (by norm_num)
  have drv := hrv.differentiableOn (by norm_num)
  have dP := hP.differentiableOn (by norm_num)
  have dQ := hQ.differentiableOn (by norm_num)
  have dM := hM.differentiableOn (by norm_num)
  have heq : EqOn (fun q => 2*(r q*partialU D (partialV D φ) q))
      (fun q => -1*(partialU D r q*partialV D φ q +
        partialV D r q*partialU D φ q)) D := by
    intro q hq
    linear_combination hWave q hq
  have hh := jetPartial_congr heq hp (1,0)
  rw [jetPartial_const_mul (f := fun q => r q*partialU D (partialV D φ) q) (hD p hp) ((dr p hp).mul (dM p hp)),
    jetPartial_const_mul (f := fun q => partialU D r q*partialV D φ q + partialV D r q*partialU D φ q) (hD p hp) (((dru p hp).mul (dQ p hp)).add
      ((drv p hp).mul (dP p hp))),
    jetPartial_mul (hD p hp) (dr p hp) (dM p hp),
    jetPartial_add (f := fun q => partialU D r q*partialV D φ q) (g := fun q => partialV D r q*partialU D φ q) (hD p hp) ((dru p hp).mul (dQ p hp)) ((drv p hp).mul (dP p hp)),
    jetPartial_mul (hD p hp) (dru p hp) (dQ p hp),
    jetPartial_mul (hD p hp) (drv p hp) (dP p hp)] at hh
  change 2*(partialU D r p*partialU D (partialV D φ) p +
    r p*partialU D (partialU D (partialV D φ)) p) =
    -1*((partialU D (partialU D r) p*partialV D φ p +
      partialU D r p*partialU D (partialV D φ) p) +
    (partialU D (partialV D r) p*partialU D φ p +
      partialV D r p*partialU D (partialU D φ) p)) at hh
  linear_combination hh

/-- Graph node BNC09-04, : the two
first commutations, including (0,1), and all three second commutations on
the punctured source domain, with no closed-corner regularity premise. -/
theorem bnc0904_local_differential {uEdge η : ℝ} (hη : 0 < η) {r φ : ℝ × ℝ → ℝ}
    (hr : ContDiffOn ℝ 3 r (bncPuncturedQuadrant uEdge η))
    (hφ : ContDiffOn ℝ 3 φ (bncPuncturedQuadrant uEdge η))
    (hrpos : ∀ p ∈ bncPuncturedQuadrant uEdge η, 0 < r p)
    (hWave : ∀ p ∈ bncPuncturedQuadrant uEdge η,
      2*r p*partialU (bncPuncturedQuadrant uEdge η) (partialV (bncPuncturedQuadrant uEdge η) φ) p +
      partialU (bncPuncturedQuadrant uEdge η) r p*partialV (bncPuncturedQuadrant uEdge η) φ p +
      partialV (bncPuncturedQuadrant uEdge η) r p*partialU (bncPuncturedQuadrant uEdge η) φ p = 0) :
    let D := bncPuncturedQuadrant uEdge η
    let U := partialU D
    let V := partialV D
    let M := U (V φ)
    ∀ p ∈ D,
      (2*r p*U (V (V φ)) p = -U r p*V (V φ) p - 3*V r p*M p -
        U (V r) p*V φ p - V (V r) p*U φ p) ∧
      (2*r p*U (U (V φ)) p = -3*U r p*M p - V r p*U (U φ) p -
        U (U r) p*V φ p - U (V r) p*U φ p) ∧
      (2*r p*V (V M) p = -U r p*V (V (V φ)) p - 5*V r p*V M p + thirdSource02 D r φ p) ∧
      (2*r p*U (V M) p = -3*U r p*V M p - 3*V r p*U M p + thirdSource11 D r φ p) ∧
      (2*r p*U (U M) p = -5*U r p*U M p - V r p*U (U (U φ)) p + thirdSource20 D r φ p) := by
  have h01 := bnc0904_local01 hη hr hφ hWave
  have h2 := Bnc04d.bnc0904_local_differential hη hr hφ hrpos hWave
  dsimp only at h01 h2 ⊢
  intro p hp
  exact ⟨h01 p hp,bnc0904_commuted10_function
    (bnc0904_punctured_calculus uEdge hη).1 hr hφ hWave hp,h2 p hp⟩

end CriticalCollapse.Bnc04e
