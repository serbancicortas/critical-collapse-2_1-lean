module

public import CriticalCollapse.Proofs.RrChainD.HigherScalarTransport

@[expose] public section
namespace CriticalCollapse.RrChainD
open Set DoubleNull Rrx294

/-- Graph node STRIP2-G (STRIP2-CLOSE section 4.4): the differentiated
square-root scalar is the second scalar jet plus its exact radius term. -/
theorem strip2G_scalarSecondJet {Λ : ℝ} {D : Set (ℝ × ℝ)}
    {Ω r φ : ℝ × ℝ → ℝ} (hsol : IsDoubleNullSolution 3 Λ D Ω r φ)
    (hrpos : ∀ q ∈ D, 0 < r q) {p : ℝ × ℝ} (hp : p ∈ D) :
    partialV D (fun q => Real.sqrt (r q)*partialV D φ q) p =
      Real.sqrt (r p)*partialV D (partialV D φ) p+
      partialV D r p*partialV D φ p/(2*Real.sqrt (r p)) := by
  have hr := hsol.2.2.2.1
  have hf := hsol.2.2.2.2.1
  have ds := (hr.differentiableOn (by norm_num) p hp).sqrt (hrpos p hp).ne'
  have df := (contDiffOn_partialV (n := 2) hf hsol.2.1).differentiableOn (by norm_num) p hp
  rw [partialV_mul (hsol.2.1 p hp) ds df, (strip2G_sqrtRadiusJets hsol hrpos hp).1]
  ring

/-- Graph node STRIP2-G (STRIP2-CLOSE section 4.5): the twice
outgoing-differentiated square-root scalar has the complete third-order
jet expansion, with both radius correction terms. -/
theorem strip2G_scalarThirdJet {Λ : ℝ} {D : Set (ℝ × ℝ)}
    {Ω r φ : ℝ × ℝ → ℝ} (hsol : IsDoubleNullSolution 3 Λ D Ω r φ)
    (hrpos : ∀ q ∈ D, 0 < r q) {p : ℝ × ℝ} (hp : p ∈ D) :
    let V := partialV D
    V (V (fun q => Real.sqrt (r q)*V φ q)) p =
      Real.sqrt (r p)*V (V (V φ)) p+V r p/Real.sqrt (r p)*V (V φ) p+
      (V (V r) p/(2*Real.sqrt (r p))-(V r p)^2/(4*(Real.sqrt (r p))^3))*V φ p := by
  have hr := hsol.2.2.2.1
  have hf := hsol.2.2.2.2.1
  have hs : ContDiffOn ℝ 2 (fun q => Real.sqrt (r q)) D :=
    (hr.of_le (by norm_num)).sqrt (fun q hq => (hrpos q hq).ne')
  have hfV := contDiffOn_partialV (n := 2) hf hsol.2.1
  have H := strip2_secondVProduct hsol.2.1 hs hfV hp
  rw [(strip2G_sqrtRadiusJets hsol hrpos hp).1,
    (strip2G_sqrtRadiusJets hsol hrpos hp).2] at H
  dsimp only at H ⊢
  linear_combination H

/-- Graph nodes STRIP2-G/STRIP2-J (STRIP2-CLOSE sections 4.5/5.2):
the outgoing derivative of the scalar wave equation gives the full mixed
third jet with coefficient three. The radius source is the actual null
radius equation, and all commutations hold on the closed strip. -/
theorem strip2G_scalarMixedThird {Λ uIn uEnd wEnd : ℝ}
    {Ω r φ : ℝ × ℝ → ℝ} (hu : uIn < uEnd) (hw : wEnd < 0)
    (hsol : IsDoubleNullSolution 3 Λ (strip2 uIn uEnd wEnd) Ω r φ)
    {p : ℝ × ℝ} (hp : p ∈ strip2 uIn uEnd wEnd) :
    let D := strip2 uIn uEnd wEnd
    let U := partialU D
    let V := partialV D
    2*r p*U (V (V φ)) p =
      -(Λ/2)*Ω p*r p*V φ p-U r p*V (V φ) p-
      V (V r) p*U φ p-3*V r p*U (V φ) p := by
  let D := strip2 uIn uEnd wEnd
  let U := partialU D
  let V := partialV D
  have hD := hsol.2.1
  obtain ⟨hf,_,hr⟩ := strip2G_regularity hsol
  have hfU := contDiffOn_partialU (n := 2) hf hD
  have hfV := contDiffOn_partialV (n := 2) hf hD
  have hfUV := contDiffOn_partialU (n := 1) hfV hD
  have hrU := contDiffOn_partialU (n := 3) hr hD
  have hrV := contDiffOn_partialV (n := 3) hr hD
  have dr := hr.differentiableOn (by norm_num) p hp
  have drU := hrU.differentiableOn (by norm_num) p hp
  have drV := hrV.differentiableOn (by norm_num) p hp
  have dfU := hfU.differentiableOn (by norm_num) p hp
  have dfV := hfV.differentiableOn (by norm_num) p hp
  have dfUV := hfUV.differentiableOn (by norm_num) p hp
  have E : EqOn (fun q => 2*(r q*U (V φ) q))
      (fun q => (-1)*(U r q*V φ q+V r q*U φ q)) D := by
    intro q hq
    have H := (hsol.2.2.2.2.2.2 q hq).1
    dsimp only [U,V]
    linarith only [H]
  have H := partialV_congr E hp
  rw [GT03.partialV_const_mul (g := fun q => r q*U (V φ) q) 2 (hD p hp) (dr.mul dfUV),
    GT03.partialV_const_mul (g := fun q => U r q*V φ q+V r q*U φ q) (-1) (hD p hp)
      ((drU.mul dfV).add (drV.mul dfU)),
    partialV_mul (f := r) (g := U (V φ)) (hD p hp) dr dfUV,
    partialV_add (f := fun q => U r q*V φ q) (g := fun q => V r q*U φ q)
      (hD p hp) (drU.mul dfV) (drV.mul dfU),
    partialV_mul (f := U r) (g := V φ) (hD p hp) drU dfV,
    partialV_mul (f := V r) (g := U φ) (hD p hp) drV dfU] at H
  have hpi : p ∈ closure (interior D) := by rwa [strip2_closureInterior hu hw]
  have C1 := partialU_partialV_comm (hf.of_le (by norm_num) : ContDiffOn ℝ 2 φ D) hD hp hpi
  have C2 := partialU_partialV_comm hfV hD hp hpi
  have C3 := partialU_partialV_comm (hr.of_le (by norm_num) : ContDiffOn ℝ 2 r D) hD hp hpi
  have R := (hsol.2.2.2.2.2.2 p hp).2.1
  dsimp only [U,V] at H ⊢
  rw [← C1, ← C2, ← C3] at H
  dsimp only [D] at H R ⊢
  linear_combination H - (partialV D φ p)/2*R

/-- Graph node STRIP2-G (STRIP2-CLOSE section 4.4): the full outgoing
derivative of the scalar source, with the one-sided Schwarz commutation
justified on all closed edges. -/
theorem strip2G_scalarSecondSource {Λ uIn uEnd wEnd : ℝ}
    {Ω r φ : ℝ × ℝ → ℝ} (hu : uIn < uEnd) (hw : wEnd < 0)
    (hsol : IsDoubleNullSolution 3 Λ (strip2 uIn uEnd wEnd) Ω r φ)
    (hrpos : ∀ q ∈ strip2 uIn uEnd wEnd, 0 < r q)
    {p : ℝ × ℝ} (hp : p ∈ strip2 uIn uEnd wEnd) :
    let D := strip2 uIn uEnd wEnd
    let U := partialU D
    let V := partialV D
    let S := fun q => Real.sqrt (r q)
    V (fun q => -(V r q*U φ q)/(2*S q)) p =
      -(V (V r) p*U φ p)/(2*S p)-V r p*U (V φ) p/(2*S p)+
        (V r p)^2*U φ p/(4*(S p)^3) := by
  let D := strip2 uIn uEnd wEnd
  let U := partialU D
  let V := partialV D
  let S := fun q => Real.sqrt (r q)
  have hD := hsol.2.1
  obtain ⟨hf,_,hr⟩ := strip2G_regularity hsol
  have dR := (contDiffOn_partialV (n := 3) hr hD).differentiableOn (by norm_num) p hp
  have dF := (contDiffOn_partialU (n := 2) hf hD).differentiableOn (by norm_num) p hp
  have dS := (hr.differentiableOn (by norm_num) p hp).sqrt (hrpos p hp).ne'
  have hS : S p ≠ 0 := (Real.sqrt_pos.mpr (hrpos p hp)).ne'
  have eInv : partialV D (fun q => (S q)⁻¹) p = -(S p)⁻¹^2*partialV D S p := by
    have H := (hasFDerivAt_inv' hS).comp_hasFDerivWithinAt p dS.hasFDerivWithinAt
    have HH := congrArg (fun L : (ℝ × ℝ) →L[ℝ] ℝ => L (0,1)) (H.fderivWithin (hD p hp))
    simpa [partialV, Function.comp_def, pow_two, mul_comm, mul_left_comm, mul_assoc] using HH
  have ee : (fun q => -(V r q*U φ q)/(2*S q)) =
      (fun q => (-1/2 : ℝ)*((V r q*U φ q)*(S q)⁻¹)) := by funext q; ring
  dsimp only
  rw [ee, GT03.partialV_const_mul (g := fun q => (V r q*U φ q)*(S q)⁻¹) (-1/2 : ℝ)
    (hD p hp) ((dR.mul dF).mul (dS.inv hS)),
    partialV_mul (f := fun q => V r q*U φ q) (g := fun q => (S q)⁻¹)
      (hD p hp) (dR.mul dF) (dS.inv hS),
    partialV_mul (f := V r) (g := U φ) (hD p hp) dR dF, eInv,
    (strip2G_sqrtRadiusJets hsol hrpos hp).1]
  have HC := partialU_partialV_comm (hf.of_le (by norm_num) : ContDiffOn ℝ 2 φ D) hD hp
    (by rwa [strip2_closureInterior hu hw])
  dsimp only [U,V,S] at HC hS ⊢
  rw [← HC]
  field_simp [hS]
  ring

end CriticalCollapse.RrChainD
