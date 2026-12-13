module

public import CriticalCollapse.Proofs.RrChainD.ScalarHigherJets

@[expose] public section
namespace CriticalCollapse.RrChainD
open Set DoubleNull Rrx294

/-- Graph node STRIP2-G (STRIP2-CLOSE section 4.5): the first two
outgoing derivatives of the inverse square root of the positive radius,
with derivatives taken within the original closed domain. -/
theorem strip2G_inverseSqrtJets {Λ : ℝ} {D : Set (ℝ × ℝ)}
    {Ω r φ : ℝ × ℝ → ℝ} (hsol : IsDoubleNullSolution 3 Λ D Ω r φ)
    (hrpos : ∀ q ∈ D, 0 < r q) {p : ℝ × ℝ} (hp : p ∈ D) :
    let V := partialV D
    let S := fun q => Real.sqrt (r q)
    V (fun q => (S q)⁻¹) p = -V r p/(2*(S p)^3) ∧
    V (V (fun q => (S q)⁻¹)) p =
      -V (V r) p/(2*(S p)^3)+3*(V r p)^2/(4*(S p)^5) := by
  let V := partialV D
  let S := fun q => Real.sqrt (r q)
  let I := fun q => (S q)⁻¹
  have hD := hsol.2.1
  have hS : ContDiffOn ℝ 2 S D :=
    (hsol.2.2.2.1.of_le (by norm_num)).sqrt (fun q hq => (hrpos q hq).ne')
  have hI : ContDiffOn ℝ 2 I D := hS.inv (fun q hq => (Real.sqrt_pos.mpr (hrpos q hq)).ne')
  have hn : S p ≠ 0 := (Real.sqrt_pos.mpr (hrpos p hp)).ne'
  have eI : V I p = -(S p)⁻¹^2*V S p := by
    have H := (hasFDerivAt_inv' hn).comp_hasFDerivWithinAt p
      (hS.differentiableOn (by norm_num) p hp).hasFDerivWithinAt
    have HH := congrArg (fun L : (ℝ × ℝ) →L[ℝ] ℝ => L (0,1)) (H.fderivWithin (hD p hp))
    simpa [V,I,partialV,Function.comp_def,pow_two,mul_comm,mul_left_comm,mul_assoc] using HH
  have E0 : EqOn (fun q => S q*I q) (fun _ => 1) D := by
    intro q hq
    exact mul_inv_cancel₀ (Real.sqrt_pos.mpr (hrpos q hq)).ne'
  have E1 : EqOn (V (fun q => S q*I q)) (fun _ => 0) D := by
    intro q hq
    rw [show V (fun q => S q*I q) q = V (fun _ => 1) q from partialV_congr E0 hq]
    simp [V,partialV]
  have E2 : V (V (fun q => S q*I q)) p = 0 := by
    rw [show V (V (fun q => S q*I q)) p = V (fun _ => 0) p from partialV_congr E1 hp]
    simp [V,partialV]
  have H := strip2_secondVProduct hD hS hI hp
  change V (V (fun q => S q*I q)) p = V (V S) p*I p+2*V S p*V I p+S p*V (V I) p at H
  have HS := strip2G_sqrtRadiusJets hsol hrpos hp
  change V S p = V r p/(2*S p) ∧
    V (V S) p = V (V r) p/(2*S p)-(V r p)^2/(4*(S p)^3) at HS
  rw [E2,HS.1,HS.2,eI,HS.1] at H
  rw [show I p = (S p)⁻¹ from rfl] at H
  rw [HS.1] at eI
  dsimp only
  change V I p = -V r p/(2*(S p)^3) ∧
    V (V I) p = -V (V r) p/(2*(S p)^3)+3*(V r p)^2/(4*(S p)^5)
  constructor
  · rw [eI]
    field_simp [hn]
  · field_simp [hn] at H ⊢
    nlinarith only [H]

/-- Graph node STRIP2-G (STRIP2-CLOSE section 4.5): the complete
twice differentiated scalar source. All six Leibniz products and their
coefficients are retained; the mixed jets are within-domain jets on
every edge of the closed strip. -/
theorem strip2G_scalarThirdSource {Λ uIn uEnd wEnd : ℝ}
    {Ω r φ : ℝ × ℝ → ℝ} (hu : uIn < uEnd) (hw : wEnd < 0)
    (hsol : IsDoubleNullSolution 3 Λ (strip2 uIn uEnd wEnd) Ω r φ)
    (hrpos : ∀ q ∈ strip2 uIn uEnd wEnd, 0 < r q)
    {p : ℝ × ℝ} (hp : p ∈ strip2 uIn uEnd wEnd) :
    let D := strip2 uIn uEnd wEnd
    let U := partialU D
    let V := partialV D
    let S := Real.sqrt (r p)
    V (V (fun q => -(V r q*U φ q)/(2*Real.sqrt (r q)))) p =
      -V (V (V r)) p*U φ p/(2*S)-V (V r) p*U (V φ) p/S-
      V r p*U (V (V φ)) p/(2*S)+
      3*V r p*V (V r) p*U φ p/(4*S^3)+
      (V r p)^2*U (V φ) p/(2*S^3)-
      3*(V r p)^3*U φ p/(8*S^5) := by
  let D := strip2 uIn uEnd wEnd
  let U := partialU D
  let V := partialV D
  let A := V r
  let B := U φ
  let I := fun q => (Real.sqrt (r q))⁻¹
  have hD := hsol.2.1
  obtain ⟨hf,_,hr⟩ := strip2G_regularity hsol
  have hA : ContDiffOn ℝ 2 A D := (contDiffOn_partialV (n := 3) hr hD).of_le (by norm_num)
  have hB : ContDiffOn ℝ 2 B D := contDiffOn_partialU (n := 2) hf hD
  have hI : ContDiffOn ℝ 2 I D :=
    ((hr.of_le (by norm_num)).sqrt (fun q hq => (hrpos q hq).ne')).inv
      (fun q hq => (Real.sqrt_pos.mpr (hrpos q hq)).ne')
  have ee : (fun q => -(V r q*U φ q)/(2*Real.sqrt (r q))) =
      (fun q => (-1/2 : ℝ)*((A q*B q)*I q)+0*I q) := by funext q; dsimp [A,B,I]; ring
  dsimp only
  rw [ee,strip2_secondVLinear hD (hA.mul hB |>.mul hI) hI hp (-1/2 : ℝ) 0,
    strip2_secondVProduct hD (hA.mul hB) hI hp,
    strip2_secondVProduct hD hA hB hp,
    partialV_mul (hD p hp) (hA.differentiableOn (by norm_num) p hp)
      (hB.differentiableOn (by norm_num) p hp)]
  have HI := strip2G_inverseSqrtJets hsol hrpos hp
  have Hc1 : EqOn (V B) (U (V φ)) D := by
    intro q hq
    exact (partialU_partialV_comm (hf.of_le (by norm_num) : ContDiffOn ℝ 2 φ D) hD hq
      (by rwa [strip2_closureInterior hu hw])).symm
  have Hc2 := partialU_partialV_comm (contDiffOn_partialV (n := 2) hf hD) hD hp
    (by rwa [strip2_closureInterior hu hw])
  have HC : V (V B) p = U (V (V φ)) p := (partialV_congr Hc1 hp).trans Hc2.symm
  change V I p = _ ∧ V (V I) p = _ at HI
  dsimp only [V,D] at HI HC Hc1
  rw [HI.1,HI.2,HC,Hc1 hp]
  dsimp only [A,B,I,V,U,D]
  have hn : Real.sqrt (r p) ≠ 0 := (Real.sqrt_pos.mpr (hrpos p hp)).ne'
  field_simp [hn]
  ring

/-- Graph node STRIP2-G (STRIP2-CLOSE section 4.5): eliminate both
mixed scalar jets from the third-scalar transport source by the wave
equation and its differentiated equation. This seven-term identity uses
only G0--G3 and the third radius jet, avoiding any higher scalar input. -/
theorem strip2G_scalarThirdSourceReduced {Λ uIn uEnd wEnd : ℝ}
    {Ω r φ : ℝ × ℝ → ℝ} (hu : uIn < uEnd) (hw : wEnd < 0)
    (hsol : IsDoubleNullSolution 3 Λ (strip2 uIn uEnd wEnd) Ω r φ)
    (hrpos : ∀ q ∈ strip2 uIn uEnd wEnd, 0 < r q)
    {p : ℝ × ℝ} (hp : p ∈ strip2 uIn uEnd wEnd) :
    let D := strip2 uIn uEnd wEnd
    let U := partialU D
    let V := partialV D
    let S := Real.sqrt (r p)
    V (V (fun q => -(V r q*U φ q)/(2*Real.sqrt (r q)))) p =
      -V (V (V r)) p*U φ p/(2*S)+
      V (V r) p*U r p*V φ p/(2*S^3)+
      Λ*V r p*Ω p*V φ p/(8*S)+
      V r p*U r p*V (V φ) p/(4*S^3)+
      3*V r p*V (V r) p*U φ p/(2*S^3)-
      5*(V r p)^2*U r p*V φ p/(8*S^5)-
      (V r p)^3*U φ p/S^5 := by
  let D := strip2 uIn uEnd wEnd
  let U := partialU D
  let V := partialV D
  have hrn : r p ≠ 0 := (hrpos p hp).ne'
  have hS : Real.sqrt (r p) ≠ 0 := (Real.sqrt_pos.mpr (hrpos p hp)).ne'
  have H1 := (hsol.2.2.2.2.2.2 p hp).1
  have E1 : U (V φ) p = -(U r p*V φ p+V r p*U φ p)/(2*r p) := by
    apply (eq_div_iff (mul_ne_zero (by norm_num) hrn)).mpr
    dsimp only [U,V,D] at *
    linarith only [H1]
  have H2 := strip2G_scalarMixedThird hu hw hsol hp
  have E2 : U (V (V φ)) p =
      (-(Λ/2)*Ω p*r p*V φ p-U r p*V (V φ) p-
        V (V r) p*U φ p-3*V r p*U (V φ) p)/(2*r p) := by
    apply (eq_div_iff (mul_ne_zero (by norm_num) hrn)).mpr
    dsimp only at H2
    change 2*r p*U (V (V φ)) p = _ at H2
    linarith only [H2]
  dsimp only
  rw [strip2G_scalarThirdSource hu hw hsol hrpos hp]
  dsimp only [U,V,D] at E1 E2
  rw [E2,E1]
  rw [show r p = (Real.sqrt (r p))^2 from (Real.sq_sqrt (hrpos p hp).le).symm]
  rw [Real.sqrt_sq (Real.sqrt_nonneg (r p))]
  field_simp [hS]
  ring

end CriticalCollapse.RrChainD
