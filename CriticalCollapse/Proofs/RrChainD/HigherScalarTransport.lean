module

public import CriticalCollapse.Proofs.RrChainD.IntegralJets

@[expose] public section
namespace CriticalCollapse.RrChainD
open Set Filter DoubleNull Rrx294
open scoped Topology

/-- Graph node STRIP2-G (STRIP2-CLOSE section 4.4): differentiate a
restarted horizontal transport once and extend to both outgoing edges.
Compact domination and every endpoint term are proved internally. -/
theorem strip2_horizontalIntegralOnce {uIn uEnd wEnd u w : ℝ}
    {f g : ℝ × ℝ → ℝ} (hu : uIn < uEnd) (hw : wEnd < 0)
    (hp : (u,w) ∈ strip2 uIn uEnd wEnd)
    (hf : ContDiffOn ℝ 1 f (strip2 uIn uEnd wEnd))
    (hg : ContDiffOn ℝ 1 g (strip2 uIn uEnd wEnd))
    (hder : ∀ q ∈ strip2 uIn uEnd wEnd, partialU (strip2 uIn uEnd wEnd) f q = g q) :
    let D := strip2 uIn uEnd wEnd
    partialV D f (u,w) = partialV D f (uEnd,w) -
      ∫ s in u..uEnd, partialV D g (s,w) := by
  let D := strip2 uIn uEnd wEnd
  have hD : UniqueDiffOn ℝ D := strip2_uniqueDiffOn hu hw
  have huI : u ∈ Icc uIn uEnd := ⟨hp.1,hp.2.1⟩
  have hEnd : uEnd ∈ Icc uIn uEnd := ⟨hu.le,le_rfl⟩
  have hfV : ContinuousOn (partialV D f) D :=
    (contDiffOn_partialV (n := 0) hf hD).continuousOn
  have hgV : ContinuousOn (partialV D g) D :=
    (contDiffOn_partialV (n := 0) hg hD).continuousOn
  have E0 : ∀ t ∈ Icc wEnd 0, f (u,t) = f (uEnd,t) - ∫ s in u..uEnd, g (s,t) := by
    intro t ht
    exact strip2_horizontalIntegral ⟨huI.1,huI.2,ht⟩
      (hf.differentiableOn (by norm_num)) hg.continuousOn hder
  have E1 : EqOn (fun t => partialV D f (u,t))
      (fun t => partialV D f (uEnd,t) - ∫ s in u..uEnd, partialV D g (s,t)) (Ioo wEnd 0) := by
    intro t ht
    have Hf := strip2_verticalHasDerivAt huI ht (hf.differentiableOn (by norm_num) _ ⟨huI.1,huI.2,ht.1.le,ht.2.le⟩)
    have He := strip2_verticalHasDerivAt hEnd ht (hf.differentiableOn (by norm_num) _ ⟨hEnd.1,hEnd.2,ht.1.le,ht.2.le⟩)
    have Hi := strip2_integralHasDerivAt hu hw huI ht hg
    have H := (He.sub Hi).congr_of_eventuallyEq (by
      filter_upwards [Ioo_mem_nhds ht.1 ht.2] with t' ht'
      exact E0 t' ⟨ht'.1.le,ht'.2.le⟩)
    exact Hf.unique H
  have hc1 : ContinuousOn (fun t => partialV D f (u,t)) (Icc wEnd 0) :=
    hfV.comp (continuousOn_const.prodMk continuousOn_id) (fun t ht => ⟨huI.1,huI.2,ht⟩)
  have hc2 : ContinuousOn (fun t => partialV D f (uEnd,t) - ∫ s in u..uEnd, partialV D g (s,t)) (Icc wEnd 0) :=
    (hfV.comp (continuousOn_const.prodMk continuousOn_id) (fun t ht => ⟨hEnd.1,hEnd.2,ht⟩)).sub
      (strip2_integralContinuousOn huI hgV)
  exact E1.of_subset_closure hc1 hc2 Ioo_subset_Icc_self
    (by rw [closure_Ioo hw.ne]) ⟨hp.2.2.1,hp.2.2.2⟩

/-- Graph node STRIP2-G (STRIP2-CLOSE sections 4.4--4.5): first two
outgoing derivatives of the square root of the positive radius. Both
identities use the actual frozen within-domain derivatives. -/
theorem strip2G_sqrtRadiusJets {Λ : ℝ} {D : Set (ℝ × ℝ)}
    {Ω r φ : ℝ × ℝ → ℝ} (hsol : IsDoubleNullSolution 3 Λ D Ω r φ)
    (hrpos : ∀ q ∈ D, 0 < r q) {p : ℝ × ℝ} (hp : p ∈ D) :
    let V := partialV D
    V (fun q => Real.sqrt (r q)) p = V r p/(2*Real.sqrt (r p)) ∧
    V (V (fun q => Real.sqrt (r q))) p =
      V (V r) p/(2*Real.sqrt (r p)) - (V r p)^2/(4*(Real.sqrt (r p))^3) := by
  let V := partialV D
  let S := fun q => Real.sqrt (r q)
  have hD := hsol.2.1
  have hr := hsol.2.2.2.1
  have hS : ContDiffOn ℝ 4 S D := hr.sqrt (fun q hq => (hrpos q hq).ne')
  have E : EqOn (V S) (fun q => V r q/(2*S q)) D := by
    intro q hq
    have H := (hr.differentiableOn (by norm_num) q hq).hasFDerivWithinAt.sqrt (hrpos q hq).ne'
    have e := partialV_eq_of_hasFDerivWithinAt H (hD q hq)
    simpa [V, S, partialV, div_eq_mul_inv, mul_comm] using e
  have dr := hr.differentiableOn (by norm_num) p hp
  have drV := (contDiffOn_partialV (n := 3) hr hD).differentiableOn (by norm_num) p hp
  have dS := hS.differentiableOn (by norm_num) p hp
  have hSne : S p ≠ 0 := (Real.sqrt_pos.mpr (hrpos p hp)).ne'
  have eInv : V (fun q => (S q)⁻¹) p = -(S p)⁻¹^2*V S p := by
    have H := (hasFDerivAt_inv' hSne).comp_hasFDerivWithinAt p dS.hasFDerivWithinAt
    have HH := congrArg (fun L : (ℝ × ℝ) →L[ℝ] ℝ => L (0,1)) (H.fderivWithin (hD p hp))
    simpa [V, partialV, Function.comp_def, pow_two, mul_comm, mul_left_comm, mul_assoc] using HH
  dsimp only [V] at E eInv
  refine ⟨E hp,?_⟩
  have H := partialV_congr E hp
  have ee : (fun q => V r q/(2*S q)) = (fun q => (1/2 : ℝ)*(V r q*(S q)⁻¹)) := by
    funext q
    ring
  rw [ee, GT03.partialV_const_mul (g := fun q => V r q*(S q)⁻¹) (1/2 : ℝ) (hD p hp) (drV.mul (dS.inv hSne)),
    partialV_mul (f := V r) (g := fun q => (S q)⁻¹) (hD p hp) drV (dS.inv hSne), eInv, E hp] at H
  dsimp only [V,S] at H ⊢
  dsimp only [S] at hSne
  field_simp [hSne] at H ⊢
  nlinarith only [H]

/-- Graph node STRIP2-G (STRIP2-CLOSE section 4.4): exact integrated
G3 transport for the differentiated square-root scalar. The initial
outgoing datum is retained and differentiation under the integral is
justified from the actual C3/C4 solution. -/
theorem strip2G_scalarSecondIntegral {Λ uIn uEnd wEnd u w : ℝ}
    {Ω r φ : ℝ × ℝ → ℝ} (hu : uIn < uEnd) (hw : wEnd < 0)
    (hsol : IsDoubleNullSolution 3 Λ (strip2 uIn uEnd wEnd) Ω r φ)
    (hrpos : ∀ q ∈ strip2 uIn uEnd wEnd, 0 < r q)
    (hp : (u,w) ∈ strip2 uIn uEnd wEnd) :
    let D := strip2 uIn uEnd wEnd
    let V := partialV D
    let U := partialU D
    let S := fun q => Real.sqrt (r q)
    V (fun q => S q*V φ q) (u,w) = V (fun q => S q*V φ q) (uEnd,w) -
      ∫ s in u..uEnd, V (fun q => -(V r q*U φ q)/(2*S q)) (s,w) := by
  let D := strip2 uIn uEnd wEnd
  obtain ⟨hf,_,hr⟩ := strip2G_regularity hsol
  have hS : ContDiffOn ℝ 2 (fun q => Real.sqrt (r q)) D :=
    (hr.of_le (by norm_num)).sqrt (fun q hq => (hrpos q hq).ne')
  have hfv : ContDiffOn ℝ 2 (partialV D φ) D := contDiffOn_partialV (n := 2) hf hsol.2.1
  have hfu : ContDiffOn ℝ 2 (partialU D φ) D := contDiffOn_partialU (n := 2) hf hsol.2.1
  have hrv : ContDiffOn ℝ 2 (partialV D r) D :=
    (contDiffOn_partialV (n := 3) hr hsol.2.1).of_le (by norm_num)
  have hg : ContDiffOn ℝ 2 (fun q => -(partialV D r q*partialU D φ q)/(2*Real.sqrt (r q))) D :=
    (hrv.mul hfu).neg.div (contDiffOn_const.mul hS)
      (fun q hq => mul_ne_zero (by norm_num) (Real.sqrt_pos.mpr (hrpos q hq)).ne')
  exact strip2_horizontalIntegralOnce hu hw hp ((hS.mul hfv).of_le (by norm_num))
    (hg.of_le (by norm_num)) (fun q hq => strip2G_scalarSqrtTransport hsol hq (hrpos q hq))

/-- Graph node STRIP2-G (STRIP2-CLOSE section 4.5): the exact G4-phi
transport after two outgoing differentiations. All four edges and corners
are included, with the full differentiated initial term. The source has
only the derivatives licensed by a C3 scalar and C4 radius. -/
theorem strip2G_scalarThirdIntegral {Λ uIn uEnd wEnd u w : ℝ}
    {Ω r φ : ℝ × ℝ → ℝ} (hu : uIn < uEnd) (hw : wEnd < 0)
    (hsol : IsDoubleNullSolution 3 Λ (strip2 uIn uEnd wEnd) Ω r φ)
    (hrpos : ∀ q ∈ strip2 uIn uEnd wEnd, 0 < r q)
    (hp : (u,w) ∈ strip2 uIn uEnd wEnd) :
    let D := strip2 uIn uEnd wEnd
    let V := partialV D
    let U := partialU D
    let S := fun q => Real.sqrt (r q)
    V (V (fun q => S q*V φ q)) (u,w) = V (V (fun q => S q*V φ q)) (uEnd,w) -
      ∫ s in u..uEnd, V (V (fun q => -(V r q*U φ q)/(2*S q))) (s,w) := by
  let D := strip2 uIn uEnd wEnd
  obtain ⟨hf,_,hr⟩ := strip2G_regularity hsol
  have hS : ContDiffOn ℝ 2 (fun q => Real.sqrt (r q)) D :=
    (hr.of_le (by norm_num)).sqrt (fun q hq => (hrpos q hq).ne')
  have hfv : ContDiffOn ℝ 2 (partialV D φ) D := contDiffOn_partialV (n := 2) hf hsol.2.1
  have hfu : ContDiffOn ℝ 2 (partialU D φ) D := contDiffOn_partialU (n := 2) hf hsol.2.1
  have hrv : ContDiffOn ℝ 2 (partialV D r) D :=
    (contDiffOn_partialV (n := 3) hr hsol.2.1).of_le (by norm_num)
  have hg : ContDiffOn ℝ 2 (fun q => -(partialV D r q*partialU D φ q)/(2*Real.sqrt (r q))) D :=
    (hrv.mul hfu).neg.div (contDiffOn_const.mul hS)
      (fun q hq => mul_ne_zero (by norm_num) (Real.sqrt_pos.mpr (hrpos q hq)).ne')
  exact strip2_horizontalIntegralTwice hu hw hp (hS.mul hfv) hg
    (fun q hq => strip2G_scalarSqrtTransport hsol hq (hrpos q hq))

end CriticalCollapse.RrChainD
