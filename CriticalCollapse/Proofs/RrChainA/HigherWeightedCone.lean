module

public import CriticalCollapse.Proofs.RrChainA.ClippedConeWeightedScalar
public import CriticalCollapse.Proofs.Ria279.C3PhiBoundaryContinuousSix

@[expose] public section
namespace CriticalCollapse.RrChainA
open Set DoubleNull GammaCe GarfExact NCData Ri211 Rij276

private theorem restrictedConeDerivative {D : Set (ℝ × ℝ)} {I : Set ℝ}
    {f : ℝ × ℝ → ℝ} {a t : ℝ} (hMap : MapsTo (fun z => (a,z)) I D)
    (hf : DifferentiableWithinAt ℝ f D (a,t)) :
    HasDerivWithinAt (fun z => f (a,z)) (partialV D f (a,t)) I t :=
  hf.hasFDerivWithinAt.comp_hasDerivWithinAt t
    ((hasDerivWithinAt_const t I a).prodMk (hasDerivWithinAt_id t I)) hMap

/-- Exact tangential scaling for the weighted scalar in Table T2-7
and T2-8. Restriction to the positive-radius cone permits ordinary
within-domain derivatives of the square root at both jet orders. -/
theorem r63b4_higherWeightedConeScaling {a b eps Λ c : ℝ}
    (D : NonCollapsingSolutionData a b eps Λ) (hD : D.domain ⊆ D0)
    (hE : D.domainEps ⊆ D0)
    (hd : HasCenterData D.domain (phiCenterLog c) D.OmegaSq D.radius D.phi) :
    let W := weightedScalar D.radius D.phi c
    let WE := weightedScalar D.radiusEps D.phiEps (cEps c eps)
    let V := partialV D.domain
    let VE := partialV D.domainEps
    ∀ t ∈ Ioc a b,
      VE (VE WE) (a,t) = (1-eps)*V (V W) (a,t) ∧
      VE (VE (VE WE)) (a,t) = (1-eps)*V (V (V W)) (a,t) := by
  intro W WE V VE
  have hMap : MapsTo (fun t : ℝ => (a,t)) (Ioc a b) D.domain :=
    fun t ht => D.cone t ⟨ht.1.le,ht.2⟩
  have hMapE : MapsTo (fun t : ℝ => (a,t)) (Ioc a b) D.domainEps :=
    fun t ht => D.coneEps t ⟨ht.1.le,ht.2⟩
  have hPos (t : ℝ) (ht : t ∈ Ioc a b) : 0 < D.radius (a,t) := by
    have hh := hd.1 _ (hMap ht)
    exact lt_of_le_of_ne hh.1 (fun eq => ht.1.ne (hh.2.mp eq.symm))
  have hRegular {S : Set (ℝ × ℝ)} {r φ : ℝ × ℝ → ℝ} {d : ℝ}
      (hS : S ⊆ D0) (hr : ContDiffOn ℝ 3 r S) (hφ : ContDiffOn ℝ 3 φ S)
      {p : ℝ × ℝ} (hp : p ∈ S) (hR : 0 < r p) :
      ContDiffWithinAt ℝ 3 (weightedScalar r φ d) S p :=
    ((hr p hp).sqrt hR.ne').mul ((hφ.sub
      (((garfExact_smooth d).2.of_le (by norm_num) : ContDiffOn ℝ 3 (phi d) D0).mono hS)) p hp)
  have hWB (t : ℝ) (ht : t ∈ Ioc a b) : ContDiffWithinAt ℝ 3 W D.domain (a,t) :=
    hRegular hD (D.solution.2.2.2.1.of_le (by norm_num)) D.solution.2.2.2.2.1 (hMap ht) (hPos t ht)
  have hWE (t : ℝ) (ht : t ∈ Ioc a b) : ContDiffWithinAt ℝ 3 WE D.domainEps (a,t) := by
    apply hRegular hE (D.solutionEps.2.2.2.1.of_le (by norm_num)) D.solutionEps.2.2.2.2.1 (hMapE ht)
    rw [D.radius_data t ⟨ht.1.le,ht.2⟩]
    exact hPos t ht
  have hVB (t : ℝ) (ht : t ∈ Ioc a b) : ContDiffWithinAt ℝ 2 (V W) D.domain (a,t) :=
    (hWB t ht).fderivWithin_right_apply contDiffWithinAt_const D.solution.2.1 (by norm_num) (hMap ht)
  have hVE (t : ℝ) (ht : t ∈ Ioc a b) : ContDiffWithinAt ℝ 2 (VE WE) D.domainEps (a,t) :=
    (hWE t ht).fderivWithin_right_apply contDiffWithinAt_const D.solutionEps.2.1 (by norm_num) (hMapE ht)
  have diffTrace {f fE : ℝ × ℝ → ℝ} {t : ℝ} (ht : t ∈ Ioc a b)
      (hf : DifferentiableWithinAt ℝ f D.domain (a,t))
      (hfE : DifferentiableWithinAt ℝ fE D.domainEps (a,t))
      (heq : EqOn (fun z => fE (a,z)) (fun z => (1-eps)*f (a,z)) (Ioc a b)) :
      VE fE (a,t) = (1-eps)*V f (a,t) :=
    (uniqueDiffOn_Ioc a b t ht).eq_deriv _
      (restrictedConeDerivative hMapE hfE)
      (((restrictedConeDerivative hMap hf).const_mul (1-eps)).congr_of_mem heq ht)
  have hScale1 : EqOn (fun t => VE WE (a,t)) (fun t => (1-eps)*V W (a,t)) (Ioc a b) :=
    fun t ht => r63b4_coneWeightedScalarScaling D hD hE ⟨ht.1.le,ht.2⟩ (hPos t ht)
  have hScale2 : EqOn (fun t => VE (VE WE) (a,t)) (fun t => (1-eps)*V (V W) (a,t)) (Ioc a b) :=
    fun t ht => diffTrace ht ((hVB t ht).differentiableWithinAt (by norm_num))
      ((hVE t ht).differentiableWithinAt (by norm_num)) hScale1
  intro t ht
  have hVVB : ContDiffWithinAt ℝ 1 (V (V W)) D.domain (a,t) :=
    (hVB t ht).fderivWithin_right_apply contDiffWithinAt_const D.solution.2.1 (by norm_num) (hMap ht)
  have hVVE : ContDiffWithinAt ℝ 1 (VE (VE WE)) D.domainEps (a,t) :=
    (hVE t ht).fderivWithin_right_apply contDiffWithinAt_const D.solutionEps.2.1 (by norm_num) (hMapE ht)
  exact ⟨hScale2 ht,diffTrace ht (hVVB.differentiableWithinAt one_ne_zero)
    (hVVE.differentiableWithinAt one_ne_zero) hScale2⟩

end CriticalCollapse.RrChainA
