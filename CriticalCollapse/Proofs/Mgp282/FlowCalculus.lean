module

public import CriticalCollapse.Proofs.Mgp282.StepCD
public import Mathlib.MeasureTheory.Function.Jacobian
public import Mathlib.LinearAlgebra.Basis.Fin

@[expose] public section
namespace CriticalCollapse.Mgp282
open Set MeasureTheory

/-- MASS-GAP L628: the straightening map `χ(s,x) = (s,ρ(s,x))`. -/
def flowMap (ρ : ℝ × ℝ → ℝ) : ℝ × ℝ → ℝ × ℝ := fun p => (p.1, ρ p)

/-- Graph node MG-PSI-REG#stepE (MASS-GAP L628–629): the determinant
of the differential of the straightening map is its radial label derivative. -/
lemma flowMap_det {V : Set (ℝ × ℝ)} {ρ : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (hV : UniqueDiffWithinAt ℝ V p) (hρ : DifferentiableWithinAt ℝ ρ V p) :
    (fderivWithin ℝ (flowMap ρ) V p).toLinearMap.det = partialV V ρ p := by
  have hd := (hasFDerivWithinAt_fst (𝕜 := ℝ) (p := p) (s := V)).prodMk
    hρ.hasFDerivWithinAt
  change LinearMap.det (fderivWithin ℝ (fun x => (x.1, ρ x)) V p).toLinearMap = _
  rw [hd.fderivWithin hV]
  rw [← LinearMap.det_toMatrix (Module.Basis.finTwoProd ℝ)]
  rw [Matrix.det_fin_two]
  simp [LinearMap.toMatrix_apply, Module.Basis.coe_finTwoProd_repr,
    Module.Basis.finTwoProd_zero, Module.Basis.finTwoProd_one, partialV]

/-- Graph node MG-PSI-REG#stepE (MASS-GAP L628–629): Liouville's
identity follows by differentiating the C² flow equation in its label.
All smoothness is within the indicated domains. -/
lemma flowMap_liouville_within {V U : Set (ℝ × ℝ)} {ρ gb : ℝ × ℝ → ℝ}
    (hu : UniqueDiffOn ℝ V) (_hU : UniqueDiffOn ℝ U)
    (hρ : ContDiffOn ℝ 2 ρ V) (hgb : ContDiffOn ℝ 1 gb U)
    (hmap : MapsTo (flowMap ρ) V U)
    (hflow : ∀ p ∈ V, partialU V ρ p = -(gb (flowMap ρ p)) / 2) :
    ∀ p ∈ V, p ∈ closure (interior V) → partialU V (partialV V ρ) p =
      -(1 / 2) * partialV U gb (flowMap ρ p) * partialV V ρ p := by
  intro p hp hpi
  have hρd := hρ.differentiableOn (by norm_num)
  have hdχ : HasFDerivWithinAt (flowMap ρ)
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).prod (fderivWithin ℝ ρ V p)) V p :=
    (hasFDerivWithinAt_fst (𝕜 := ℝ) (p := p) (s := V)).prodMk
      (hρd p hp).hasFDerivWithinAt
  have hc := ((hgb.differentiableOn (by norm_num) _ (hmap hp)).hasFDerivWithinAt.comp p
    hdχ hmap).const_smul (-(1 / 2 : ℝ))
  have he : EqOn (partialU V ρ) (fun q => -(gb (flowMap ρ q)) / 2) V := hflow
  have hc' := hc.congr (fun q hq => by
      change partialU V ρ q = -(1 / 2 : ℝ) * gb (flowMap ρ q)
      rw [he hq]; ring) (by
      change partialU V ρ p = -(1 / 2 : ℝ) * gb (flowMap ρ p)
      rw [he hp]; ring)
  rw [DoubleNull.partialU_partialV_comm hρ hu hp hpi]
  change partialV V (partialU V ρ) p = _
  unfold partialV
  rw [hc'.fderivWithin (hu p hp)]
  simp only [smul_apply, smul_eq_mul,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
    ContinuousLinearMap.coe_fst']
  rw [Calc.fderivWithin_eq_partials]
  simp [partialV]
  ring

/-- Graph node MG-PSI-REG#stepE (MASS-GAP L628–629): Liouville's
identity follows by differentiating the C² flow equation in its label.
All smoothness is within the indicated domains. -/
lemma flowMap_liouville {V U : Set (ℝ × ℝ)} {ρ gb : ℝ × ℝ → ℝ}
    (hV : IsOpen V) (_hU : UniqueDiffOn ℝ U)
    (hρ : ContDiffOn ℝ 2 ρ V) (hgb : ContDiffOn ℝ 1 gb U)
    (hmap : MapsTo (flowMap ρ) V U)
    (hflow : ∀ p ∈ V, partialU V ρ p = -(gb (flowMap ρ p)) / 2) :
    ∀ p ∈ V, partialU V (partialV V ρ) p =
      -(1 / 2) * partialV U gb (flowMap ρ p) * partialV V ρ p := by
  intro p hp
  exact flowMap_liouville_within hV.uniqueDiffOn _hU hρ hgb hmap hflow p hp
    (by simpa [hV.interior_eq] using subset_closure hp)

/-- Graph node MG-PSI-REG#stepE (MASS-GAP L632–633): change of variables
for an injective straightening chart with positive label derivative.
The formula applies to every real integrand, including the weak equation. -/
lemma flowMap_change_variables {V : Set (ℝ × ℝ)} {ρ : ℝ × ℝ → ℝ}
    (hV : MeasurableSet V) (hu : UniqueDiffOn ℝ V)
    (hρ : DifferentiableOn ℝ ρ V) (hinj : InjOn (flowMap ρ) V)
    (hJ : ∀ p ∈ V, 0 < partialV V ρ p) (F : ℝ × ℝ → ℝ) :
    (∫ q in flowMap ρ '' V, F q) =
      ∫ p in V, partialV V ρ p * F (flowMap ρ p) := by
  have hd : ∀ p ∈ V, HasFDerivWithinAt (flowMap ρ)
      (fderivWithin ℝ (flowMap ρ) V p) V p := fun p hp =>
    (differentiableWithinAt_fst.prodMk (hρ p hp)).hasFDerivWithinAt
  rw [integral_image_eq_integral_abs_det_fderiv_smul volume hV hd hinj]
  apply setIntegral_congr_fun hV
  intro p hp
  change |(fderivWithin ℝ (flowMap ρ) V p).toLinearMap.det| * F (flowMap ρ p) = _
  rw [flowMap_det (hu p hp) (hρ p hp), abs_of_pos (hJ p hp)]

end CriticalCollapse.Mgp282
