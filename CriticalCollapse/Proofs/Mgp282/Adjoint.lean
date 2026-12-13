module

public import CriticalCollapse.Proofs.Mgp282.FlowCalculus

@[expose] public section
namespace CriticalCollapse.Mgp282
open Set

/-- Graph node MG-PSI-REG#stepE (MASS-GAP L632): differentiating a
C¹ test pulled along the flow gives its incoming null derivative. -/
lemma flowMap_test_partial {V U : Set (ℝ × ℝ)} {ρ gb θ : ℝ × ℝ → ℝ}
    (hu : UniqueDiffOn ℝ V) (hρ : DifferentiableOn ℝ ρ V)
    (hθ : DifferentiableOn ℝ θ U) (hm : MapsTo (flowMap ρ) V U)
    (hf : ∀ p ∈ V, partialU V ρ p = -(gb (flowMap ρ p)) / 2) :
    ∀ p ∈ V, partialU V (θ ∘ flowMap ρ) p =
      partialU U θ (flowMap ρ p) - gb (flowMap ρ p) / 2 * partialV U θ (flowMap ρ p) := by
  intro p hp
  have hdχ := (hasFDerivWithinAt_fst (𝕜 := ℝ) (p := p) (s := V)).prodMk
    (hρ p hp).hasFDerivWithinAt
  have hd := (hθ _ (hm hp)).hasFDerivWithinAt.comp p hdχ hm
  unfold partialU
  rw [hd.fderivWithin (hu p hp)]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
    ContinuousLinearMap.coe_fst']
  change fderivWithin ℝ θ U (flowMap ρ p) (1,partialU V ρ p) = _
  rw [hf p hp, Calc.fderivWithin_eq_partials]
  simp [partialU, partialV]
  ring

/-- Graph node MG-PSI-REG#stepE (MASS-GAP L632): the Jacobian exactly
cancels the divergence term in the formal adjoint. This is the pointwise
identity used before changing variables in the weak transport equation. -/
lemma flowMap_adjoint {V U : Set (ℝ × ℝ)} {ρ gb θ : ℝ × ℝ → ℝ}
    (hV : IsOpen V) (hU : UniqueDiffOn ℝ U)
    (hρ : ContDiffOn ℝ 2 ρ V) (hgb : ContDiffOn ℝ 1 gb U)
    (hθ : DifferentiableOn ℝ θ U) (hm : MapsTo (flowMap ρ) V U)
    (hf : ∀ p ∈ V, partialU V ρ p = -(gb (flowMap ρ p)) / 2) :
    ∀ p ∈ V,
      (-partialU U θ (flowMap ρ p) + gb (flowMap ρ p) / 2 *
        partialV U θ (flowMap ρ p) + partialV U gb (flowMap ρ p) / 2 * θ (flowMap ρ p)) *
          partialV V ρ p =
      -partialU V (fun q => θ (flowMap ρ q) * partialV V ρ q) p := by
  intro p hp
  have hu : UniqueDiffOn ℝ V := hV.uniqueDiffOn
  have hρd := hρ.differentiableOn (by norm_num)
  have hJ := (DoubleNull.contDiffOn_partialV (n := 1) hρ hu).differentiableOn (by norm_num)
  have hχd : DifferentiableOn ℝ (flowMap ρ) V := fun q hq =>
    differentiableWithinAt_fst.prodMk (hρd q hq)
  have hcomp := hθ.comp hχd hm
  have he := (hcomp p hp).hasFDerivWithinAt.mul (hJ p hp).hasFDerivWithinAt
  have heval : partialU V (fun q => θ (flowMap ρ q) * partialV V ρ q) p =
      θ (flowMap ρ p) * partialU V (partialV V ρ) p +
        partialV V ρ p * partialU V (θ ∘ flowMap ρ) p := by
    change fderivWithin ℝ ((θ ∘ flowMap ρ) * partialV V ρ) V p (1,0) = _
    rw [he.fderivWithin (hu p hp)]
    rfl
  rw [heval]
  rw [flowMap_test_partial hu hρd hθ hm hf p hp,
    flowMap_liouville hV hU hρ hgb hm hf p hp]
  ring

end CriticalCollapse.Mgp282
