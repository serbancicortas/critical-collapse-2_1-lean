module

public import CriticalCollapse.Proofs.Mgp282.TransportBoundary

@[expose] public section
namespace CriticalCollapse.Mgp282
open Set

/-- Graph node MG-H1#transport (MASS-GAP L379): restriction of a
classical Bondi field to a source incoming generator, defined by the
null tangent `(1,-gamma-bar/2)`, has derivative n(f). -/
lemma incoming_generator_derivative {U : Set (ℝ × ℝ)} {I : Set ℝ}
    {f gb : ℝ × ℝ → ℝ} {χ : ℝ → ℝ × ℝ} {s : ℝ}
    (hf : DifferentiableWithinAt ℝ f U (χ s))
    (hχ : HasDerivWithinAt χ (1, -(gb (χ s)) / 2) I s) (hmap : MapsTo χ I U) :
    HasDerivWithinAt (fun t => f (χ t))
      (partialU U f (χ s) - gb (χ s) / 2 * partialV U f (χ s)) I s := by
  have hd := hf.hasFDerivWithinAt.comp_hasDerivWithinAt s hχ hmap
  have he : fderivWithin ℝ f U (χ s) (1, -(gb (χ s)) / 2) =
      partialU U f (χ s) - gb (χ s) / 2 * partialV U f (χ s) := by
    rw [Calc.fderivWithin_eq_partials]
    simp only [add_apply, smul_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', smul_eq_mul]
    ring
  rw [he] at hd
  exact hd

/-- Graph node MG-H1#transport (MASS-GAP L379): the exact product
transport formula with the Jacobian ODE, before substituting the ψ identity. -/
lemma generator_energy_product {U : Set (ℝ × ℝ)} {I : Set ℝ}
    {g gb : ℝ × ℝ → ℝ} {χ : ℝ → ℝ × ℝ} {v : ℝ → ℝ} {s : ℝ}
    (hg : DifferentiableWithinAt ℝ g U (χ s))
    (hχ : HasDerivWithinAt χ (1, -(gb (χ s)) / 2) I s) (hmap : MapsTo χ I U)
    (hv : HasDerivWithinAt v (-(1 / 2) * partialV U gb (χ s) * v s) I s) :
    HasDerivWithinAt (fun t => g (χ t) ^ 2 * v t)
      (v s * (2 * g (χ s) * (partialU U g (χ s) - gb (χ s) / 2 * partialV U g (χ s)) -
        (1 / 2) * partialV U gb (χ s) * g (χ s) ^ 2)) I s := by
  have hd := ((incoming_generator_derivative hg hχ hmap).pow 2).mul hv
  simp only [Pi.pow_apply] at hd
  convert hd using 1
  ring

end CriticalCollapse.Mgp282

namespace CriticalCollapse.Mgp282
open Set

/-- Graph node MG-H1#transport, the first integration in Step 1 (MASS-GAP
L379–380): integrate the generator/Jacobian product formula over any closed
parameter interval in the classical region. The family integration and
centre-arrival limit of the node are separate obligations. -/
lemma generator_energy_integral {U : Set (ℝ × ℝ)} {a b : ℝ}
    {g gb : ℝ × ℝ → ℝ} {χ : ℝ → ℝ × ℝ} {v : ℝ → ℝ}
    (hab : a < b) (hu : UniqueDiffOn ℝ U)
    (hg : ContDiffOn ℝ 1 g U) (hgb : ContDiffOn ℝ 1 gb U)
    (hmap : MapsTo χ (Icc a b) U)
    (hχ : ∀ s ∈ Icc a b, HasDerivWithinAt χ (1, -(gb (χ s)) / 2) (Icc a b) s)
    (hv : ∀ s ∈ Icc a b, HasDerivWithinAt v
      (-(1 / 2) * partialV U gb (χ s) * v s) (Icc a b) s) :
    g (χ b) ^ 2 * v b - g (χ a) ^ 2 * v a =
      ∫ s in a..b, v s * (2 * g (χ s) *
        (partialU U g (χ s) - gb (χ s) / 2 * partialV U g (χ s)) -
        (1 / 2) * partialV U gb (χ s) * g (χ s) ^ 2) := by
  have hc : ContinuousOn χ (Icc a b) := fun s hs => (hχ s hs).continuousWithinAt
  have vc : ContinuousOn v (Icc a b) := fun s hs => (hv s hs).continuousWithinAt
  have hgu : ContinuousOn (partialU U g) U :=
    (DoubleNull.contDiffOn_partialU (n := 0) (by simpa using hg) hu).continuousOn
  have hgr : ContinuousOn (partialV U g) U :=
    (DoubleNull.contDiffOn_partialV (n := 0) (by simpa using hg) hu).continuousOn
  have hgbr : ContinuousOn (partialV U gb) U :=
    (DoubleNull.contDiffOn_partialV (n := 0) (by simpa using hgb) hu).continuousOn
  have gc := hg.continuousOn.comp hc hmap
  have gbc := hgb.continuousOn.comp hc hmap
  have guc := hgu.comp hc hmap
  have grc := hgr.comp hc hmap
  have gbrc := hgbr.comp hc hmap
  have hdensity : ContinuousOn (fun s => v s * (2 * g (χ s) *
      (partialU U g (χ s) - gb (χ s) / 2 * partialV U g (χ s)) -
      (1 / 2) * partialV U gb (χ s) * g (χ s) ^ 2)) (Icc a b) :=
    vc.mul (((continuousOn_const.mul gc).mul
      (guc.sub ((gbc.div_const 2).mul grc))).sub
        ((continuousOn_const.mul gbrc).mul (gc.pow 2)))
  symm
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab.le ((gc.pow 2).mul vc)
  · intro s hs
    exact (generator_energy_product (hg.differentiableOn (by norm_num) (χ s)
      (hmap ⟨hs.1.le, hs.2.le⟩)) (hχ s ⟨hs.1.le,hs.2.le⟩) hmap
      (hv s ⟨hs.1.le,hs.2.le⟩)).hasDerivAt (Icc_mem_nhds hs.1 hs.2)
  · exact hdensity.intervalIntegrable_of_Icc hab.le

end CriticalCollapse.Mgp282
