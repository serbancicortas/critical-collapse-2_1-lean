module

public import CriticalCollapse.Proofs.MiscBGB.StripCalculus

@[expose] public section
namespace CriticalCollapse.MiscBGB
open Set MeasureTheory intervalIntegral

/-- Graph node IIF-R, source-slice calculus (II-F-CLOSE sections 3.2
and 3.3): on the negative outgoing axis, t=|V| changes the frozen
partialV into its negative. Closed-domain C1 regularity proves the
slice derivative and its integrability, including one-sided endpoints. -/
theorem reflected_chart_slice_REG {D : Set (ℝ × ℝ)} {f : ℝ × ℝ → ℝ}
    {u w b : ℝ} (hwb : w ≤ b) (hD : UniqueDiffOn ℝ D)
    (hDomain : ∀ x ∈ Icc w b, (u, -x) ∈ D)
    (hf : ContDiffOn ℝ 1 f D) :
    ContinuousOn (fun x => f (u, -x)) (Icc w b) ∧
      (∀ x ∈ Ioo w b, HasDerivWithinAt (fun y => f (u, -y))
        (-partialV D f (u, -x)) (Ioi x) x) ∧
      IntervalIntegrable (fun x => -partialV D f (u, -x)) volume w b := by
  have hc : ContinuousOn (fun x : ℝ => (u, -x)) (Icc w b) :=
    (continuous_const.prodMk continuous_neg).continuousOn
  refine ⟨hf.continuousOn.comp hc hDomain, ?_, ?_⟩
  · intro x hx
    have hd := (hf.differentiableOn one_ne_zero (u, -x)
      (hDomain x ⟨hx.1.le, hx.2.le⟩)).hasFDerivWithinAt.comp_hasDerivWithinAt x
      ((hasDerivWithinAt_const x (Icc w b) u).prodMk (hasDerivWithinAt_id x (Icc w b)).neg)
      hDomain
    have hd' : HasDerivWithinAt (fun y => f (u, -y))
        (-partialV D f (u, -x)) (Icc w b) x := by
      convert hd using 1
      · rfl
      · change -(fderivWithin ℝ f D (u, -x) (0, 1)) =
          fderivWithin ℝ f D (u, -x) (0, -1)
        simpa only [Prod.neg_mk, neg_zero] using
          (map_neg (fderivWithin ℝ f D (u, -x)) (0, 1)).symm
    exact (hd'.hasDerivAt (Icc_mem_nhds hx.1 hx.2)).hasDerivWithinAt
  · have hd := Calc.contDiffOn_partialV hD hf
    exact ((hd.continuousOn.comp hc hDomain).neg).intervalIntegrable_of_Icc hwb

end CriticalCollapse.MiscBGB
