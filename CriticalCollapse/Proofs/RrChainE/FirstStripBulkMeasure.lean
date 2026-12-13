module

public import CriticalCollapse.Proofs.RrChainE.FirstStripTriangle

@[expose] public section
namespace CriticalCollapse.RrChainE
open Set MeasureTheory

/-- Graph node RR-64-C1 (RR-63D-64C1 §§2.4, 2.7–2.8).
Product Lebesgue measure on the matching triangle gives the same bulk
integral as integration along the incoming and outgoing slices.
This identifies the integrals in the energy inequalities with the
ones in the weighted Cauchy–Schwarz estimates. -/
theorem rr64c1_matchingTriangleMeasure {u uEnd VStart V : ℝ}
    {uCurve VCurve : ℝ → ℝ} {f : ℝ × ℝ → ℝ}
    (hu : u ≤ uEnd) (hV : VStart ≤ V)
    (hUV : ∀ y ∈ Icc VStart V, uCurve y ∈ Icc u uEnd)
    (hVU : ∀ x ∈ Icc u uEnd, VCurve x ∈ Icc VStart V)
    (hInv : ∀ x ∈ Icc u uEnd, ∀ y ∈ Icc VStart V,
      VCurve x ≤ y ↔ x ≤ uCurve y)
    (hc : Continuous VCurve)
    (hf : ContinuousOn f ((Icc u uEnd ×ˢ Icc VStart V) ∩ {p | VCurve p.1 ≤ p.2})) :
    let D := (Icc u uEnd ×ˢ Icc VStart V) ∩ {p | VCurve p.1 ≤ p.2}
    (∫ p in D, f p) = (∫ x in u..uEnd, ∫ y in VCurve x..V, f (x,y)) ∧
    (∫ p in D, f p) = (∫ y in VStart..V, ∫ x in u..uCurve y, f (x,y)) := by
  intro D
  let R := Icc u uEnd ×ˢ Icc VStart V
  let F := D.indicator f
  have hD : IsCompact D :=
    (isCompact_Icc.prod isCompact_Icc).inter_right
      (isClosed_le (hc.comp continuous_fst) continuous_snd)
  have hF : Integrable F :=
    (integrable_indicator_iff hD.measurableSet).2 (hf.integrableOn_compact hD)
  have hDR : D ⊆ R := inter_subset_left
  have hProduct : (volume : Measure (ℝ × ℝ)).restrict R =
      (volume.restrict (Icc u uEnd)).prod (volume.restrict (Icc VStart V)) := by
    dsimp only [R]
    rw [Measure.volume_eq_prod, Measure.prod_restrict]
  have hIter : (∫ p in D, f p) = ∫ x in Icc u uEnd, ∫ y in Icc VStart V, F (x,y) := by
    calc
      _ = ∫ p in R, F p := by rw [setIntegral_indicator hD.measurableSet, inter_eq_right.mpr hDR]
      _ = _ := by
        have hFi : Integrable F (volume.restrict R) := hF.integrableOn
        rw [hProduct] at hFi ⊢
        exact integral_prod F hFi
  have hSlice (x : ℝ) (hx : x ∈ Icc u uEnd) :
      (∫ y in Icc VStart V, F (x,y)) = ∫ y in VCurve x..V, f (x,y) := by
    rw [intervalIntegral.integral_of_le (hVU x hx).2, ← integral_Icc_eq_integral_Ioc]
    let I := Icc (VCurve x) V
    calc
      _ = ∫ y in Icc VStart V, I.indicator (fun y => f (x,y)) y := by
        apply setIntegral_congr_fun measurableSet_Icc
        intro y hy
        have hMem : (x,y) ∈ D ↔ y ∈ I :=
          ⟨fun h => ⟨h.2,hy.2⟩, fun h => ⟨⟨hx,hy⟩,h.1⟩⟩
        simp only [F, Set.indicator, hMem]
      _ = _ := by
        rw [setIntegral_indicator measurableSet_Icc,
          inter_eq_right.mpr (Icc_subset_Icc_left (hVU x hx).1)]
  have hHorizontal : (∫ p in D, f p) = ∫ x in u..uEnd, ∫ y in VCurve x..V, f (x,y) := by
    rw [hIter, intervalIntegral.integral_of_le hu, ← integral_Icc_eq_integral_Ioc]
    exact setIntegral_congr_fun measurableSet_Icc hSlice
  exact ⟨hHorizontal,hHorizontal.trans (rr64c1_matchingTriangleSwap hu hV hUV hVU hInv hc hf)⟩

end CriticalCollapse.RrChainE
