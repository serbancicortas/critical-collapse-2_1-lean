module

public import CriticalCollapse.Proofs.RrChainC.StripPhysicalSeam
public import CriticalCollapse.Proofs.GammaCe.GammaFormula

@[expose] public section
namespace CriticalCollapse.RrChainC
open Set B0 BnChainA GammaCe

/-- STRIP2-B (Definition 6.1 and STRIP2-CLOSE §§2.1–2.2).
The interior and exterior realizations of one mixed solution have
the source lapse overlap at the seam. Their radius-derivative overlap
is then supplied by the source chart and the outgoing radius data. -/
theorem strip2B_linkedCone {n : ℕ} (hn : 1 ≤ n)
    {t eps Λ v vStar V0 : ℝ} (htv : t < v) (hv : v < vStar)
    (hStar : vStar < 0) (hV0 : 0 ≤ V0)
    (I : NonCollapsingInteriorData t eps Λ)
    (E : ExteriorSolutionFields t eps Λ (b0Vchart n v) V0)
    {Ω : ℝ × ℝ → ℝ}
    (hInt : I.OmegaEpsSq (t,v) = Ω (t,v))
    (hExt : E.OmegaEpsSq (t,b0Vchart n v) =
      Ω (t,bnc01CommonCoordinate n vStar (b0Vchart n v)) *
        derivWithin (bnc01CommonCoordinate n vStar) (Icc (b0Vchart n v) V0) (b0Vchart n v))
    (hRad : ∀ V ∈ Icc (b0Vchart n v) V0, V < 0 →
      E.radius (t,V) = I.radius (t,inverseOutgoingChart n V))
    (hBg : E.OmegaSq (t,b0Vchart n v) =
      outgoingJacobian n (b0Vchart n v) * I.OmegaSq (t,v)) :
    ∃ D : NonCollapsingExteriorData I v (b0Vchart n v) V0,
      D.toExteriorSolutionFields = E := by
  let V := b0Vchart n v
  let H := bnc01CommonCoordinate n vStar
  have hv0 := hv.trans hStar
  have hV : V < 0 := b0Vchart_neg hv0
  have hq : inverseOutgoingChart n V = v := bnc01_power_inverse hn hv0
  obtain ⟨hHV,hJac⟩ := strip2B_commonSeamJacobian (n := n) hn hv hStar
  change H V = v at hHV
  change derivWithin H (Icc V 0) V = outgoingJacobian n V at hJac
  have hSmooth := (bnc01_common_smooth (n := n) hn hStar).1
  have hJ : derivWithin H (Icc V V0) V = outgoingJacobian n V := by
    rw [← derivWithin_subset (Icc_subset_Icc le_rfl hV0)
      (uniqueDiffOn_Icc hV V (left_mem_Icc.mpr hV.le))
      ((hSmooth.differentiable (by simp)) V).differentiableWithinAt]
    exact hJac
  have hPert : E.OmegaEpsSq (t,V) =
      outgoingJacobian n V * I.OmegaEpsSq (t,inverseOutgoingChart n V) := by
    change E.OmegaEpsSq (t,V) = _ at hExt
    rw [hExt,show bnc01CommonCoordinate n vStar V = v from hHV,
      show derivWithin (bnc01CommonCoordinate n vStar) (Icc V V0) V = _ from hJ,hq,hInt,mul_comm]
  have hqDom : inverseOutgoingChart n V ∈ Ico t 0 := by rw [hq]; exact ⟨htv.le,hv0⟩
  have hBg' : E.OmegaSq (t,V) =
      outgoingJacobian n V * I.OmegaSq (t,inverseOutgoingChart n V) := by
    rw [hq]
    exact hBg
  let D := NonCollapsingExteriorData.of_sourceCharts I E n hn hV hqDom hRad hBg' hPert
  have hD : D.toExteriorSolutionFields = E := rfl
  change ∃ D : NonCollapsingExteriorData I v V V0, D.toExteriorSolutionFields = E
  exact Eq.mp (congrArg (fun w => ∃ D : NonCollapsingExteriorData I w V V0,
    D.toExteriorSolutionFields = E) hq) ⟨D,hD⟩

end CriticalCollapse.RrChainC
