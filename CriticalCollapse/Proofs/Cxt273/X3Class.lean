module

public import CriticalCollapse.Proofs.Cxt273.RestartTraces

@[expose] public section
namespace CriticalCollapse.Cxt273
open Set CentreExt DoubleNull Loc4b ZClass
open scoped ENNReal

/-- Graph node C3-UPG(ii): on the compact closed
triangle, classical C3 regularity and the actual finite weighted third
jet give the source X3 class, including all lower jets. -/
theorem memX3_of_tracked {α a : ℝ} {φ : ℝ × ℝ → ℝ}
    (hα : 1/2 < α ∧ α < 1) (ha : 0 < a)
    (hf : ContDiffOn ℝ 3 φ (centreTriangle 0 a))
    (hp : c3xWeightedDerivativeSize 3 α (rhoTDomain (centreTriangle 0 a)) (pullbackRhoT φ) < ⊤) :
    _root_.CriticalCollapse.Inv.MemX3Alpha α 0 a (pullbackRhoT φ) := by
  let A := rhoTDomain (centreTriangle 0 a)
  have hA : UniqueDiffOn ℝ A := uniqueDiffOn_rhoTDomain (uniqueDiffOn_centreTriangle ha)
  have hcpt : IsCompact A := GC3.rhoTDomain_compact (LocPos.isCompact_centreTriangle 0 a)
  have hφA := contDiffOn_pullbackRhoT hf
  have he : A = _root_.CriticalCollapse.Inv.triangle 0 a := by
    simpa only [zero_add,Mt2Fix201.triangle_eq_deltaJ] using C3Gauge.loc4Gauge_deltaJ 0 a
  have hsemis := Znorm186.fieldSemis_le_zTop hA hφA ENNReal.toReal_nonneg
    (show ReadyD179.zTop 3 α A (pullbackRhoT φ) ≤ ENNReal.ofReal
      (c3xWeightedDerivativeSize 3 α A (pullbackRhoT φ)).toReal from by
        rw [← Znorm186.weightedSize_eq_zTop,ENNReal.ofReal_toReal hp.ne])
  unfold _root_.CriticalCollapse.Inv.MemX3Alpha
  dsimp only
  rw [← he]
  exact ⟨hα.1,hα.2,ha,hφA,Loc4Tame157.bddAbove_fieldCkSet hcpt hA hφA,hsemis.1,hsemis.2.1⟩

end CriticalCollapse.Cxt273
