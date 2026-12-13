module

public import CriticalCollapse.Proofs.BnChainD.IntegralSystemLimit
public import CriticalCollapse.Proofs.AxcU3.Theorem

@[expose] public section

set_option autoImplicit false

namespace CriticalCollapse.BnChainD

open Set Filter Topology MeasureTheory AxcK3Verified AxcGeo2 AxcEU AxcLip

/-- Graph node BNC09-06: a classical C1 scalar
is recovered from its incoming first derivative and its outgoing
trace. No limiting mixed derivative is required. -/
theorem bnc0906_scalar_primitive {η : ℝ} {φ : ℝ × ℝ → ℝ}
    (hφ : ContDiffOn ℝ 1 φ (quadrant η)) {x y : ℝ}
    (hx : x ∈ Icc 0 η) (hy : y ∈ Icc 0 η) :
    φ (x,y)=φ (0,y)-∫ t in (0:ℝ)..x, scalarP η φ (t,y) := by
  by_cases hη : 0 < η
  · have hm : MapsTo (fun t : ℝ => (t,y)) (Icc 0 x) (quadrant η) :=
      fun t ht => ⟨⟨ht.1,ht.2.trans hx.2⟩,hy⟩
    have hc := hφ.continuousOn.comp (continuous_id.prodMk continuous_const).continuousOn hm
    have hp := (c1_partialU_continuous hη hφ).neg.comp
      (continuous_id.prodMk continuous_const).continuousOn hm
    have hi : IntervalIntegrable (fun t => -scalarP η φ (t,y)) volume 0 x := by
      apply ContinuousOn.intervalIntegrable
      simpa [uIcc_of_le hx.1,scalarP,Function.comp_def,Pi.neg_def] using hp.neg
    have hd : ∀ t ∈ Ioo 0 x, HasDerivAt (fun t => φ (t,y)) (-scalarP η φ (t,y)) t := by
      intro t ht
      have htη : t < η := ht.2.trans_le hx.2
      simpa only [scalarP,neg_neg] using
        (c1_slice_x hφ ⟨ht.1.le,htη.le⟩ hy).hasDerivAt (Icc_mem_nhds ht.1 htη)
    have he := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hx.1 hc hd hi
    rw [intervalIntegral.integral_neg] at he
    dsimp only [Function.comp_def,id_eq] at he
    linarith
  · have hx0 : x=0 := by linarith [hx.1,hx.2]
    simp [hx0]

/-- Graph node BNC09-06 (the uniform-size
use-site correction in CTMAIN-ORDER B.5): apply landed AXC-U on
the WHOLE supplied quadrant. The cutoff is computed from common
source bounds fixed before extraction. Both competitors need only
the full integral system and a C1 scalar primitive, so a mixed
derivative of the extracted limit is not an extra hypothesis. -/
theorem bnc0906_identify_integral_limit {η ηe a b E₀ PiBound G Λ : ℝ}
    {e : Edges} {r ω φ r₀ ω₀ φ₀ : ℝ × ℝ → ℝ}
    (he : HasEdgeData e ηe a b E₀) (hΛ : Λ < 0) (hη : 0 < η)
    (hηe : η ≤ ηe) (hPi : E₀ ≤ PiBound)
    (hsize : η ≤ AxcEU2.analyticCutoff a b E₀ |Λ| PiBound G)
    (hIF : IsIFSolution η Λ r ω φ) (hIF₀ : IsIFSolution η Λ r₀ ω₀ φ₀)
    (hE : HasIFEdges η e r ω φ) (hE₀ : HasIFEdges η e r₀ ω₀ φ₀)
    (hB : SourceBounds η Λ r ω φ PiBound G)
    (hB₀ : SourceBounds η Λ r₀ ω₀ φ₀ PiBound G)
    (hφ : ContDiffOn ℝ 1 φ (quadrant η)) (hφ₀ : ContDiffOn ℝ 1 φ₀ (quadrant η))
    (htrace : ∀ y ∈ Icc 0 η, φ (0,y)=φ₀ (0,y)) :
    EqOn r r₀ (quadrant η) ∧ EqOn ω ω₀ (quadrant η) ∧ EqOn φ φ₀ (quadrant η) := by
  obtain ⟨er,ew,ep,_⟩ := AxcU3.gtAxcUniqueness_allSizes_scoped he hΛ hη hηe hPi
    hIF hIF₀ hE hE₀ hB hB₀ (le_min le_rfl hsize)
  refine ⟨er,ew,?_⟩
  intro z hz
  rw [bnc0906_scalar_primitive hφ hz.1 hz.2,bnc0906_scalar_primitive hφ₀ hz.1 hz.2,
    htrace z.2 hz.2]
  congr 1
  apply intervalIntegral.integral_congr_ae
  exact Eventually.of_forall fun t ht => by
    rw [uIoc_of_le hz.1.1] at ht
    exact ep ⟨⟨⟨ht.1.le,ht.2.trans hz.1.2⟩,hz.2⟩,
      fun hh => ht.1.ne' (congrArg Prod.fst hh)⟩

end CriticalCollapse.BnChainD
