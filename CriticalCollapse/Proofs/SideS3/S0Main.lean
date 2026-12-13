module

public import CriticalCollapse.Proofs.SideS3.S0Regularity
public import CriticalCollapse.Proofs.SideS3.S0CentreSecond
public import CriticalCollapse.Proofs.SideS3.S0Centre

/-! # GT-CT-S0 on nondegenerate closed sideways triangles
Source: L.246–277.
-/

@[expose] public section
namespace CriticalCollapse.SideS3
open Real Set MeasureTheory intervalIntegral Filter Topology
  CriticalCollapse.Abel CriticalCollapse.SideS CriticalCollapse.SideS2 CriticalCollapse.Loc4b

/-- Graph node GT-CT-S0 (L.277): the frozen second radial partial equals the
continuous radial expression on the whole closed triangle. -/
theorem gtCtS0_radialSecond_eq {t₀ δ : ℝ} (hδ : 0 < δ) {g : ℝ × ℝ → ℝ}
    (hg : ContDiffOn ℝ 1 g (sideTriangle t₀ δ)) :
    EqOn (partialU (sideTriangle t₀ δ) (partialU (sideTriangle t₀ δ) (sideS g)))
      (s0RadialSecond t₀ δ g) (sideTriangle t₀ δ) := by
  intro p hp
  rw [partialU,(gtCtS0_radialDifferential hδ hg p hp).fderivWithin
    (uniqueDiffOn_sideTriangle hδ p hp)]
  simp [s0RadialDifferential]

/-- Graph node GT-CT-S0: C¹ data produce a
C² solution of EPD(1), with zero centre data and second radial centre value g/2.
The closed interval is nondegenerate, as for the landed D1 within-triangle carriers. -/
theorem gtCtS0_epd_positiveWidth {t₀ δ : ℝ} (hδ : 0 < δ) {g : ℝ × ℝ → ℝ}
    (hg : ContDiffOn ℝ 1 g (sideTriangle t₀ δ)) :
    ContDiffOn ℝ 2 (sideS g) (sideTriangle t₀ δ) ∧
    (∀ p ∈ sideTriangle t₀ δ, 0 < p.1 →
      partialU (sideTriangle t₀ δ) (partialU (sideTriangle t₀ δ) (sideS g)) p+
        partialU (sideTriangle t₀ δ) (sideS g) p/p.1-
          partialV (sideTriangle t₀ δ) (partialV (sideTriangle t₀ δ) (sideS g)) p = g p) ∧
    (∀ t : ℝ, (0,t) ∈ sideTriangle t₀ δ →
      sideS g (0,t) = 0 ∧ partialU (sideTriangle t₀ δ) (sideS g) (0,t) = 0 ∧
        partialU (sideTriangle t₀ δ) (partialU (sideTriangle t₀ δ) (sideS g)) (0,t) = (1/2)*g (0,t)) := by
  refine ⟨gtCtS0_C2 hδ hg,?_,?_⟩
  · intro p hp hρ
    have hgt : ContinuousOn (partialV (sideTriangle t₀ δ) g) (sideTriangle t₀ δ) :=
      (hg.continuousOn_fderivWithin (uniqueDiffOn_sideTriangle hδ) (by norm_num)).clm_apply continuousOn_const
    have he := gtCtS0_timeCommutation hδ hg
    rw [gtCtS0_radialSecond_eq hδ hg hp,gtCtS0_radialTrace hδ hg hp,
      partialV_congr he hp,(sideS_partials hgt hp hρ).2]
    unfold s0RadialSecond
    field_simp
    ring
  · intro t ht
    have hz := gtCtS0_zeroCentreData hδ hg ht
    exact ⟨hz.1,hz.2.1,gtCtS0_secondRadialCentre hδ hg ht⟩

end CriticalCollapse.SideS3
