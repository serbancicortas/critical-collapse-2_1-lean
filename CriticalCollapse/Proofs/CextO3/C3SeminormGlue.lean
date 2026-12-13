module

public import CriticalCollapse.Proofs.CextO3.C3Pasting
public import CriticalCollapse.Proofs.CextO3.HolderGlue
public import CriticalCollapse.Proofs.ZClass.Z4

@[expose] public section

namespace CriticalCollapse.CextO3

open Set CentreExt ZClass
open scoped ENNReal

/-- Graph node C3-UPG#cover, C3X-Z4 on the exact corrected
old/far/restart cover: the scalar weighted
seminorm of any common derivative trace glues with coefficient six. -/
theorem c3Upg_zSemi_cover {a τ η l0 α : ℝ}
    (ha : τ < a) (hη : 0 < η) (hstep : η = l0/4) (hτ : η ≤ τ)
    (hα : 1/2 < α) (f : ℝ × ℝ → ℝ) :
    zSemi α (centreTriangle 0 (min a (τ+3*l0/4))) f ≤
      6 * max (zSemi α (centreTriangle 0 τ) f)
        (max (zSemi α (c3RestartFarCap a τ η l0) f)
          (zSemi α (centreTriangle (τ-η) (min a (τ+3*l0/4))) f)) := by
  have hp := c3Upg_coverPieces a τ η l0
  have hcov := c3Upg_coverGeometry ha hη hstep hτ
  rw [hcov]
  apply c3xZ4_gluing_of_convex α hα
    (centreTriangle 0 τ) (c3RestartFarCap a τ η l0)
    (centreTriangle (τ-η) (min a (τ+3*l0/4)))
    hp.1 hp.2.1 hp.2.2.1 hp.2.2.2.1 hp.2.2.2.2.1 hp.2.2.2.2.2
  rw [← hcov]
  exact convex_centreTriangle _ _

/-- Graph node C3-UPG#cover, the unweighted beta seminorm of any
common radius/lapse derivative trace glues on the actual source cover
(C3X-Z4). -/
theorem c3Upg_holderSemi_cover {a τ η l0 β : ℝ}
    (ha : τ < a) (hη : 0 < η) (hstep : η = l0/4) (hτ : η ≤ τ)
    (hβ : 0 ≤ β) (f : ℝ × ℝ → ℝ) :
    holderSemi β (centreTriangle 0 (min a (τ+3*l0/4))) f ≤
      3 * max (holderSemi β (centreTriangle 0 τ) f)
        (max (holderSemi β (c3RestartFarCap a τ η l0) f)
          (holderSemi β (centreTriangle (τ-η) (min a (τ+3*l0/4))) f)) := by
  have hp := c3Upg_coverPieces a τ η l0
  have hcov := c3Upg_coverGeometry ha hη hstep hτ
  rw [hcov]
  apply holderSemi_threePiece hβ
    (centreTriangle 0 τ) (c3RestartFarCap a τ η l0)
    (centreTriangle (τ-η) (min a (τ+3*l0/4)))
    hp.1 hp.2.1 hp.2.2.1 hp.2.2.2.1 hp.2.2.2.2.1 hp.2.2.2.2.2
  rw [← hcov]
  exact convex_centreTriangle _ _

/-- C3-UPG#cover: finite weighted third-derivative seminorms on the
three source pieces give finiteness on their full closed triangle. -/
theorem c3Upg_zSemi_finite {a τ η l0 α : ℝ}
    (ha : τ < a) (hη : 0 < η) (hstep : η = l0/4) (hτ : η ≤ τ)
    (hα : 1/2 < α) (f : ℝ × ℝ → ℝ)
    (hold : zSemi α (centreTriangle 0 τ) f < ⊤)
    (hfar : zSemi α (c3RestartFarCap a τ η l0) f < ⊤)
    (hrestart : zSemi α
      (centreTriangle (τ-η) (min a (τ+3*l0/4))) f < ⊤) :
    zSemi α (centreTriangle 0 (min a (τ+3*l0/4))) f < ⊤ := by
  exact (c3Upg_zSemi_cover ha hη hstep hτ hα f).trans_lt
    (ENNReal.mul_lt_top (by norm_num)
      (max_lt hold (max_lt hfar hrestart)))

/-- C3-UPG#cover: finite beta seminorms of the radius or lapse
derivative trace on the three source pieces remain finite. -/
theorem c3Upg_holderSemi_finite {a τ η l0 β : ℝ}
    (ha : τ < a) (hη : 0 < η) (hstep : η = l0/4) (hτ : η ≤ τ)
    (hβ : 0 ≤ β) (f : ℝ × ℝ → ℝ)
    (hold : holderSemi β (centreTriangle 0 τ) f < ⊤)
    (hfar : holderSemi β (c3RestartFarCap a τ η l0) f < ⊤)
    (hrestart : holderSemi β
      (centreTriangle (τ-η) (min a (τ+3*l0/4))) f < ⊤) :
    holderSemi β (centreTriangle 0 (min a (τ+3*l0/4))) f < ⊤ := by
  exact (c3Upg_holderSemi_cover ha hη hstep hτ hβ f).trans_lt
    (ENNReal.mul_lt_top (by norm_num)
      (max_lt hold (max_lt hfar hrestart)))

end CriticalCollapse.CextO3
