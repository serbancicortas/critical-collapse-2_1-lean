module

public import CriticalCollapse.Proofs.Ria279.LapseRectangleTransport

@[expose] public section
namespace CriticalCollapse.Ria279
open Set DoubleNull

/-- Graph node RIB-C3PHI, rectangle identity (RI-GAPS-B L306–308,
equation 2.5.1): differentiating incoming transport twice in v uses
only C3 of w and C2 of its weighted wave source G. No C4 premise is used. -/
theorem ribC3phi_rectangle_third6 {D : Set (ℝ × ℝ)}
    {w G : ℝ × ℝ → ℝ} {a b c d t : ℝ}
    (hab : a ≤ b) (hct : c < t) (htd : t < d)
    (hD : UniqueDiffOn ℝ D) (hw : ContDiffOn ℝ 3 w D) (hG : ContDiffOn ℝ 2 G D)
    (hcl : ∀ q ∈ D, q ∈ closure (interior D))
    (hrect : Icc a b ×ˢ Icc c d ⊆ D) (he : EqOn (partialU D (partialV D w)) G D) :
    partialV D (partialV D (partialV D w)) (b,t)-
      partialV D (partialV D (partialV D w)) (a,t) =
      ∫ s in a..b, partialV D (partialV D G) (s,t) := by
  have hwv2 := contDiffOn_partialV (n := 2) hw hD
  have hwvv1 := contDiffOn_partialV (n := 1) hwv2 hD
  have hGv1 := contDiffOn_partialV (n := 1) hG hD
  have he1 : EqOn (partialU D (partialV D (partialV D w))) (partialV D G) D := by
    intro q hq
    rw [partialU_partialV_comm hwv2 hD hq (hcl q hq)]
    exact partialV_congr he hq
  exact ribLapse2_rectangle_transport hab hct htd hD hwvv1 hGv1 hrect he1

end CriticalCollapse.Ria279
