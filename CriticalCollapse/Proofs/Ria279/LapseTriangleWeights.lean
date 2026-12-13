module

public import CriticalCollapse.Proofs.Ria279.LapseTriangle

@[expose] public section
namespace CriticalCollapse.Ria279
open Set DoubleNull CentreExt LocRi191

/-- Graph node RIB-LAPSE2, B20a (RI-GAPS-B L173–180):
the B19 weight is bounded by its past corner value on the incoming
triangle, so the C1 transport estimate has the precise source weight. -/
theorem ribLapse2_triangle_weighted {D : Set (ℝ × ℝ)} {L Q : ℝ × ℝ → ℝ}
    {u v d C : ℝ} (huv : u < v) (hv : v < 0) (hd : 0 ≤ d) (hC : 0 ≤ C)
    (hD : UniqueDiffOn ℝ D) (hL : ContDiffOn ℝ 1 L D) (hQ : ContDiffOn ℝ 1 Q D)
    (htri : centreTriangle u v ⊆ D) (he : EqOn (partialU D L) Q D)
    (hraw : ∀ q ∈ centreTriangle u v, |partialV D Q q| ≤ C*|q.1|^d*|q.2|^(-d-1)) :
    |partialV D L (u,v)-partialV D L (v,v)| ≤ C*(|u|^d*|v|^(-d-1))*(v-u) := by
  have hU : 0 < |u| := abs_pos.mpr (huv.trans hv).ne
  have hV : 0 < |v| := abs_pos.mpr hv.ne
  have hbound (q : ℝ × ℝ) (hqT : q ∈ centreTriangle u v) :
      |partialV D Q q| ≤ C*(|u|^d*|v|^(-d-1)) := by
    have hh := hraw q hqT
    have hqv : q.2 < 0 := hqT.2.2.trans_lt hv
    have hqu : q.1 < 0 := hqT.2.1.trans_lt hqv
    have hUU : |q.1| ≤ |u| := by rw [abs_of_neg hqu,abs_of_neg (huv.trans hv)]; linarith only [hqT.1]
    have hVV : |v| ≤ |q.2| := by rw [abs_of_neg hv,abs_of_neg hqv]; linarith only [hqT.2.2]
    have huPow := Real.rpow_le_rpow (abs_nonneg q.1) hUU hd
    have hvPow := Real.rpow_le_rpow_of_nonpos hV hVV (show -d-1 ≤ 0 by linarith only [hd])
    have hm := mul_le_mul (mul_le_mul_of_nonneg_left huPow hC) hvPow
      (by positivity : 0 ≤ |q.2|^(-d-1)) (by positivity : 0 ≤ C*|u|^d)
    nlinarith only [hh,hm]
  exact ribLapse2_triangle_transport_bound huv hD hL hQ htri he hbound v ⟨huv.le,le_rfl⟩

end CriticalCollapse.Ria279
