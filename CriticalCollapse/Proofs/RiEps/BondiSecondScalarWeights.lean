module

public import CriticalCollapse.Proofs.RiEps.DifferenceTransport

@[expose] public section
namespace CriticalCollapse.RiEps

open Set DoubleNull

/-- Graph node RIE-BC3 (RIEPS-CLOSE §5.3): the normalized second
outgoing scalar weight absorbs both the background curvature term and
the scalar second-difference term as long as the radius has the source
gain. The same gain gives the sharp second radius weight. -/
theorem bondiSecondScalar_scaleBounds
    {U V r a K : ℝ} (hu : 0 < U) (hv : 0 < V) (hvu : V ≤ U)
    (hK : 0 ≤ K) (hgain : r*U*(U/V)^a ≤ K) :
    let X := U/V
    r*X^a/V ≤ K*(U^(-(1:ℝ)/2)*V^(-(3:ℝ)/2)) ∧
    r*X^(a+1) ≤ K/V := by
  intro X
  have hx : 0 < X := div_pos hu hv
  have hx1 : 1 ≤ X := (one_le_div hv).mpr hvu
  have huV : X*V = U := div_mul_cancel₀ _ hv.ne'
  have hV : V = U*X⁻¹ := by
    calc
      V = (X*V)*X⁻¹ := by field_simp
      _ = U*X⁻¹ := by rw [huV]
  have hw : X^(-(1:ℝ)/2)/V^2 = U^(-(1:ℝ)/2)*V^(-(3:ℝ)/2) := by
    change (U/V)^(-(1:ℝ)/2)/V^2 = _
    rw [Real.div_rpow hu.le hv.le, div_div]
    have hvpow : V^(-(1:ℝ)/2)*V^2 = V^((3:ℝ)/2) := by
      rw [← Real.rpow_two, ← Real.rpow_add hv]
      congr 1
      ring
    rw [hvpow, div_eq_mul_inv, ← Real.rpow_neg hv.le]
    norm_num
  constructor
  · rw [← hw]
    have hxinv : X⁻¹ ≤ X^(-(1:ℝ)/2) := by
      rw [← Real.rpow_neg_one X]
      exact Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num)
    calc
      _ = r*X^a*V/V^2 := by field_simp
      _ = r*X^a*(U*X⁻¹)/V^2 := congrArg (fun z => r*X^a*z/V^2) hV
      _ = (r*U*X^a)*X⁻¹/V^2 := by ring
      _ ≤ K*X^(-(1:ℝ)/2)/V^2 := by gcongr
      _ = _ := by ring
  · rw [Real.rpow_add hx, Real.rpow_one]
    calc
      _ = (r*U*X^a)/V := by dsimp [X]; ring
      _ ≤ K/V := div_le_div_of_nonneg_right hgain hv.le

/-- Graph node RIE-BC3 (RIEPS-CLOSE §5.3): the within-domain second
outgoing epsilon scalar jet is the sum of the differentiated scaled
background and the exact second difference. -/
theorem epsilonScalar_secondV_from_difference
    {D : Set (ℝ × ℝ)} {p : ℝ × ℝ} {f fe : ℝ × ℝ → ℝ} {eps : ℝ}
    (hD : UniqueDiffOn ℝ D) (hf : ContDiffOn ℝ 2 f D) (he : ContDiffOn ℝ 2 fe D)
    (hp : p ∈ D) :
    partialV D (partialV D fe) p =
      partialV D (partialV D (scalarDifference f fe eps)) p +
        (1-eps)*partialV D (partialV D f) p := by
  have fV : ContDiffOn ℝ 1 (partialV D f) D := contDiffOn_partialV hf hD
  have eV : ContDiffOn ℝ 1 (partialV D fe) D := contDiffOn_partialV he hD
  have hV : EqOn (partialV D (scalarDifference f fe eps))
      (fun q => partialV D fe q-(1-eps)*partialV D f q) D := by
    intro q hq
    have df := hf.differentiableOn (by norm_num) q hq
    have de := he.differentiableOn (by norm_num) q hq
    unfold scalarDifference
    rw [partialV_sub (hD q hq) de (df.const_mul _),
      GT03.partialV_const_mul _ (hD q hq) df]
  have dF := fV.differentiableOn (by norm_num) p hp
  have dE := eV.differentiableOn (by norm_num) p hp
  rw [partialV_congr hV hp, partialV_sub (hD p hp) dE (dF.const_mul _),
    GT03.partialV_const_mul _ (hD p hp) dF]
  ring

end CriticalCollapse.RiEps
