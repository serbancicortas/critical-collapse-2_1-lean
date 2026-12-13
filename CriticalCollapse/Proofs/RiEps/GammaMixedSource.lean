module

public import CriticalCollapse.Proofs.RiEps.GammaMixedBounds

@[expose] public section
namespace CriticalCollapse.RiEps
open Set DoubleNull

/-- RIEOPEN-CLOSE §2.2 (f1): the square of the first scalar-jet scale
U^-1/2 V^-1/2 is exactly 1/(UV). -/
theorem halfPowerScale_sq {U V : ℝ} (hU : 0 < U) (hV : 0 < V) :
    (U^(-(1 : ℝ)/2)*V^(-(1 : ℝ)/2))^2 = 1/(U*V) := by
  rw [mul_pow,← Real.rpow_mul_natCast hU.le,← Real.rpow_mul_natCast hV.le]
  norm_num
  rw [Real.rpow_neg_one,Real.rpow_neg_one]
  field_simp

/-- Graph node RIE-BCU ( §4): bound the actual
within-domain S_uv coefficient using the reviewed scalar/radius jets.
Its mixed derivative formula is proved from finite C3 regularity, and the
bound keeps the two geometric radius gains explicit. -/
theorem gammaCoefficient_mixed_bound
    {D : Set (ℝ × ℝ)} {r phi : ℝ × ℝ → ℝ}
    (hD : UniqueDiffOn ℝ D) (hclosure : D ⊆ closure (interior D))
    (hr : ContDiffOn ℝ 3 r D) (hphi : ContDiffOn ℝ 3 phi D)
    (hP : ∀ q ∈ D, 1/4 ≤ partialV D r q) {z : ℝ × ℝ} (hz : z ∈ D)
    {B M U V s : ℝ} (hB : 0 ≤ B) (hM : 0 ≤ M)
    (hU : 0 < U) (hV : 0 < V) (hVU : V ≤ U)
    (hr0 : 0 ≤ r z) (hrU : r z ≤ U) (hQ : |partialU D r z| ≤ 1)
    (hr2 : (r z)^2*(U/V)^s ≤ M) (hrUX : r z*U*(U/V)^s ≤ M)
    (ha : |partialV D phi z| ≤ B*(U^(-(1 : ℝ)/2)*V^(-(1 : ℝ)/2)))
    (hb : |partialU D (partialV D phi) z| ≤ B*(U^(-(1 : ℝ)/2)*V^(-(1 : ℝ)/2))/U)
    (hc : |partialV D (partialV D phi) z| ≤ B*(U^(-(1 : ℝ)/2)*V^(-(1 : ℝ)/2))/V)
    (hd : |partialV D (partialU D (partialV D phi)) z| ≤
      B*(U^(-(1 : ℝ)/2)*V^(-(1 : ℝ)/2))/(U*V))
    (hh : |partialV D (partialV D r) z| ≤ B/V)
    (hk : |partialU D (partialV D r) z| ≤ B*r z*(U/V)^s)
    (he : |partialV D (partialU D (partialV D r)) z| ≤ B*(U/V)^(s+1)) :
    |partialV D (partialU D (fun t => r t*(partialV D phi t)^2/partialV D r t)) z| ≤
      (26*B^2+48*B^3+(48*B^3+128*B^4)*M)/(U*V^2) := by
  rw [gammaCoefficient_partialV_partialU hD hclosure hr hphi
    (fun q hq => ne_of_gt (by linarith only [hP q hq])) hz]
  apply gammaCoefficient_mixed_algebra hB hM hU hV hVU (by positivity)
    (halfPowerScale_sq hU hV) hr0 hrU (hP z hz) hQ
    (Real.rpow_nonneg (div_nonneg hU.le hV.le) s) hr2 hrUX ha hb hc hd hh hk
  simpa only [Real.rpow_add (div_pos hU hV),Real.rpow_one,mul_assoc] using he

end CriticalCollapse.RiEps
