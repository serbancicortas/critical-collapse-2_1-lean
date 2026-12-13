module

public import CriticalCollapse.Proofs.Ri211.GammaAlgebra
public import CriticalCollapse.Proofs.GarfEight.Bounds

@[expose] public section
namespace CriticalCollapse.Ri211
open Set GarfExact

/-- Graph node P:main-proposition-region-i#improve-A2-gamma (arXiv v1 L.1136–1138):
the landed Garfinkle first derivative estimate in the squared form actually
used by the source integration. -/
theorem improveA2_garfinkle_sq {c : ℝ} (hc : |c| ≤ 1) {p : ℝ × ℝ} (hp : p ∈ D0) :
    (partialV D0 (phi c) p)^2 ≤ (|p.1| *|p.2|)⁻¹ := by
  have h := (GarfEight.garfEight_sourceBounds c hc hp).2.1
  have hpos : 0 < |p.1*p.2| := abs_pos.mpr (mul_ne_zero (hp.1.trans_lt hp.2).ne hp.2.ne)
  have hn : 0 ≤ |p.1*p.2|^(-(1:ℝ)/2) := Real.rpow_nonneg hpos.le _
  have he : (|p.1*p.2|^(-(1:ℝ)/2))^2 = |p.1*p.2|⁻¹ := by
    rw [← Real.rpow_two,← Real.rpow_mul hpos.le]
    norm_num [Real.rpow_neg_one,abs_mul]
  have hh := mul_nonneg (sub_nonneg.mpr h) (show 0 ≤ |p.1*p.2|^(-(1:ℝ)/2)+
    |partialV D0 (phi c) p| by positivity)
  rw [← abs_mul,← he]
  nlinarith only [hh,sq_abs (partialV D0 (phi c) p)]

/-- Graph node P:main-proposition-region-i#improve-A2-gamma (arXiv v1 L.1138):
the first two terms of the displayed integral reduce to its cubic weighted
kernel, using exactly the improved outgoing derivative and radius bounds. -/
theorem improveA2_radius_terms {R r U T C X g pDiff rDiff : ℝ}
    (_hR : 0 ≤ R) (hRU : R ≤ U) (hr : 0 ≤ r) (hrU : r ≤ 4*U)
    (hT : 0 < T) (hU : 0 < U) (hC : 0 ≤ C) (hX : 0 ≤ X)
    (hp : |pDiff| ≤ C*r^2*X) (hrr : |rDiff| ≤ C*r^3*X)
    (hg : g^2 ≤ (U*T)⁻¹) :
    R*g^2*|pDiff|+g^2*|rDiff| ≤ 80*C*U^2*X/T := by
  have hr2 : r^2 ≤ 16*U^2 := by nlinarith only [hr,hrU,sq_nonneg (r+4*U)]
  have hr3 : r^3 ≤ 64*U^3 := by
    have hh := mul_le_mul hr2 hrU hr (show 0 ≤ 16*U^2 by positivity)
    nlinarith only [hh]
  have hp' : |pDiff| ≤ 16*C*U^2*X := hp.trans (by
    nlinarith only [mul_le_mul_of_nonneg_right hr2 (mul_nonneg hC hX)])
  have hrr' : |rDiff| ≤ 64*C*U^3*X := hrr.trans (by
    nlinarith only [mul_le_mul_of_nonneg_right hr3 (mul_nonneg hC hX)])
  have hRp := mul_le_mul_of_nonneg_right hRU (abs_nonneg pDiff)
  have hUp := mul_le_mul_of_nonneg_left hp' hU.le
  have hsum : R*|pDiff|+|rDiff| ≤ 80*C*U^3*X := by
    nlinarith only [hRp,hUp,hrr']
  have hG := mul_le_mul_of_nonneg_left hsum (sq_nonneg g)
  have hG' := mul_le_mul_of_nonneg_right hg (show 0 ≤ 80*C*U^3*X by positivity)
  have he : (U*T)⁻¹*(80*C*U^3*X) = 80*C*U^2*X/T := by field_simp
  rw [he] at hG'
  nlinarith only [hG,hG']

end CriticalCollapse.Ri211
