module

public import CriticalCollapse.Proofs.RrChainA.WeightedSecondConeBound
public import CriticalCollapse.Proofs.Ria279.F2FinalWeightsFive
public import CriticalCollapse.Proofs.Ria279.B15Weights

@[expose] public section
namespace CriticalCollapse.RrChainA
open Set DoubleNull Ria279

/-- R63B-4 K5b. The two K4 scalar weights and the physical second scalar
and radius estimates imply the weighted second bound at positive radius.
The same pointwise conversion applies on both sides of the seam. -/
theorem r63b4_weightedSecondInterior {G : Set (ℝ × ℝ)} {r f : ℝ × ℝ → ℝ}
    {d C J : ℝ} {p : ℝ × ℝ}
    (hG : UniqueDiffOn ℝ G) (hr : ContDiffOn ℝ 2 r G) (hf : ContDiffOn ℝ 2 f G)
    (hp : p ∈ G) (hR : 0 < r p) (hU : 0 < |p.1|) (hV : 0 < |p.2|)
    (hVU : |p.2| ≤ |p.1|) (hRU : r p ≤ |p.1|) (hC : 0 ≤ C) (hJ : 0 ≤ J) :
    let X := (|p.1|/|p.2|)^d
    let Z := |p.1|^(d-1/2)*|p.2|^(-d-1/2)
    let W := |p.1|^d*|p.2|^(-d-1)
    |p.1|^2*X ≤ 1 →
    |f p| ≤ C*min ((r p)^3*Z) ((r p)^2*Z*|p.2|) →
    |partialV G f p| ≤ C*(r p)^2*Z →
    |partialV G (partialV G f) p| ≤ C*r p*W →
    |partialV G r p| ≤ 1 →
    |partialV G (partialV G r) p| ≤ J*r p*(|p.1|/|p.2|)^(d+1) →
    |partialV G (partialV G (fun q => Real.sqrt (r q)*f q)) p| ≤
      (3*C+J*C)*r p*Real.sqrt (r p)*W := by
  intro X Z W hsmall hval hfirst hsecond hrv hrvv
  let S := Real.sqrt (r p)
  have hS := Real.sqrt_pos.mpr hR
  have hs : S^2 = r p := Real.sq_sqrt hR.le
  have hs₃ : S^3 = r p*S := by rw [pow_succ,hs]
  have hs₄ : S^4 = (r p)^2 := by rw [show S^4 = (S^2)^2 by ring,hs]
  have hs₆ : S^6 = (r p)^3 := by rw [show S^6 = (S^2)^3 by ring,hs]
  have hW : W = X/|p.2| := by
    dsimp [W,X]
    rw [Real.div_rpow hU.le hV.le,div_div,← Real.rpow_add_one hV.ne',
      div_eq_mul_inv,← Real.rpow_neg hV.le]
    congr 2
    ring
  have hX : 0 ≤ X := by dsimp [X]; positivity
  have hZ₀ : 0 ≤ Z := by dsimp [Z]; positivity
  have hZT : Z ≤ X/|p.2| :=
    (le_div_iff₀ hV).2 (ribB15_weights (d := d) hV hVU).2.2.1
  have hsmall' : S^2*|p.1| *Z*|p.2| ≤ 1 := by
    calc
      _ ≤ S^2*|p.1| *(X/|p.2|)*|p.2| := by gcongr
      _ = r p*|p.1| *X := by rw [hs]; field_simp
      _ ≤ |p.1|^2*X := by rw [pow_two]; gcongr
      _ ≤ 1 := hsmall
  have hrvv' : |partialV G (partialV G r) p| ≤ J*S^2*X*|p.1|/|p.2| := by
    rw [hs]
    have he : J*r p*(|p.1|/|p.2|)^(d+1) = J*r p*X*|p.1|/|p.2| := by
      dsimp [X]
      rw [Real.rpow_add_one (div_ne_zero hU.ne' hV.ne')]
      ring
    exact hrvv.trans_eq he
  have hval₁ : |f p| ≤ C*S^6*Z := by
    rw [hs₆,mul_assoc]
    exact hval.trans (mul_le_mul_of_nonneg_left (min_le_left _ _) hC)
  have hval₂ : |f p| ≤ C*S^4*Z*|p.2| := by
    rw [hs₄,mul_assoc C, mul_assoc C]
    exact hval.trans (mul_le_mul_of_nonneg_left (min_le_right _ _) hC)
  have hfirst' : |partialV G f p| ≤ C*S^4*Z := by rwa [hs₄]
  have hsecond' : |partialV G (partialV G f) p| ≤ C*S^2*X/|p.2| := by
    simpa only [hW,hs,mul_div_assoc] using hsecond
  rw [sqrtProduct_secondV hG hr hf hp hR]
  have hh := r63b4_weightedSecondLeibnizBound hS hU.le hV hX hZ₀ hC hJ hZT hsmall'
    hval₁ hval₂ hfirst' hsecond' hrv hrvv'
  simpa only [hs₃,hW,mul_div_assoc,mul_assoc,S] using hh

end CriticalCollapse.RrChainA
