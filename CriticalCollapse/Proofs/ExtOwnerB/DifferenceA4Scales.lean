module

public import CriticalCollapse.Proofs.ExtOwnerB.IncomingDifferenceBulk

@[expose] public section
namespace CriticalCollapse.ExtOwnerB
open Set

/-- Graph node P5IMP-DA4, weight comparison (P51-P52-IMPROVE
section 4.1): every cubic-V bulk scale with a larger u exponent is
bounded by the target quadratic-V scale, including zero V. -/
theorem difference_cubic_scale_bound {ε χ V x q b : ℝ}
    (hε : 0 ≤ ε) (hV : V ∈ Icc 0 1) (hx : 0 < x) (hx1 : x ≤ 1)
    (hbq : b ≤ q) : ε^(2*χ)*V^3*x^q ≤ ε^(2*χ)*V^2*x^b := by
  have hv : V^3 ≤ V^2 := by nlinarith [sq_nonneg V,mul_nonneg (sq_nonneg V) (sub_nonneg.mpr hV.2)]
  have hp := Real.rpow_le_rpow_of_exponent_ge hx hx1 hbq
  exact mul_le_mul (mul_le_mul_of_nonneg_left hv (by positivity)) hp (by positivity) (by positivity)

/-- Graph node P5IMP-DA4, weighted incoming bulk (P51-P52-IMPROVE
section 4.1): EE1's extra coefficient restores two powers of w in A3d.
This is an analytic intermediate on the original derivative domain. -/
theorem difference_weighted_incoming_bulk {a ε T u V w χ η₃ : ℝ} {k i : ℕ}
    {Φ : ℝ × ℝ → ℝ} (hε : 0 < ε) (ha : a < -ε)
    (hu : u ∈ Icc a (-ε)) (hV : V ∈ Icc 0 T) (hw : 0 ≤ w)
    (hi : i+1 ≤ k) (hD : UniqueDiffOn ℝ (Icc a (-ε) ×ˢ Icc 0 T))
    (hΦ : ContDiffOn ℝ k Φ (Icc a (-ε) ×ˢ Icc 0 T))
    (hA3 : ∀ v ∈ Icc 0 V,
      P51x289.incomingDifferenceEnergy (Icc a (-ε) ×ˢ Icc 0 T) Φ a ε i u v ≤
        ε^(2*χ)*v^2*|u|^(2*(i:ℝ)*w+2*η₃)) :
    let D := Icc a (-ε) ×ˢ Icc 0 T
    (∫ s in u..(-ε), ∫ v in 0..V,
      |s|^(2*w+1)*(partialU D ((partialV D)^[i] Φ) (s,v))^2) ≤
        ε^(2*χ)*V^3*|u|^(2*((i:ℝ)+1)*w+2*η₃) := by
  dsimp only
  let D := Icc a (-ε) ×ˢ Icc 0 T
  let R := Icc u (-ε) ×ˢ Icc 0 V
  let U := partialU D ((partialV D)^[i] Φ)
  have hR : R ⊆ D := fun p hp => ⟨⟨hu.1.trans hp.1.1,hp.1.2⟩,hp.2.1,hp.2.2.trans hV.2⟩
  have hUc : ContinuousOn U R := (Calc.contDiffOn_partialU hD
    (Calc.contDiffOn_iterate_partialV hD i 1 (hΦ.of_le (by exact_mod_cast (show 1+i ≤ k by omega))))).continuousOn.mono hR
  have hx : ∀ p ∈ R, 0 < |p.1| := fun p hp => abs_pos.mpr (hp.1.2.trans_lt (neg_neg_of_pos hε)).ne
  have hweight : ContinuousOn (fun p : ℝ × ℝ => |p.1|^(2*w+1)) R :=
    continuous_fst.abs.continuousOn.rpow_const (fun p hp => Or.inl (hx p hp).ne')
  have hh := rectangle_integral_mono hu.2 hV.1 (hweight.mul (hUc.pow 2))
    (continuousOn_const.mul (continuous_fst.abs.continuousOn.mul (hUc.pow 2))) (by
      intro p hp
      have hxu : |p.1| ≤ |u| := by
        rw [abs_of_neg (hp.1.2.trans_lt (neg_neg_of_pos hε)),abs_of_neg (hu.2.trans_lt (neg_neg_of_pos hε))]
        linarith [hp.1.1]
      change |p.1|^(2*w+1)*(U p)^2 ≤ |u|^(2*w)*(|p.1| *(U p)^2)
      rw [Real.rpow_add_one (hx p hp).ne']
      have hs := Real.rpow_le_rpow (hx p hp).le hxu (show 0 ≤ 2*w by linarith)
      nlinarith [mul_le_mul_of_nonneg_right hs (show 0 ≤ |p.1| *(U p)^2 by positivity)])
  change (∫ s in u..(-ε), ∫ v in 0..V, |s|^(2*w+1)*(U (s,v))^2) ≤
    ∫ s in u..(-ε), ∫ v in 0..V, |u|^(2*w)*(|s| *(U (s,v))^2) at hh
  have hint := difference_incoming_square_bulk hε ha hu hV hi hD hΦ hA3
  have hc := mul_le_mul_of_nonneg_left hint (Real.rpow_nonneg (abs_nonneg u) (2*w))
  have hV3 : (V^(3/2:ℝ))^2 = V^3 := by
    rw [← Real.rpow_natCast _ 2,← Real.rpow_mul hV.1]
    norm_num
  have hxU : 0 < |u| := abs_pos.mpr (hu.2.trans_lt (neg_neg_of_pos hε)).ne
  have he : |u|^(2*w)*(ε^χ*V^(3/2:ℝ)*|u|^((i:ℝ)*w+η₃))^2 =
      ε^(2*χ)*V^3*|u|^(2*((i:ℝ)+1)*w+2*η₃) := by
    have hεsq : (ε^χ)^2 = ε^(2*χ) := by
      rw [← Real.rpow_natCast _ 2,← Real.rpow_mul hε.le]
      congr 1; ring
    have hxsq : (|u|^((i:ℝ)*w+η₃))^2 = |u|^(2*((i:ℝ)*w+η₃)) := by
      rw [← Real.rpow_natCast _ 2,← Real.rpow_mul hxU.le]
      congr 1; ring
    rw [mul_pow,mul_pow,hV3,hεsq,hxsq]
    rw [show |u|^(2*w)*(ε^(2*χ)*V^3*|u|^(2*((i:ℝ)*w+η₃))) =
      ε^(2*χ)*V^3*(|u|^(2*w)*|u|^(2*((i:ℝ)*w+η₃))) by ring,← Real.rpow_add hxU]
    congr 2; ring
  rw [he] at hc
  apply hh.trans
  simpa only [intervalIntegral.integral_const_mul] using hc

end CriticalCollapse.ExtOwnerB
