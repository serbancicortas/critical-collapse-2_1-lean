module

public import CriticalCollapse.Proofs.ExtOwnerB.EnergyIntegrals

@[expose] public section
namespace CriticalCollapse.ExtOwnerB
open Set

/-- Graph node P5IMP-DA4, mixed-coefficient square step
(P51-P52-IMPROVE section 4.1): extract the squared LR weight, leaving
exactly the inverse-u outgoing bulk measure. -/
theorem mixed_coefficient_square_bound {u b V L q : ℝ} {α Z : ℝ × ℝ → ℝ}
    (hub : u ≤ b) (hb : b < 0) (hV : 0 ≤ V) (hL : 0 ≤ L) (hq : 0 ≤ q)
    (hα : ContinuousOn α (Icc u b ×ˢ Icc 0 V))
    (hZ : ContinuousOn Z (Icc u b ×ˢ Icc 0 V))
    (hbound : ∀ s ∈ Icc u b, ∀ v ∈ Icc 0 V, |α (s,v)| ≤ L*|s|^(q-1)) :
    (∫ s in u..b, ∫ v in 0..V, |s| *(α (s,v)*Z (s,v))^2) ≤
      L^2*|u|^(2*q)*(∫ s in u..b, ∫ v in 0..V, |s|⁻¹*(Z (s,v))^2) := by
  let R := Icc u b ×ˢ Icc 0 V
  have hx : ∀ p ∈ R, 0 < |p.1| := fun p hp => abs_pos.mpr (hp.1.2.trans_lt hb).ne
  have hweight : ContinuousOn (fun p : ℝ × ℝ => |p.1|⁻¹) R :=
    continuous_fst.abs.continuousOn.inv₀ (fun p hp => (hx p hp).ne')
  have hp : ∀ p ∈ R, |p.1| *(α p*Z p)^2 ≤ L^2*|u|^(2*q)*(|p.1|⁻¹*(Z p)^2) := by
    intro p hp
    have hxu : |p.1| ≤ |u| := by
      rw [abs_of_neg (hp.1.2.trans_lt hb),abs_of_neg (hub.trans_lt hb)]
      linarith [hp.1.1]
    have hc : |p.1| *|α p| ≤ L*|u|^q := by
      have hh := mul_le_mul_of_nonneg_left (hbound p.1 hp.1 p.2 hp.2) (abs_nonneg p.1)
      have he : |p.1| *(L*|p.1|^(q-1)) = L*|p.1|^q := by
        rw [show |p.1| *(L*|p.1|^(q-1)) = L*(|p.1|^(q-1)*|p.1|) by ring,
          ← Real.rpow_add_one (hx p hp).ne']
        congr 2; ring
      rw [he] at hh
      simpa only [intervalIntegral.integral_const_mul] using hh.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (hx p hp).le hxu hq) hL)
    have hs := sq_le_sq₀ (by positivity : 0 ≤ |p.1| *|α p|) (by positivity : 0 ≤ L*|u|^q) |>.2 hc
    have hr : (|u|^q)^2 = |u|^(2*q) := by
      rw [← Real.rpow_natCast _ 2,← Real.rpow_mul (abs_nonneg u)]
      congr 1; ring
    rw [mul_pow,mul_pow,sq_abs,sq_abs,hr] at hs
    have hh := mul_le_mul_of_nonneg_right hs (show 0 ≤ |p.1|⁻¹*(Z p)^2 by positivity)
    have he : (p.1)^2*|p.1|⁻¹ = |p.1| := by rw [← sq_abs]; field_simp [(hx p hp).ne']
    nlinarith [hh]
  have hh := rectangle_integral_mono hub hV
    (continuous_fst.abs.continuousOn.mul ((hα.mul hZ).pow 2))
    (continuousOn_const.mul (hweight.mul (hZ.pow 2))) hp
  change (∫ s in u..b, ∫ v in 0..V, |s| *(α (s,v)*Z (s,v))^2) ≤
    ∫ s in u..b, ∫ v in 0..V, L^2*|u|^(2*q)*(|s|⁻¹*(Z (s,v))^2) at hh
  conv at hh =>
    rhs
    simp only [intervalIntegral.integral_const_mul]
  simpa only [intervalIntegral.integral_const_mul] using hh

/-- Graph node P5IMP-DA4, pure-coefficient square step
(P51-P52-IMPROVE section 4.1): extract the squared pure LR weight
while preserving the incoming bulk measure. -/
theorem pure_coefficient_square_bound {u b V L q : ℝ} {β U : ℝ × ℝ → ℝ}
    (hub : u ≤ b) (hb : b < 0) (hV : 0 ≤ V) (hL : 0 ≤ L) (hq : 0 ≤ q)
    (hβ : ContinuousOn β (Icc u b ×ˢ Icc 0 V))
    (hU : ContinuousOn U (Icc u b ×ˢ Icc 0 V))
    (hbound : ∀ s ∈ Icc u b, ∀ v ∈ Icc 0 V, |β (s,v)| ≤ L*|s|^q) :
    (∫ s in u..b, ∫ v in 0..V, |s| *(β (s,v)*U (s,v))^2) ≤
      L^2*|u|^(2*q)*(∫ s in u..b, ∫ v in 0..V, |s| *(U (s,v))^2) := by
  have hp : ∀ p ∈ Icc u b ×ˢ Icc 0 V,
      |p.1| *(β p*U p)^2 ≤ L^2*|u|^(2*q)*(|p.1| *(U p)^2) := by
    intro p hp
    have hxu : |p.1| ≤ |u| := by
      rw [abs_of_neg (hp.1.2.trans_lt hb),abs_of_neg (hub.trans_lt hb)]
      linarith [hp.1.1]
    have hc := (hbound p.1 hp.1 p.2 hp.2).trans
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (abs_nonneg p.1) hxu hq) hL)
    have hs := sq_le_sq₀ (abs_nonneg (β p)) (by positivity : 0 ≤ L*|u|^q) |>.2 hc
    have hr : (|u|^q)^2 = |u|^(2*q) := by
      rw [← Real.rpow_natCast _ 2,← Real.rpow_mul (abs_nonneg u)]
      congr 1; ring
    rw [sq_abs,mul_pow,hr] at hs
    have hh := mul_le_mul_of_nonneg_right hs (show 0 ≤ |p.1| *(U p)^2 by positivity)
    nlinarith [hh]
  have hh := rectangle_integral_mono hub hV
    (continuous_fst.abs.continuousOn.mul ((hβ.mul hU).pow 2))
    (continuousOn_const.mul (continuous_fst.abs.continuousOn.mul (hU.pow 2))) hp
  change (∫ s in u..b, ∫ v in 0..V, |s| *(β (s,v)*U (s,v))^2) ≤
    ∫ s in u..b, ∫ v in 0..V, L^2*|u|^(2*q)*(|s| *(U (s,v))^2) at hh
  conv at hh =>
    rhs
    simp only [intervalIntegral.integral_const_mul]
  simpa only [intervalIntegral.integral_const_mul] using hh

end CriticalCollapse.ExtOwnerB
