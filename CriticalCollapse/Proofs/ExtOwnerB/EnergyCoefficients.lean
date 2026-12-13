module

public import CriticalCollapse.Proofs.ExtOwnerB.EnergyIntegrals

@[expose] public section
namespace CriticalCollapse.ExtOwnerB
open Set

/-- Graph node P5IMP-DA3, S3d coefficient step
(P51-P52-IMPROVE section 4.2): the mixed log-radius coefficient
cancels the incoming energy weight and leaves its positive u power. -/
theorem mixed_coefficient_cross_bound {u b V L q : ℝ} {α f g : ℝ × ℝ → ℝ}
    (hub : u ≤ b) (hb : b < 0) (hV : 0 ≤ V) (hL : 0 ≤ L) (hq : 0 ≤ q)
    (hα : ContinuousOn α (Icc u b ×ˢ Icc 0 V))
    (hf : ContinuousOn f (Icc u b ×ˢ Icc 0 V))
    (hg : ContinuousOn g (Icc u b ×ˢ Icc 0 V))
    (hbound : ∀ s ∈ Icc u b, ∀ v ∈ Icc 0 V, |α (s,v)| ≤ L*|s|^(q-1)) :
    (∫ s in u..b, ∫ v in 0..V, |s| *|α (s,v)*f (s,v)*g (s,v)|) ≤
      L*|u|^q*(∫ s in u..b, ∫ v in 0..V, |f (s,v)*g (s,v)|) := by
  have hl : ContinuousOn (fun p : ℝ × ℝ => |p.1| *|α p*f p*g p|) (Icc u b ×ˢ Icc 0 V) :=
    continuous_fst.abs.continuousOn.mul ((hα.mul hf).mul hg).abs
  have hr : ContinuousOn (fun p : ℝ × ℝ => L*|u|^q*|f p*g p|) (Icc u b ×ˢ Icc 0 V) :=
    continuousOn_const.mul (hf.mul hg).abs
  have hh := rectangle_integral_mono hub hV hl hr (by
    intro p hp
    have hx : 0 < |p.1| := abs_pos.mpr (hp.1.2.trans_lt hb).ne
    have hxu : |p.1| ≤ |u| := by
      rw [abs_of_neg (hp.1.2.trans_lt hb),abs_of_neg (hub.trans_lt hb)]
      linarith [hp.1.1]
    have hc : |p.1| *|α p| ≤ L*|u|^q := by
      have hm := mul_le_mul_of_nonneg_left (hbound p.1 hp.1 p.2 hp.2) (abs_nonneg p.1)
      have he : |p.1| *(L*|p.1|^(q-1)) = L*|p.1|^q := by
        rw [show |p.1| *(L*|p.1|^(q-1)) = L*(|p.1|^(q-1)*|p.1|) by ring,
          ← Real.rpow_add_one hx.ne']
        congr 2
        ring
      rw [he] at hm
      exact hm.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hx.le hxu hq) hL)
    rw [show α p*f p*g p = α p*(f p*g p) by ring,abs_mul]
    have hm := mul_le_mul_of_nonneg_right hc (abs_nonneg (f p*g p))
    convert hm using 1; ring)
  change (∫ s in u..b, ∫ v in 0..V, |s| *|α (s,v)*f (s,v)*g (s,v)|) ≤ _ at hh
  rw [rectangle_integral_const_mul (L*|u|^q) (fun p => |f p*g p|)] at hh
  exact hh

/-- Graph node P5IMP-DA3, S4d coefficient step
(P51-P52-IMPROVE section 4.2): the pure log-radius coefficient leaves
its positive u power multiplying the incoming/incoming cross integral. -/
theorem pure_coefficient_cross_bound {u b V L q : ℝ} {β f g : ℝ × ℝ → ℝ}
    (hub : u ≤ b) (hb : b < 0) (hV : 0 ≤ V) (hL : 0 ≤ L) (hq : 0 ≤ q)
    (hβ : ContinuousOn β (Icc u b ×ˢ Icc 0 V))
    (hf : ContinuousOn f (Icc u b ×ˢ Icc 0 V))
    (hg : ContinuousOn g (Icc u b ×ˢ Icc 0 V))
    (hbound : ∀ s ∈ Icc u b, ∀ v ∈ Icc 0 V, |β (s,v)| ≤ L*|s|^q) :
    (∫ s in u..b, ∫ v in 0..V, |s| *|β (s,v)*f (s,v)*g (s,v)|) ≤
      L*|u|^q*(∫ s in u..b, ∫ v in 0..V, |s| *|f (s,v)*g (s,v)|) := by
  have hl : ContinuousOn (fun p : ℝ × ℝ => |p.1| *|β p*f p*g p|) (Icc u b ×ˢ Icc 0 V) :=
    continuous_fst.abs.continuousOn.mul ((hβ.mul hf).mul hg).abs
  have hr : ContinuousOn (fun p : ℝ × ℝ => L*|u|^q*(|p.1| *|f p*g p|)) (Icc u b ×ˢ Icc 0 V) :=
    continuousOn_const.mul (continuous_fst.abs.continuousOn.mul (hf.mul hg).abs)
  have hh := rectangle_integral_mono hub hV hl hr (by
    intro p hp
    have hxu : |p.1| ≤ |u| := by
      rw [abs_of_neg (hp.1.2.trans_lt hb),abs_of_neg (hub.trans_lt hb)]
      linarith [hp.1.1]
    have hc := (hbound p.1 hp.1 p.2 hp.2).trans
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (abs_nonneg p.1) hxu hq) hL)
    rw [show β p*f p*g p = β p*(f p*g p) by ring,abs_mul]
    have hm := mul_le_mul_of_nonneg_right hc (abs_nonneg (f p*g p))
    nlinarith [mul_le_mul_of_nonneg_left hm (abs_nonneg p.1)])
  change (∫ s in u..b, ∫ v in 0..V, |s| *|β (s,v)*f (s,v)*g (s,v)|) ≤ _ at hh
  rw [rectangle_integral_const_mul (L*|u|^q) (fun p => |p.1| *|f p*g p|)] at hh
  exact hh

end CriticalCollapse.ExtOwnerB
