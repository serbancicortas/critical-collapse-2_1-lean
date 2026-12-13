module

public import CriticalCollapse.Proofs.ExtOwnerB.RectangleCS
public import CriticalCollapse.Proofs.ExtOwnerB.CrossIntegrals

@[expose] public section
namespace CriticalCollapse.ExtOwnerB
open Set MeasureTheory

/-- Graph nodes P5IMP-DA3/P5IMP-DA4, integration step
(P51-P52-IMPROVE sections 4.1–4.2): pointwise comparison of continuous
sources is preserved by both backward-rectangle interval integrals. -/
theorem rectangle_integral_mono {a b V : ℝ} {f g : ℝ × ℝ → ℝ}
    (hab : a ≤ b) (hV : 0 ≤ V)
    (hf : ContinuousOn f (Icc a b ×ˢ Icc 0 V))
    (hg : ContinuousOn g (Icc a b ×ˢ Icc 0 V))
    (hfg : ∀ p ∈ Icc a b ×ˢ Icc 0 V, f p ≤ g p) :
    (∫ s in a..b, ∫ v in 0..V, f (s,v)) ≤ ∫ s in a..b, ∫ v in 0..V, g (s,v) := by
  apply intervalIntegral.integral_mono_on hab
    (rectangle_outer_integrable hab hV hf) (rectangle_outer_integrable hab hV hg)
  intro s hs
  apply intervalIntegral.integral_mono_on hV
    ((hf.comp (continuous_const.prodMk continuous_id).continuousOn (fun v hv => ⟨hs,hv⟩)).intervalIntegrable_of_Icc hV)
    ((hg.comp (continuous_const.prodMk continuous_id).continuousOn (fun v hv => ⟨hs,hv⟩)).intervalIntegrable_of_Icc hV)
  intro v hv
  exact hfg (s,v) ⟨hs,hv⟩

/-- Graph node P5IMP-DA3, Cauchy–Schwarz step
(P51-P52-IMPROVE section 4.2): the source's incoming |u| weight
and favorable outgoing |u| inverse weight cancel in the cross integral. -/
theorem weighted_rectangle_cs {u b V A B : ℝ} {f g : ℝ × ℝ → ℝ}
    (hub : u ≤ b) (hb : b < 0) (hV : 0 ≤ V) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hf : ContinuousOn f (Icc u b ×ˢ Icc 0 V))
    (hg : ContinuousOn g (Icc u b ×ˢ Icc 0 V))
    (hff : (∫ s in u..b, ∫ v in 0..V, |s| *(f (s,v))^2) ≤ A^2)
    (hgg : (∫ s in u..b, ∫ v in 0..V, |s|⁻¹*(g (s,v))^2) ≤ B^2) :
    (∫ s in u..b, ∫ v in 0..V, |f (s,v)*g (s,v)|) ≤ A*B := by
  have hx (p : ℝ × ℝ) (hp : p ∈ Icc u b ×ˢ Icc 0 V) : 0 < |p.1| :=
    abs_pos.mpr (hp.1.2.trans_lt hb).ne
  have hp (e : ℝ) : ContinuousOn (fun p : ℝ × ℝ => |p.1|^e) (Icc u b ×ˢ Icc 0 V) :=
    continuous_fst.abs.continuousOn.rpow_const (fun p hp => Or.inl (ne_of_gt (hx p hp)))
  let F := fun p : ℝ × ℝ => |p.1|^(1/2:ℝ)*f p
  let G := fun p : ℝ × ℝ => |p.1|^(-1/2:ℝ)*g p
  have hF : ContinuousOn F (Icc u b ×ˢ Icc 0 V) := (hp _).mul hf
  have hG : ContinuousOn G (Icc u b ×ˢ Icc 0 V) := (hp _).mul hg
  have hsquare (x y e : ℝ) (hx : 0 ≤ x) : (x^e*y)^2 = x^(e*2)*y^2 := by
    rw [mul_pow,← Real.rpow_natCast _ 2,← Real.rpow_mul hx]
    norm_num
  have hFF : (∫ s in u..b, ∫ v in 0..V, (F (s,v))^2) ≤ A^2 := by
    convert hff using 1
    apply intervalIntegral.integral_congr
    intro s _
    apply intervalIntegral.integral_congr
    intro v _
    dsimp only [F]
    rw [hsquare _ _ _ (abs_nonneg s)]
    norm_num
  have hGG : (∫ s in u..b, ∫ v in 0..V, (G (s,v))^2) ≤ B^2 := by
    convert hgg using 1
    apply intervalIntegral.integral_congr
    intro s _
    apply intervalIntegral.integral_congr
    intro v _
    dsimp only [G]
    rw [hsquare _ _ _ (abs_nonneg s)]
    norm_num [Real.rpow_neg_one]
  have hh := rectangle_product_bound hub hV hA hB hF hG hFF hGG
  apply le_trans _ hh
  apply le_of_eq
  apply intervalIntegral.integral_congr
  intro s hs
  rw [uIcc_of_le hub] at hs
  apply intervalIntegral.integral_congr
  intro v _
  dsimp only [F,G]
  rw [show (|s|^(1/2:ℝ)*f (s,v))*(|s|^(-1/2:ℝ)*g (s,v)) =
      (|s|^(1/2:ℝ)*|s|^(-1/2:ℝ))*(f (s,v)*g (s,v)) by ring,
    ← Real.rpow_add (abs_pos.mpr (hs.2.trans_lt hb).ne)]
  norm_num

/-- Graph nodes P5IMP-DA3/P5IMP-DA4, A3d integration
(P51-P52-IMPROVE sections 4.1–4.2): the pointwise incoming square
bound supplies a cubic V bulk bound, including zero-length intervals. -/
theorem incoming_square_bulk {u b V A : ℝ} {f : ℝ × ℝ → ℝ}
    (hub : u ≤ b) (hV : 0 ≤ V) (_hA : 0 ≤ A)
    (hf : ContinuousOn f (Icc u b ×ˢ Icc 0 V))
    (hflux : ∀ v ∈ Icc 0 V, (∫ s in u..b, |s| *(f (s,v))^2) ≤ A^2*v^2) :
    (∫ s in u..b, ∫ v in 0..V, |s| *(f (s,v))^2) ≤ A^2*V^3 := by
  have hw : ContinuousOn (fun p : ℝ × ℝ => |p.1| *(f p)^2) (Icc u b ×ˢ Icc 0 V) :=
    continuous_fst.abs.continuousOn.mul (hf.pow 2)
  change (∫ s in u..b, ∫ v in 0..V, (fun p : ℝ × ℝ => |p.1| *(f p)^2) (s,v)) ≤ _
  rw [rectangle_integral_swap hub hV hw]
  have hswap : ContinuousOn (fun p : ℝ × ℝ => |p.2| *(f (p.2,p.1))^2) (Icc 0 V ×ˢ Icc u b) :=
    hw.comp (continuous_snd.prodMk continuous_fst).continuousOn (fun p hp => ⟨hp.2,hp.1⟩)
  have hh := intervalIntegral.integral_mono_on (μ := volume) hV
    (rectangle_outer_integrable hV hub hswap)
    ((continuousOn_const.mul (continuousOn_id.pow 2)).intervalIntegrable_of_Icc hV) hflux
  change (∫ v in 0..V, ∫ s in u..b, |s| *(f (s,v))^2) ≤ ∫ v in 0..V, A^2*v^2 at hh
  rw [intervalIntegral.integral_const_mul] at hh
  have hi : (∫ v in 0..V, v^2) = V^3/3 := by norm_num [integral_pow]
  rw [hi] at hh
  nlinarith [sq_nonneg A,show 0 ≤ V^3 by positivity]

/-- Graph nodes P5IMP-DA3/P5IMP-DA4, forcing integration
(P51-P52-IMPROVE sections 4.1–4.2): a square forcing bound has the
required cubic V bulk weight with an endpoint-uniform coefficient. -/
theorem rectangle_power_cubic {u b V A q : ℝ} {f : ℝ × ℝ → ℝ}
    (hub : u ≤ b) (hb : b < 0) (hV : 0 ≤ V) (hA : 0 ≤ A) (hq : 1 ≤ q)
    (hf : ContinuousOn f (Icc u b ×ˢ Icc 0 V))
    (hpoint : ∀ s ∈ Icc u b, ∀ v ∈ Icc 0 V, |f (s,v)| ≤ A*v^2*|s|^(q-1)) :
    |∫ s in u..b, ∫ v in 0..V, f (s,v)| ≤ A*V^3*|u|^q := by
  have hh := potential_cross_integral hub hb hV (mul_nonneg hA hV) hq hf
    (by
      intro s hs v hv
      have hsq : v^2 ≤ V*v := by nlinarith [hv.1,hv.2]
      have hm := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsq hA)
        (Real.rpow_nonneg (abs_nonneg s) (q-1))
      apply (hpoint s hs v hv).trans
      convert hm using 1; ring)
  convert hh using 1
  ring

end CriticalCollapse.ExtOwnerB
