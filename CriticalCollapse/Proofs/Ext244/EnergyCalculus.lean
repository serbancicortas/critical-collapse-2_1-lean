module

public import CriticalCollapse.Proofs.Calc.Schwarz
public import Mathlib

@[expose] public section
namespace CriticalCollapse.Ext244
open Set MeasureTheory

/-- Graph node P:energy-estimate-dv-ext#energy-multiplier-argument
(STATEMENTS-S5-S6 L344–348): continuity of a fixed vertical integral on
the closed source rectangle. The extension is only an integration tool. -/
theorem energy_inner_continuous {a b V : ℝ} (hV : 0 ≤ V)
    {f : ℝ × ℝ → ℝ} (hf : ContinuousOn f (Icc a b ×ˢ Icc 0 V)) :
    ContinuousOn (fun x => ∫ y in 0..V, f (x,y)) (Icc a b) := by
  let Q := Icc a b ×ˢ Icc 0 V
  let F : C(Q,ℝ) := ⟨fun p => f p,hf.domRestrict⟩
  obtain ⟨G,hG⟩ := F.exists_restrict_eq (isCompact_Icc.prod isCompact_Icc).isClosed
  have hGe (p : ℝ × ℝ) (hp : p ∈ Q) : G p = f p :=
    congrArg (fun H : C(Q,ℝ) => H ⟨p,hp⟩) hG
  have hc : Continuous (fun x : ℝ => ∫ y in 0..V, G (x,y)) := by
    apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
      (f := fun x : ℝ => fun y : ℝ => G (x,y))
    · fun_prop
    · exact continuous_const
  apply hc.continuousOn.congr
  intro x hx
  apply intervalIntegral.integral_congr
  intro y hy
  rw [uIcc_of_le hV] at hy
  exact (hGe (x,y) ⟨hx,hy⟩).symm

/-- Graph node P:energy-estimate-dv-ext#energy-multiplier-argument
(STATEMENTS-S5-S6 L344–348): Fubini on the compact source rectangle. -/
theorem energy_integral_swap {a b V : ℝ} (hab : a ≤ b) (hV : 0 ≤ V)
    {f : ℝ × ℝ → ℝ} (hf : ContinuousOn f (Icc a b ×ˢ Icc 0 V)) :
    (∫ x in a..b, ∫ y in 0..V, f (x,y)) =
      ∫ y in 0..V, ∫ x in a..b, f (x,y) := by
  have hi : IntegrableOn f (Icc a b ×ˢ Icc 0 V) volume :=
    hf.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
  apply intervalIntegral_intervalIntegral_swap
  rw [uIoc_of_le hab,uIoc_of_le hV]
  exact hi.mono_set (prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)

/-- Graph node P:energy-estimate-dv-ext#energy-multiplier-argument
(STATEMENTS-S5-S6 L344–348): integration preserves pointwise inequalities. -/
theorem energy_integral_mono {a b V : ℝ} (hab : a ≤ b) (hV : 0 ≤ V)
    {f g : ℝ × ℝ → ℝ}
    (hf : ContinuousOn f (Icc a b ×ˢ Icc 0 V))
    (hg : ContinuousOn g (Icc a b ×ˢ Icc 0 V))
    (hle : ∀ p ∈ Icc a b ×ˢ Icc 0 V, f p ≤ g p) :
    (∫ x in a..b, ∫ y in 0..V, f (x,y)) ≤
      ∫ x in a..b, ∫ y in 0..V, g (x,y) := by
  apply intervalIntegral.integral_mono_on hab
    ((energy_inner_continuous hV hf).intervalIntegrable_of_Icc hab)
    ((energy_inner_continuous hV hg).intervalIntegrable_of_Icc hab)
  intro x hx
  have hm : MapsTo (fun y : ℝ => (x,y)) (Icc 0 V) (Icc a b ×ˢ Icc 0 V) :=
    fun y hy => ⟨hx,hy⟩
  exact intervalIntegral.integral_mono_on hV
    ((hf.comp (continuous_const.prodMk continuous_id).continuousOn hm).intervalIntegrable_of_Icc hV)
    ((hg.comp (continuous_const.prodMk continuous_id).continuousOn hm).intervalIntegrable_of_Icc hV)
    (fun y hy => hle (x,y) ⟨hx,hy⟩)

/-- Graph node P:energy-estimate-dv-ext#energy-multiplier-argument
(STATEMENTS-S5-S6 L344–348): linearity of the iterated source integral. -/
theorem energy_integral_add {a b V : ℝ} (hab : a ≤ b) (hV : 0 ≤ V)
    {f g : ℝ × ℝ → ℝ}
    (hf : ContinuousOn f (Icc a b ×ˢ Icc 0 V))
    (hg : ContinuousOn g (Icc a b ×ˢ Icc 0 V)) :
    (∫ x in a..b, ∫ y in 0..V, (f (x,y)+g (x,y))) =
      (∫ x in a..b, ∫ y in 0..V, f (x,y)) +
        ∫ x in a..b, ∫ y in 0..V, g (x,y) := by
  have hi (h : ℝ × ℝ → ℝ) (hh : ContinuousOn h (Icc a b ×ˢ Icc 0 V)) (x : ℝ) (hx : x ∈ Icc a b) :
      IntervalIntegrable (fun y => h (x,y)) volume 0 V :=
    (hh.comp (continuous_const.prodMk continuous_id).continuousOn
      (fun y hy => ⟨hx,hy⟩)).intervalIntegrable_of_Icc hV
  calc
    _ = ∫ x in a..b, ((∫ y in 0..V, f (x,y))+(∫ y in 0..V, g (x,y))) := by
      apply intervalIntegral.integral_congr
      intro x hx
      rw [uIcc_of_le hab] at hx
      exact intervalIntegral.integral_add (hi f hf x hx) (hi g hg x hx)
    _ = _ := intervalIntegral.integral_add
      ((energy_inner_continuous hV hf).intervalIntegrable_of_Icc hab)
      ((energy_inner_continuous hV hg).intervalIntegrable_of_Icc hab)

/-- Graph node P:energy-estimate-dv-ext#energy-multiplier-argument
(STATEMENTS-S5-S6 L344–348): the square-flux FTC needs only a continuous
mixed derivative, not a full second differential of the scalar. -/
theorem energy_square_flux {a b V : ℝ} (hab : a ≤ b) (hV : 0 ≤ V)
    {Y H : ℝ × ℝ → ℝ}
    (hY : ContinuousOn Y (Icc a b ×ˢ Icc 0 V))
    (hH : ContinuousOn H (Icc a b ×ˢ Icc 0 V))
    (hd : ∀ p ∈ Icc a b ×ˢ Icc 0 V,
      HasDerivWithinAt (fun x => Y (x,p.2)) (H p) (Icc a b) p.1) :
    (∫ x in a..b, ∫ y in 0..V, -2*Y (x,y)*H (x,y)) =
      (∫ y in 0..V, Y (a,y)^2) - ∫ y in 0..V, Y (b,y)^2 := by
  have hprod : ContinuousOn (fun p => -2*Y p*H p) (Icc a b ×ˢ Icc 0 V) :=
    (continuousOn_const.mul hY).mul hH
  rw [energy_integral_swap hab hV hprod]
  have hs (x : ℝ) (hx : x ∈ Icc a b) :
      ContinuousOn (fun y => Y (x,y)^2) (Icc 0 V) :=
    (hY.comp (continuous_const.prodMk continuous_id).continuousOn (fun y hy => ⟨hx,hy⟩)).pow 2
  rw [← intervalIntegral.integral_sub
    ((hs a ⟨le_rfl,hab⟩).intervalIntegrable_of_Icc hV)
    ((hs b ⟨hab,le_rfl⟩).intervalIntegrable_of_Icc hV)]
  apply intervalIntegral.integral_congr
  intro y hy
  rw [uIcc_of_le hV] at hy
  have hc : ContinuousOn (fun x => Y (x,y)^2) (Icc a b) :=
    (hY.comp (continuous_id.prodMk continuous_const).continuousOn (fun x hx => ⟨hx,hy⟩)).pow 2
  have hi : IntervalIntegrable (fun x => 2*Y (x,y)*H (x,y)) volume a b :=
    (((continuousOn_const.mul hY).mul hH).comp
      (continuous_id.prodMk continuous_const).continuousOn (fun x hx => ⟨hx,hy⟩)).intervalIntegrable_of_Icc hab
  have he' : (∫ x in a..b, 2*Y (x,y)*H (x,y)) = Y (b,y)^2-Y (a,y)^2 := by
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab hc _ hi
    intro x hx
    simpa only [Nat.cast_ofNat,Nat.reduceSub,pow_one] using!
      ((hd (x,y) ⟨⟨hx.1.le,hx.2.le⟩,hy⟩).hasDerivAt
        (Icc_mem_nhds hx.1 hx.2)).fun_pow 2
  calc
    _ = -(∫ x in a..b, 2*Y (x,y)*H (x,y)) := by
      rw [← intervalIntegral.integral_neg]
      apply intervalIntegral.integral_congr
      intro x _hx
      dsimp only
      ring
    _ = _ := by rw [he']; ring

end CriticalCollapse.Ext244
