module

public import CriticalCollapse.Proofs.Ext244.EnergyCalculus
public import CriticalCollapse.Proofs.Ext244.EnergyAlgebra

@[expose] public section
namespace CriticalCollapse.Ext244
open Set MeasureTheory

/-- Graph node P:energy-estimate-dv-ext#energy-multiplier-argument
(source L2081–2083; STATEMENTS-S5-S6 L344–348): integrate the two source
multipliers for continuous first derivatives X,Y with continuous mixed
jet H. These are the characteristic derivatives of a classical wave
solution; the root below derives their relation by within-domain Schwarz.
The coefficient depends only on c₀,C₀, before w, rectangle and fields. -/
theorem energyEstimates_of_characteristicDerivatives
    (c₀ C₀ : ℝ) (hc : 0 < c₀) (hC : 0 ≤ C₀) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (w a b V : ℝ), a ≤ b → b < 0 → 0 ≤ V →
      ∀ (A B X Y H F : ℝ × ℝ → ℝ),
      ContinuousOn X (Icc a b ×ˢ Icc 0 V) →
      ContinuousOn Y (Icc a b ×ˢ Icc 0 V) →
      ContinuousOn H (Icc a b ×ˢ Icc 0 V) →
      ContinuousOn F (Icc a b ×ˢ Icc 0 V) →
      (∀ p ∈ Icc a b ×ˢ Icc 0 V,
        HasDerivWithinAt (fun x => Y (x,p.2)) (H p) (Icc a b) p.1) →
      (∀ p ∈ Icc a b ×ˢ Icc 0 V,
        HasDerivWithinAt (fun y => X (p.1,y)) (H p) (Icc 0 V) p.2) →
      (∀ p ∈ Icc a b ×ˢ Icc 0 V,
        -C₀/|p.1| ≤ A p ∧ A p ≤ -c₀/|p.1| ∧
        0 ≤ B p ∧ B p ≤ C₀*|p.1|^w) →
      (∀ p ∈ Icc a b ×ˢ Icc 0 V, 2*H p+A p*Y p+B p*X p = F p) →
      ((∫ y in 0..V, Y (a,y)^2) +
        (∫ x in a..b, ∫ y in 0..V, |x|⁻¹*Y (x,y)^2) ≤
        C*((∫ y in 0..V, Y (b,y)^2) +
          ∫ x in a..b, ∫ y in 0..V, |x|^(2*w+1)*X (x,y)^2+|x| *F (x,y)^2)) ∧
      ((∫ x in a..b, |x| *X (x,V)^2) ≤
        C*((∫ x in a..b, |x| *X (x,0)^2) +
          ∫ x in a..b, ∫ y in 0..V, |X (x,y)*Y (x,y)|+|x| *|F (x,y)*X (x,y)|)) := by
  let M := (C₀^2+1)/c₀
  let D := 1+2/c₀
  let C := 1+D*(1+M)+max C₀ 1
  have hM : 0 < M := by dsimp [M]; positivity
  have hD : 0 < D := by dsimp [D]; positivity
  have hCpos : 0 < C := by dsimp [C]; have hm : 0 < max C₀ 1 := lt_of_lt_of_le (by norm_num) (le_max_right _ _); positivity
  have h1C : 1 ≤ C := by dsimp [C]; have hm := le_max_right C₀ 1; nlinarith [mul_pos hD (by linarith : 0 < 1+M)]
  have hDC : D*(1+M) ≤ C := by dsimp [C]; have hm := le_max_right C₀ 1; linarith
  have hCC : max C₀ 1 ≤ C := by dsimp [C]; nlinarith [mul_pos hD (by linarith : 0 < 1+M)]
  refine ⟨C,hCpos,?_⟩
  intro w a b V hab hb hV A B X Y H F hX hY hH hF hYu hXv hAB heq
  let Q := Icc a b ×ˢ Icc 0 V
  have hneg (p : ℝ × ℝ) (hp : p ∈ Q) : p.1 < 0 := hp.1.2.trans_lt hb
  have hxpos (p : ℝ × ℝ) (hp : p ∈ Q) : 0 < |p.1| := abs_pos.mpr (hneg p hp).ne
  have hweight : ContinuousOn (fun p : ℝ × ℝ => |p.1|⁻¹) Q :=
    continuousOn_fst.abs.inv₀ (fun p hp => (hxpos p hp).ne')
  have hpower : ContinuousOn (fun p : ℝ × ℝ => |p.1|^(2*w+1)) Q :=
    continuousOn_fst.abs.rpow_const (fun p hp => Or.inl (hxpos p hp).ne')
  let Z := fun p : ℝ × ℝ => |p.1|⁻¹*Y p^2
  let R := fun p : ℝ × ℝ => |p.1|^(2*w+1)*X p^2+|p.1| *F p^2
  have hZ : ContinuousOn Z Q := hweight.mul (hY.pow 2)
  have hR : ContinuousOn R Q := (hpower.mul (hX.pow 2)).add (continuousOn_fst.abs.mul (hF.pow 2))
  have hmul := energy_integral_mono hab hV
    (((continuousOn_const.mul hY).mul hH).add (continuousOn_const.mul hZ))
    (continuousOn_const.mul hR)
    (fun p hp => energy_multiplier_dV (hxpos p hp) hc hC (hAB p hp).2.1
      (hAB p hp).2.2.1 (hAB p hp).2.2.2 (heq p hp))
  have hsum := energy_integral_add hab hV
    (f := fun p => -2*Y p*H p) (g := fun p => (c₀/2)*Z p)
    ((continuousOn_const.mul hY).mul hH) (continuousOn_const.mul hZ)
  simp only [Pi.add_apply,Pi.mul_apply] at hmul
  rw [hsum,energy_square_flux hab hV hY hH hYu] at hmul
  simp only [intervalIntegral.integral_const_mul] at hmul
  have hz0 : 0 ≤ ∫ x in a..b, ∫ y in 0..V, Z (x,y) :=
    intervalIntegral.integral_nonneg hab (fun x _ => intervalIntegral.integral_nonneg hV (fun y _ => by dsimp [Z]; positivity))
  have hr0 : 0 ≤ ∫ x in a..b, ∫ y in 0..V, R (x,y) :=
    intervalIntegral.integral_nonneg hab (fun x _ => intervalIntegral.integral_nonneg hV (fun y _ => by dsimp [R]; positivity))
  have hb0 : 0 ≤ ∫ y in 0..V, Y (b,y)^2 := intervalIntegral.integral_nonneg hV (fun y _ => sq_nonneg _)
  have ha0 : 0 ≤ ∫ y in 0..V, Y (a,y)^2 := intervalIntegral.integral_nonneg hV (fun y _ => sq_nonneg _)
  constructor
  · have hh : (∫ y in 0..V, Y (a,y)^2)+(∫ x in a..b, ∫ y in 0..V, Z (x,y)) ≤
        D*((∫ y in 0..V, Y (a,y)^2)+(c₀/2)*(∫ x in a..b, ∫ y in 0..V, Z (x,y))) := by
      have hD1 : 1 ≤ D := by dsimp [D]; linarith [show 0 < 2/c₀ by positivity]
      have hDc : 1 ≤ D*(c₀/2) := by
        have he : D*(c₀/2) = 1+c₀/2 := by dsimp [D]; field_simp; ring
        rw [he]; linarith
      nlinarith [mul_le_mul_of_nonneg_right hD1 ha0,mul_le_mul_of_nonneg_right hDc hz0]
    calc
      _ ≤ D*((∫ y in 0..V, Y (b,y)^2)+M*(∫ x in a..b, ∫ y in 0..V, R (x,y))) :=
        hh.trans (mul_le_mul_of_nonneg_left (by linarith only [hmul]) hD.le)
      _ ≤ D*((1+M)*((∫ y in 0..V, Y (b,y)^2)+(∫ x in a..b, ∫ y in 0..V, R (x,y)))) := by
        gcongr
        nlinarith [mul_nonneg hM.le hb0]
      _ ≤ C*((∫ y in 0..V, Y (b,y)^2)+(∫ x in a..b, ∫ y in 0..V, R (x,y))) := by
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right hDC (add_nonneg hb0 hr0)
  · let S := fun p : ℝ × ℝ => |X p*Y p|+|p.1| *|F p*X p|
    have hS : ContinuousOn S Q := (hX.mul hY).abs.add (continuousOn_fst.abs.mul (hF.mul hX).abs)
    have hrow (x : ℝ) (hx : x ∈ Icc a b) :
        |x| *X (x,V)^2 ≤ |x| *X (x,0)^2+max C₀ 1*(∫ y in 0..V, S (x,y)) := by
      have hm : MapsTo (fun y : ℝ => (x,y)) (Icc 0 V) Q := fun y hy => ⟨hx,hy⟩
      have hxc := hX.comp (continuous_const.prodMk continuous_id).continuousOn hm
      have hhc := hH.comp (continuous_const.prodMk continuous_id).continuousOn hm
      have hsc := hS.comp (continuous_const.prodMk continuous_id).continuousOn hm
      have hder : ∀ y ∈ Ioo 0 V, HasDerivAt (fun y => |x| *X (x,y)^2) (2*|x| *X (x,y)*H (x,y)) y := by
        intro y hy
        have hh := ((hXv (x,y) ⟨hx,⟨hy.1.le,hy.2.le⟩⟩).hasDerivAt (Icc_mem_nhds hy.1 hy.2)).fun_pow 2
        convert! hh.const_mul |x| using 1
        simp only [Nat.cast_ofNat,Nat.reduceSub,pow_one]
        ring
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hV
        (continuousOn_const.mul (hxc.pow 2)) hder
        (((continuousOn_const.mul hxc).mul hhc).intervalIntegrable_of_Icc hV)
      have hlc : ContinuousOn (fun y => 2*|x| *X (x,y)*H (x,y)) (Icc 0 V) :=
        (continuousOn_const.mul hxc).mul hhc
      have hrc : ContinuousOn (fun y => max C₀ 1*S (x,y)) (Icc 0 V) := continuousOn_const.mul hsc
      have hm := intervalIntegral.integral_mono_on (μ := volume) hV
        (hlc.intervalIntegrable_of_Icc hV) (hrc.intervalIntegrable_of_Icc hV)
        (fun y hy => energy_multiplier_du (hxpos (x,y) ⟨hx,hy⟩) hC (hAB (x,y) ⟨hx,hy⟩).1
          ((hAB (x,y) ⟨hx,hy⟩).2.1.trans
            (div_nonpos_of_nonpos_of_nonneg (by linarith) (abs_nonneg _)))
          (hAB (x,y) ⟨hx,hy⟩).2.2.1 (heq (x,y) ⟨hx,hy⟩))
      simp only [Pi.mul_apply,Pi.pow_apply,Function.comp_apply,id_eq] at hftc
      rw [hftc,intervalIntegral.integral_const_mul] at hm
      linarith only [hm]
    have hline (y : ℝ) (hy : y ∈ Icc 0 V) : ContinuousOn (fun x => |x| *X (x,y)^2) (Icc a b) :=
      continuousOn_id.abs.mul ((hX.comp (continuous_id.prodMk continuous_const).continuousOn (fun x hx => ⟨hx,hy⟩)).pow 2)
    have hh := intervalIntegral.integral_mono_on (μ := volume) hab
      ((hline V ⟨hV,le_rfl⟩).intervalIntegrable_of_Icc hab)
      (((hline 0 ⟨le_rfl,hV⟩).add (continuousOn_const.mul (energy_inner_continuous hV hS))).intervalIntegrable_of_Icc hab)
      hrow
    simp only [Pi.add_apply,Pi.mul_apply] at hh
    rw [intervalIntegral.integral_add (f := fun x => |x| *X (x,0)^2)
      (g := fun x => max C₀ 1*(∫ y in 0..V, S (x,y))) ((hline 0 ⟨le_rfl,hV⟩).intervalIntegrable_of_Icc hab)
      ((continuousOn_const.mul (energy_inner_continuous hV hS)).intervalIntegrable_of_Icc hab),
      intervalIntegral.integral_const_mul] at hh
    have hbottom : 0 ≤ ∫ x in a..b, |x| *X (x,0)^2 := intervalIntegral.integral_nonneg hab (fun x _ => by positivity)
    have hbulk : 0 ≤ ∫ x in a..b, ∫ y in 0..V, S (x,y) :=
      intervalIntegral.integral_nonneg hab (fun x _ => intervalIntegral.integral_nonneg hV (fun y _ => by dsimp [S]; positivity))
    calc
      _ ≤ (∫ x in a..b, |x| *X (x,0)^2)+max C₀ 1*(∫ x in a..b, ∫ y in 0..V, S (x,y)) := hh
      _ ≤ C*((∫ x in a..b, |x| *X (x,0)^2)+(∫ x in a..b, ∫ y in 0..V, S (x,y))) := by
        nlinarith [mul_le_mul_of_nonneg_right h1C hbottom,mul_le_mul_of_nonneg_right hCC hbulk]

end CriticalCollapse.Ext244
