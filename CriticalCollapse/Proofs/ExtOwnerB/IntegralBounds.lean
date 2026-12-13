module

public import Mathlib

@[expose] public section
namespace CriticalCollapse.ExtOwnerB
open Set

/-- Graph node P5IMP-DA2, analytic step (P51-P52-IMPROVE section 4.3):
Cauchy–Schwarz on a closed interval with prescribed nonnegative L2 bounds.
The two amplitudes may vanish. -/
theorem integral_product_bound {a b A B : ℝ} {f g : ℝ → ℝ}
    (hab : a ≤ b) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hf : ContinuousOn f (Icc a b)) (hg : ContinuousOn g (Icc a b))
    (hff : (∫ s in a..b, (f s)^2) ≤ A^2)
    (hgg : (∫ s in a..b, (g s)^2) ≤ B^2) :
    (∫ s in a..b, |f s*g s|) ≤ A*B := by
  let P := ∫ s in a..b, |f s*g s|
  have hiF : IntervalIntegrable (fun s => (f s)^2) MeasureTheory.volume a b := (hf.pow 2).intervalIntegrable_of_Icc hab
  have hiG : IntervalIntegrable (fun s => (g s)^2) MeasureTheory.volume a b := (hg.pow 2).intervalIntegrable_of_Icc hab
  have hiP : IntervalIntegrable (fun s => |f s*g s|) MeasureTheory.volume a b := ((hf.mul hg).abs).intervalIntegrable_of_Icc hab
  have hn : 0 ≤ P := intervalIntegral.integral_nonneg_of_forall hab (fun s => abs_nonneg _)
  have hquad (t : ℝ) : 0 ≤ A^2*t^2-2*P*t+B^2 := by
    have hs : 0 ≤ ∫ s in a..b, (t*|f s|-|g s|)^2 :=
      intervalIntegral.integral_nonneg_of_forall hab (fun s => sq_nonneg _)
    have he : (∫ s in a..b, (t*|f s|-|g s|)^2) =
        t^2*(∫ s in a..b, (f s)^2)-2*t*P+(∫ s in a..b, (g s)^2) := by
      have heq : (fun s => (t*|f s|-|g s|)^2) =
          fun s => t^2*(f s)^2-(2*t)*|f s*g s|+(g s)^2 := by
        funext s
        rw [abs_mul]
        nlinarith [sq_abs (f s),sq_abs (g s)]
      rw [heq,intervalIntegral.integral_add ((hiF.const_mul _).sub (hiP.const_mul _)) hiG,
        intervalIntegral.integral_sub (hiF.const_mul _) (hiP.const_mul _),
        intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul]
    rw [he] at hs
    have hh := mul_le_mul_of_nonneg_left hff (sq_nonneg t)
    nlinarith
  by_cases hAz : A = 0
  · subst A
    by_contra hbad
    have hp : 0 < P := by simpa only [zero_mul,not_le] using hbad
    have hh := hquad ((B^2+1)/(2*P))
    have he : 2*P*((B^2+1)/(2*P)) = B^2+1 := by field_simp
    simp only [ne_eq,zero_pow,OfNat.ofNat_ne_zero,not_false_eq_true,zero_mul,zero_sub] at hh
    nlinarith
  · have hAp : 0 < A := lt_of_le_of_ne hA (Ne.symm hAz)
    have hh := hquad (P/A^2)
    have he : A^2*(P/A^2)^2-2*P*(P/A^2)+B^2 = B^2-P^2/A^2 := by field_simp; ring
    rw [he] at hh
    have hp2 : P^2 ≤ A^2*B^2 := by
      have hm := mul_nonneg (sq_nonneg A) hh
      have he' : A^2*(B^2-P^2/A^2) = A^2*B^2-P^2 := by field_simp
      rw [he'] at hm
      linarith
    change P ≤ A*B
    nlinarith [mul_nonneg hA hB]

/-- Graph node P5IMP-DA2, analytic step (P51-P52-IMPROVE section 4.3):
the positive-power integral is uniform as the negative endpoint tends to
zero; the coefficient is the reciprocal of the positive power. -/
theorem negative_power_integral {u b q : ℝ} (hub : u ≤ b) (hb : b < 0) (hq : 0 < q) :
    (∫ s in u..b, |s|^(q-1)) ≤ |u|^q/q := by
  have hpos : ∀ s ∈ Icc u b, 0 < -s := fun s hs => neg_pos.mpr (hs.2.trans_lt hb)
  have hder : ∀ s ∈ Icc u b,
      HasDerivAt (fun t : ℝ => -((-t)^q)/q) ((-s)^(q-1)) s := by
    intro s hs
    have hd := ((hasDerivAt_id s).neg.rpow_const (p := q) (Or.inl (ne_of_gt (hpos s hs)))).neg.div_const q
    convert hd using 1
    dsimp only [Pi.neg_apply, id_eq]
    field_simp
    rfl
  have hc : ContinuousOn (fun s : ℝ => (-s)^(q-1)) (Icc u b) :=
    continuousOn_neg.rpow_const (fun s hs => Or.inl (ne_of_gt (hpos s hs)))
  have hi : (∫ s in u..b, (-s)^(q-1)) = -((-b)^q)/q- -((-u)^q)/q := by
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hub
      (fun s hs => (hder s hs).continuousAt.continuousWithinAt)
      (fun s hs => hder s ⟨hs.1.le,hs.2.le⟩) (hc.intervalIntegrable_of_Icc hub)
  have he : (∫ s in u..b, |s|^(q-1)) = ∫ s in u..b, (-s)^(q-1) := by
    apply intervalIntegral.integral_congr
    intro s hs
    rw [uIcc_of_le hub] at hs
    dsimp only
    rw [abs_of_neg (hs.2.trans_lt hb)]
  rw [he,hi,abs_of_neg (hub.trans_lt hb)]
  have hn : 0 ≤ (-b)^q/q := div_nonneg (Real.rpow_nonneg (by linarith) _) hq.le
  simp only [neg_div] at *
  linarith

/-- Graph node P5IMP-DA2, analytic step (P51-P52-IMPROVE section 4.3):
the incoming weighted square integral controls a scalar cross term.
For q at least one half the moment is bounded without an endpoint loss. -/
theorem weighted_energy_l1 {u b q H : ℝ} {g : ℝ → ℝ}
    (hub : u ≤ b) (hb : b < 0) (hq : (1/2:ℝ) ≤ q) (hH : 0 ≤ H)
    (hg : ContinuousOn g (Icc u b))
    (hflux : (∫ s in u..b, |s| *(g s)^2) ≤ H^2) :
    (∫ s in u..b, |s|^q*|g s|) ≤ |u|^q*H := by
  have hx : 0 < |u| := abs_pos.mpr (hub.trans_lt hb).ne
  have hspos (s : ℝ) (hs : s ∈ Icc u b) : 0 < |s| :=
    abs_pos.mpr (hs.2.trans_lt hb).ne
  have hxle (s : ℝ) (hs : s ∈ Icc u b) : |s| ≤ |u| := by
    rw [abs_of_neg (hs.2.trans_lt hb),abs_of_neg (hub.trans_lt hb)]
    linarith [hs.1]
  have hp (e : ℝ) : ContinuousOn (fun s : ℝ => |s|^e) (Icc u b) :=
    continuous_abs.continuousOn.rpow_const (fun s hs => Or.inl (ne_of_gt (hspos s hs)))
  let f := fun s : ℝ => |s|^(q-1/2)
  let z := fun s : ℝ => |s|^(1/2:ℝ)*g s
  have hf : ContinuousOn f (Icc u b) := hp _
  have hz : ContinuousOn z (Icc u b) := (hp _).mul hg
  have hff : (∫ s in u..b, (f s)^2) ≤ (|u|^q)^2 := by
    have he (s : ℝ) : (f s)^2 = |s|^(2*q-1) := by
      dsimp only [f]
      rw [← Real.rpow_natCast _ 2,← Real.rpow_mul (abs_nonneg s)]
      congr 1
      ring
    have hpoint : ∀ s ∈ Icc u b, (f s)^2 ≤ |u|^(2*q-1) := by
      intro s hs
      rw [he]
      exact Real.rpow_le_rpow (abs_nonneg s) (hxle s hs) (by linarith)
    have hh := intervalIntegral.integral_mono_on (μ := MeasureTheory.volume) hub
      ((hf.pow 2).intervalIntegrable_of_Icc hub) intervalIntegrable_const hpoint
    have hlen : b-u ≤ |u| := by rw [abs_of_neg (hub.trans_lt hb)]; linarith
    have hm := mul_le_mul_of_nonneg_right hlen (Real.rpow_nonneg hx.le (2*q-1))
    simp only [intervalIntegral.integral_const,smul_eq_mul] at hh
    apply (hh.trans hm).trans_eq
    rw [mul_comm,← Real.rpow_add_one hx.ne',← Real.rpow_natCast _ 2,← Real.rpow_mul hx.le]
    congr 1
    ring
  have hzz : (∫ s in u..b, (z s)^2) ≤ H^2 := by
    apply le_trans _ hflux
    apply le_of_eq
    apply intervalIntegral.integral_congr
    intro s _
    dsimp only [z]
    rw [mul_pow,← Real.rpow_natCast _ 2,← Real.rpow_mul (abs_nonneg s)]
    norm_num
  have hh := integral_product_bound hub (Real.rpow_nonneg hx.le q) hH hf hz hff hzz
  apply le_trans _ hh
  apply le_of_eq
  apply intervalIntegral.integral_congr
  intro s hs
  rw [uIcc_of_le hub] at hs
  dsimp only [f,z]
  rw [abs_mul,abs_mul,abs_of_nonneg (Real.rpow_nonneg (abs_nonneg s) _),
    abs_of_nonneg (Real.rpow_nonneg (abs_nonneg s) _),← mul_assoc,← Real.rpow_add (hspos s hs)]
  congr 2
  ring

end CriticalCollapse.ExtOwnerB
