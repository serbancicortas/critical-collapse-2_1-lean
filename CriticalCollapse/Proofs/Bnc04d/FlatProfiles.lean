module

public import CriticalCollapse.Proofs.Bnc04b.PowerTransport
public import CriticalCollapse.Proofs.Bnc04d.FlatScaled
public import CriticalCollapse.Proofs.Bnc04d.FlatKernelComparison

@[expose] public section

namespace CriticalCollapse.Bnc04d

open Set MeasureTheory Real Bnc04b

/-- The flat characteristic kernel with initial radius B and length L,
. It is the geometric kernel when both slopes equal one. -/
noncomputable def flatKernel (B L q lambda t : ℝ) : ℝ :=
  (lambda/2)*(B+t)^(q/2-1)/(B+L)^(q/2)

/-- Exact flat one-step mass profile,. It retains
the initial-edge radius ratio that yields sharp two-step loop bounds. -/
noncomputable def flatMass (B L q lambda : ℝ) : ℝ :=
  (lambda/q)*(1-B^(q/2)/(B+L)^(q/2))

/-- Graph node BNC09-04: exact flat row mass and
integrability, including B=0 and L=0 whenever B+L>0. -/
theorem bnc0904_flatKernel_mass {B L q lambda : ℝ}
    (hB : 0 ≤ B) (hL : 0 ≤ L) (hBL : 0 < B+L) (hq : 0 < q) :
    IntervalIntegrable (flatKernel B L q lambda) volume 0 L ∧
      (∫ t in (0:ℝ)..L, flatKernel B L q lambda t) = flatMass B L q lambda := by
  obtain ⟨hi,he⟩ := bnc0904_power_weight_integral hL (show 0 < q/2 by linarith)
    (R := fun t => B+t) (R' := fun _ => 1)
    (by fun_prop) (by intro t ht; simpa only [id_eq] using (hasDerivAt_id t).const_add B)
    (by intro t ht; linarith [ht.1]) (by intro t ht; norm_num)
  have hfun : flatKernel B L q lambda = fun t =>
      ((lambda/q)/(B+L)^(q/2))*(1*(q/2)*(B+t)^(q/2-1)) := by
    funext t
    dsimp [flatKernel]
    field_simp
  rw [hfun]
  refine ⟨hi.const_mul _,?_⟩
  rw [intervalIntegral.integral_const_mul,he]
  simp only [add_zero]
  dsimp [flatMass]
  field_simp [(Real.rpow_pos_of_pos hBL (q/2)).ne']

/-- Graph node BNC09-04: flat mass profiles are
nonnegative and bounded by the source one-step constant. -/
theorem bnc0904_flatMass_bounds {B L q lambda : ℝ}
    (hB : 0 ≤ B) (hL : 0 ≤ L) (hBL : 0 < B+L) (hq : 0 < q) (hlambda : 0 ≤ lambda) :
    0 ≤ flatMass B L q lambda ∧ flatMass B L q lambda ≤ lambda/q := by
  have hpB := Real.rpow_nonneg hB (q/2)
  have hpBL := Real.rpow_pos_of_pos hBL (q/2)
  have hpow := Real.rpow_le_rpow hB (show B ≤ B+L by linarith) (show (0:ℝ)≤q/2 by linarith)
  have hratio : B^(q/2)/(B+L)^(q/2) ≤ 1 := (div_le_one hpBL).mpr hpow
  have hratio0 := div_nonneg hpB hpBL.le
  dsimp [flatMass]
  constructor
  · exact mul_nonneg (div_nonneg hlambda hq.le) (sub_nonneg.mpr hratio)
  · nlinarith [div_nonneg hlambda hq.le]

/-- Graph node BNC09-04: the first flat composed
row, including its initial-radius mass profile, has the sharp 0.367 bound. -/
theorem bnc0904_flat_composition23 {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hxy : 0 < x+y) :
    (∫ s in (0:ℝ)..y, flatKernel x y 5 1 s*flatMass s x 1 5) ≤ 367/1000 := by
  have he (s : ℝ) (hs : 0 < s) :
      flatKernel x y 5 1 s*flatMass s x 1 5 =
        (5/(2*(x+y)^2*sqrt (x+y)))*((x+s)*(sqrt (x+s)-sqrt s)) := by
    have hxs : 0 < x+s := by linarith
    have hxs' : 0 < s+x := by linarith
    have hr : sqrt (s+x) = sqrt (x+s) := by rw [add_comm]
    dsimp [flatKernel,flatMass]
    rw [show (5/2:ℝ)-1=3/2 by norm_num,(bnc0904_half_powers hxs.le).2.1,
      (bnc0904_half_powers hxy.le).1,← sqrt_eq_rpow s,← sqrt_eq_rpow (s+x),hr]
    have hsn : sqrt (x+s) ≠ 0 := (sqrt_pos.mpr hxs).ne'
    have htn : sqrt (x+y) ≠ 0 := (sqrt_pos.mpr hxy).ne'
    field_simp
  have hint : (∫ s in (0:ℝ)..y, flatKernel x y 5 1 s*flatMass s x 1 5) =
      (5/(2*(x+y)^2*sqrt (x+y)))*
        (∫ s in (0:ℝ)..y, (x+s)*(sqrt (x+s)-sqrt s)) := by
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr_Ioo_of_le hy
    intro s hs
    exact he s hs.1
  rw [hint]
  rcases hx.eq_or_lt with hz | hp
  · rw [← hz]
    norm_num
  · exact bnc0904_flatLoop_scaled hp hy

/-- Graph node BNC09-04: the second flat composed
row, including its initial-radius mass profile, has the sharp 0.396 bound. -/
theorem bnc0904_flat_composition32 {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hxy : 0 < x+y) :
    (∫ t in (0:ℝ)..x, flatKernel y x 1 5 t*flatMass t y 5 1) ≤ 396/1000 := by
  rcases hy.eq_or_lt with hz | hyp
  · rw [← hz]
    have he : (∫ t in (0:ℝ)..x, flatKernel 0 x 1 5 t*flatMass t 0 5 1) = 0 := by
      calc
        _ = ∫ t in (0:ℝ)..x, (0:ℝ) := by
          apply intervalIntegral.integral_congr_Ioo_of_le hx
          intro t ht
          have htp : 0 < t^(5/2:ℝ) := rpow_pos_of_pos ht.1 _
          simp [flatMass,htp.ne']
        _ = 0 := intervalIntegral.integral_zero
    rw [he]
    norm_num
  · have hsTotal : 0 < sqrt (x+y) := sqrt_pos.mpr hxy
    have he (t : ℝ) (ht : 0 ≤ t) :
        flatKernel y x 1 5 t*flatMass t y 5 1 =
        (1/(2*sqrt (x+y)))*(1/sqrt (t+y)-t^2*sqrt t/(t+y)^3) := by
      have hty : 0 < t+y := by linarith
      have hyx : y+x=x+y := by ring
      have hyt : y+t=t+y := by ring
      dsimp [flatKernel,flatMass]
      rw [hyx,hyt,show (1/2:ℝ)-1= -(1/2) by norm_num,
        (bnc0904_half_powers hty.le).2.2,← sqrt_eq_rpow (x+y),
        (bnc0904_half_powers ht).1,(bnc0904_half_powers hty.le).1]
      have hroot := sq_sqrt hty.le
      have hsn : sqrt (t+y) ≠ 0 := (sqrt_pos.mpr hty).ne'
      field_simp
      linear_combination t^2*sqrt t*hroot
    have hc1 : ContinuousOn (fun t : ℝ => 1/sqrt (t+y)) (Icc 0 x) := by
      apply ContinuousOn.div continuousOn_const
      · exact (continuousOn_id.add_const y).sqrt
      · intro t ht
        exact (sqrt_pos.mpr (show 0 < t+y by linarith [ht.1])).ne'
    have hc2 : ContinuousOn (fun t : ℝ => t^2*sqrt t/(t+y)^3) (Icc 0 x) := by
      apply ContinuousOn.div
      · exact (continuousOn_id.pow 2).mul continuous_sqrt.continuousOn
      · exact (continuousOn_id.add_const y).pow 3
      · intro t ht
        exact pow_ne_zero 3 (show t+y ≠ 0 by linarith [ht.1])
    have hi1 := hc1.intervalIntegrable_of_Icc (μ := volume) hx
    have hi2 := hc2.intervalIntegrable_of_Icc (μ := volume) hx
    have hfirst : (∫ t in (0:ℝ)..x, 1/sqrt (t+y)) = 2*(sqrt (x+y)-sqrt y) := by
      have hF : ContinuousOn (fun t : ℝ => 2*sqrt (t+y)) (Icc 0 x) := by fun_prop
      have hd : ∀ t ∈ Ioo 0 x, HasDerivAt (fun t : ℝ => 2*sqrt (t+y)) (1/sqrt (t+y)) t := by
        intro t ht
        have hty : 0 < t+y := by linarith [ht.1]
        have hsn := (sqrt_pos.mpr hty).ne'
        convert (((hasDerivAt_id t).add_const y).sqrt hty.ne').const_mul 2 using 1
        · rfl
        · simp only [id_eq]
          field_simp
      have hf := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hx hF hd hi1
      simpa only [zero_add,mul_sub] using hf
    have hint : (∫ t in (0:ℝ)..x, flatKernel y x 1 5 t*flatMass t y 5 1) =
        1-sqrt y/sqrt (x+y)-1/(2*sqrt (x+y))*
          (∫ t in (0:ℝ)..x, t^2*sqrt t/(t+y)^3) := by
      calc
        _ = ∫ t in (0:ℝ)..x, (1/(2*sqrt (x+y)))*(1/sqrt (t+y)-t^2*sqrt t/(t+y)^3) := by
          apply intervalIntegral.integral_congr_Ioo_of_le hx
          intro t ht
          exact he t ht.1.le
        _ = _ := by
          rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_sub hi1 hi2,hfirst]
          field_simp
    rw [hint]
    exact bnc0904_flatSecond_scaled hx hyp

/-- Graph node BNC09-04: the flat composed
kernels are integrable even when their initial radius vanishes. -/
theorem bnc0904_flat_composition_integrable {B L q lambda qi lambdai : ℝ}
    (hB : 0 ≤ B) (hL : 0 ≤ L) (hBL : 0 < B+L) (hq : 0 < q)
    (hqi : 0 < qi) (hli : 0 ≤ lambdai) :
    IntervalIntegrable (fun t => flatKernel B L q lambda t*flatMass t B qi lambdai) volume 0 L := by
  have hi := (bnc0904_flatKernel_mass (lambda := lambda) hB hL hBL hq).1
  have hc : ContinuousOn (fun t => flatMass t B qi lambdai) (Ioo 0 L) := by
    have hc1 : ContinuousOn (fun t : ℝ => t^(qi/2)) (Ioo 0 L) :=
      continuousOn_id.rpow_const (fun _ _ => Or.inr (by linarith))
    have hc2 : ContinuousOn (fun t : ℝ => (t+B)^(qi/2)) (Ioo 0 L) :=
      (continuousOn_id.add_const B).rpow_const (fun _ _ => Or.inr (by linarith))
    exact (continuousOn_const.sub (hc1.div hc2 (fun t ht =>
      (rpow_pos_of_pos (show 0<t+B by linarith [ht.1]) _).ne'))).const_mul (lambdai/qi)
  have hb : ∀ t ∈ Ioo 0 L, |flatMass t B qi lambdai| ≤ lambdai/qi := by
    intro t ht
    obtain ⟨hn,hb⟩ := bnc0904_flatMass_bounds ht.1.le hB (by linarith [ht.1]) hqi hli
    rwa [abs_of_nonneg hn]
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hL] at hi ⊢
  apply hi.mul_bdd (hc.aestronglyMeasurable measurableSet_Ioo)
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
  simpa only [Real.norm_eq_abs] using hb t ht

end CriticalCollapse.Bnc04d
