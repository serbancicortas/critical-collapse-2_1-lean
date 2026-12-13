module

public import CriticalCollapse.Proofs.Bnc04b.FlatSecondBound
public import CriticalCollapse.Proofs.Bnc04b.FlatLoopBound

@[expose] public section

namespace CriticalCollapse.Bnc04d

open Set MeasureTheory Real Bnc04b

/-- Graph node BNC09-04: exact positive rescaling
of an interval integral, used to normalize the characteristic aspect ratio. -/
theorem bnc0904_integral_rescale {a L : ℝ} (ha : a ≠ 0) (f : ℝ → ℝ) :
    (∫ t in (0:ℝ)..L, f t) = a*(∫ t in (0:ℝ)..L/a, f (a*t)) := by
  have he := intervalIntegral.smul_integral_comp_mul_left (a := 0) (b := L/a) f a
  simpa only [smul_eq_mul,mul_zero,mul_div_cancel₀ L ha] using he.symm

/-- Graph node BNC09-04: the first sharp flat
loop bound holds at every positive scale, in the original x,y variables. -/
theorem bnc0904_flatLoop_scaled {x y : ℝ} (hx : 0 < x) (hy : 0 ≤ y) :
    (5/(2*(x+y)^2*sqrt (x+y)))*
      (∫ s in (0:ℝ)..y, (x+s)*(sqrt (x+s)-sqrt s)) ≤ 367/1000 := by
  have ht : 0 ≤ y/x := div_nonneg hy hx.le
  have hxy : x+y=x*(1+y/x) := by field_simp
  have hsr : sqrt (x+y)=sqrt x*sqrt (1+y/x) := by rw [hxy,sqrt_mul hx.le]
  have hfun (t : ℝ) : (x+x*t)*(sqrt (x+x*t)-sqrt (x*t)) =
      (x*sqrt x)*((1+t)*(sqrt (1+t)-sqrt t)) := by
    rw [show x+x*t=x*(1+t) by ring,sqrt_mul hx.le,sqrt_mul hx.le]
    ring
  have hint : (∫ s in (0:ℝ)..y, (x+s)*(sqrt (x+s)-sqrt s)) =
      x*(x*sqrt x)*(∫ t in (0:ℝ)..y/x, (1+t)*(sqrt (1+t)-sqrt t)) := by
    rw [bnc0904_integral_rescale hx.ne']
    simp_rw [hfun]
    rw [intervalIntegral.integral_const_mul]
    ring
  rw [hint]
  have hsx : sqrt x ≠ 0 := (sqrt_pos.mpr hx).ne'
  have hst : sqrt (1+y/x) ≠ 0 := (sqrt_pos.mpr (by linarith)).ne'
  have he : (5/(2*(x+y)^2*sqrt (x+y)))*
      (x*(x*sqrt x)*(∫ t in (0:ℝ)..y/x, (1+t)*(sqrt (1+t)-sqrt t))) =
      (5/(2*(1+y/x)^2*sqrt (1+y/x)))*
      (∫ t in (0:ℝ)..y/x, (1+t)*(sqrt (1+t)-sqrt t)) := by
    rw [hsr,hxy]
    field_simp
  rw [he]
  exact bnc0904_flatLoop_integral_bound ht

/-- Graph node BNC09-04: the reverse sharp flat
loop profile bound at every positive scale, in the original x,y variables. -/
theorem bnc0904_flatSecond_scaled {x y : ℝ} (hx : 0 ≤ x) (hy : 0 < y) :
    1-sqrt y/sqrt (x+y)-1/(2*sqrt (x+y))*
      (∫ t in (0:ℝ)..x, t^2*sqrt t/(t+y)^3) ≤ 396/1000 := by
  have ht : 0 ≤ x/y := div_nonneg hx hy.le
  have hxy : x+y=y*(1+x/y) := by field_simp; ring
  have hsr : sqrt (x+y)=sqrt y*sqrt (1+x/y) := by rw [hxy,sqrt_mul hy.le]
  have hfun (t : ℝ) : (y*t)^2*sqrt (y*t)/(y*t+y)^3 =
      (sqrt y/y)*(t^2*sqrt t/(1+t)^3) := by
    rw [sqrt_mul hy.le,show y*t+y=y*(1+t) by ring]
    by_cases ht0 : 1+t=0
    · simp [ht0]
    · field_simp
  have hint : (∫ t in (0:ℝ)..x, t^2*sqrt t/(t+y)^3) =
      sqrt y*(∫ t in (0:ℝ)..x/y, t^2*sqrt t/(1+t)^3) := by
    rw [bnc0904_integral_rescale hy.ne']
    simp_rw [hfun]
    rw [intervalIntegral.integral_const_mul]
    field_simp
  rw [hint,hsr]
  have hsy : sqrt y ≠ 0 := (sqrt_pos.mpr hy).ne'
  have hst : sqrt (1+x/y) ≠ 0 := (sqrt_pos.mpr (by linarith)).ne'
  have he : 1-sqrt y/(sqrt y*sqrt (1+x/y))-1/(2*(sqrt y*sqrt (1+x/y)))*
      (sqrt y*(∫ t in (0:ℝ)..x/y, t^2*sqrt t/(1+t)^3)) =
      1-1/sqrt (1+x/y)-1/(2*sqrt (1+x/y))*
      (∫ t in (0:ℝ)..x/y, t^2*sqrt t/(1+t)^3) := by field_simp
  rw [he]
  exact bnc0904_flatSecond_bound_t ht

end CriticalCollapse.Bnc04d
