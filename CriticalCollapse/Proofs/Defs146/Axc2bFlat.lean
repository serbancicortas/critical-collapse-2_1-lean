module

public import CriticalCollapse.Proofs.Bnc04d.FlatProfiles
public import CriticalCollapse.Proofs.Ready141.Axc2bConstants

@[expose] public section

namespace CriticalCollapse.Defs146

open Set MeasureTheory Real Bnc04b Bnc04d

/-- The flat two-step row mass M -> Q1 -> M, exactly the two integrating
factors in GT-CENTRE-THEOREM L.795–803. `flatKernel x y 3 1` is the M row
and `flatMass s x 1 3` is the Q1 row applied to the constant function one. -/
noncomputable def axc2bFlatTwoStepMass (x y : ℝ) : ℝ :=
  ∫ s in (0:ℝ)..y, flatKernel x y 3 1 s * flatMass s x 1 3

/-- Graph node GT-CT-AXC2b (GT-CENTRE-THEOREM L.799–803): exact
integration of the flat two-step positive kernel, including either axis. -/
theorem gtCtAxc2b_flatMass_eq {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hxy : 0 < x+y) :
    axc2bFlatTwoStepMass x y =
      1 - (x^(3/2:ℝ) + y^(3/2:ℝ))/(x+y)^(3/2:ℝ) := by
  have he (s : ℝ) (hs : 0 < s) :
      flatKernel x y 3 1 s * flatMass s x 1 3 =
        (3/(2*(x+y)^(3/2:ℝ))) * ((x+s)^(1/2:ℝ)-s^(1/2:ℝ)) := by
    have hp : (x+s)^(1/2:ℝ) ≠ 0 := (rpow_pos_of_pos (by linarith : 0<x+s) _).ne'
    dsimp [flatKernel,flatMass]
    rw [show (3/2:ℝ)-1=1/2 by norm_num,show s+x=x+s by ring]
    field_simp
  have hi1 : (∫ s in (0:ℝ)..y, (x+s)^(1/2:ℝ)) =
      ((x+y)^(3/2:ℝ)-x^(3/2:ℝ))/(3/2:ℝ) := by
    rw [intervalIntegral.integral_comp_add_left (fun s : ℝ => s^(1/2:ℝ)) x]
    rw [integral_rpow (Or.inl (by norm_num : (-1:ℝ)<1/2))]
    norm_num
  have hi2 : (∫ s in (0:ℝ)..y, s^(1/2:ℝ)) = y^(3/2:ℝ)/(3/2:ℝ) := by
    rw [integral_rpow (Or.inl (by norm_num : (-1:ℝ)<1/2))]
    norm_num
  have hc1 : Continuous (fun s : ℝ => (x+s)^(1/2:ℝ)) :=
    (continuous_const.add continuous_id).rpow_const (fun _ => Or.inr (by norm_num))
  have hc2 : Continuous (fun s : ℝ => s^(1/2:ℝ)) :=
    continuous_id.rpow_const (fun _ => Or.inr (by norm_num))
  have hden : (x+y)^(3/2:ℝ) ≠ 0 := (rpow_pos_of_pos hxy _).ne'
  calc
    axc2bFlatTwoStepMass x y =
        ∫ s in (0:ℝ)..y, (3/(2*(x+y)^(3/2:ℝ))) *
          ((x+s)^(1/2:ℝ)-s^(1/2:ℝ)) := by
      apply intervalIntegral.integral_congr_Ioo_of_le hy
      intro s hs
      exact he s hs.1
    _ = _ := by
      rw [intervalIntegral.integral_const_mul,
        intervalIntegral.integral_sub (hc1.intervalIntegrable _ _) (hc2.intervalIntegrable _ _),hi1,hi2]
      field_simp; ring

/-- Graph node GT-CT-AXC2b (GT-CENTRE-THEOREM L.801–803): convexity
of t^(3/2) proves the sharp flat row bound, attained at x=y. -/
theorem gtCtAxc2b_flatMass_le {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hxy : 0 < x+y) :
    axc2bFlatTwoStepMass x y ≤ Ready141.gtCtAxc2bFlatFactor := by
  have hj := (convexOn_rpow (by norm_num : (1:ℝ)≤3/2)).2 hx hy
    (by norm_num : (0:ℝ)≤1/2) (by norm_num : (0:ℝ)≤1/2) (by norm_num)
  simp only [smul_eq_mul] at hj
  rw [show (1/2:ℝ)*x+(1/2:ℝ)*y=(x+y)/2 by ring,
    div_rpow (by linarith : 0≤x+y) (by norm_num : (0:ℝ)≤2)] at hj
  have hpow : (2:ℝ)^(3/2:ℝ) = 2*sqrt 2 :=
    (bnc0904_half_powers (by norm_num : (0:ℝ)≤2)).2.1
  rw [hpow] at hj
  have hd := rpow_pos_of_pos hxy (3/2:ℝ)
  have hs := sqrt_pos.mpr (by norm_num : (0:ℝ)<2)
  have hh : (x+y)^(3/2:ℝ) / sqrt 2 ≤ x^(3/2:ℝ)+y^(3/2:ℝ) := by
    calc
      _ = 2 * ((x+y)^(3/2:ℝ)/(2*sqrt 2)) := by field_simp
      _ ≤ _ := by linarith
  have hratio : 1/sqrt 2 ≤ (x^(3/2:ℝ)+y^(3/2:ℝ))/(x+y)^(3/2:ℝ) := by
    rw [div_le_div_iff₀ hs hd]
    simpa only [one_mul] using (div_le_iff₀ hs).mp hh
  rw [gtCtAxc2b_flatMass_eq hx hy hxy]
  unfold Ready141.gtCtAxc2bFlatFactor
  linarith

/-- Graph node GT-CT-AXC2b (GT-CENTRE-THEOREM L.801–803): the
bound is sharp; the symmetric point gives exactly 1-1/sqrt(2). -/
theorem gtCtAxc2b_flatMass_diagonal {x : ℝ} (hx : 0 < x) :
    axc2bFlatTwoStepMass x x = Ready141.gtCtAxc2bFlatFactor := by
  rw [gtCtAxc2b_flatMass_eq hx.le hx.le (by linarith)]
  have he : (x+x)^(3/2:ℝ) = (2*sqrt 2)*x^(3/2:ℝ) := by
    rw [show x+x=2*x by ring,mul_rpow (by norm_num : (0:ℝ)≤2) hx.le,
      (bnc0904_half_powers (by norm_num : (0:ℝ)≤2)).2.1]
  rw [he]
  unfold Ready141.gtCtAxc2bFlatFactor
  field_simp [(rpow_pos_of_pos hx (3/2:ℝ)).ne', (sqrt_pos.mpr (by norm_num : (0:ℝ)<2)).ne']; ring

end CriticalCollapse.Defs146
