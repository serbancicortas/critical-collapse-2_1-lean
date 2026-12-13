module

public import CriticalCollapse.Proofs.AxcLip.WeightedPrimitive
public import CriticalCollapse.Proofs.AxcLip.TransportStability

@[expose] public section

namespace CriticalCollapse.AxcLip

open Set MeasureTheory AxcK3Verified

/-- Graph node GT-AXC#lipschitz (CTMAIN-ORDER §B.4 steps 1,3, L.299,L.307;
review C-8): the horizontal transport of a bounded continuous-off-corner
field is continuous off the corner, including both coordinate edges. -/
theorem transportQ_continuousOn {η a b : ℝ} (R : Radius η a b (1 / 50))
    {p : ℝ × ℝ → ℝ} (hp : IsSourceTransportField η p) :
    ContinuousOn (sourceQForComposition η R.r p) (quadrant η \ {(0, 0)}) := by
  have ha : 0 < a := R.a_pos
  have hb : 0 < b := R.b_pos
  let K := fun z : ℝ × ℝ =>
    (quadrant η).indicator (radiusA η R.r) z * (quadrant η).indicator p z /
      (2 * Real.sqrt ((quadrant η).indicator R.r z))
  obtain ⟨M, hM⟩ := hp.2
  have hM0 : 0 ≤ M := (abs_nonneg _).trans
    (hM (0, 0) ⟨⟨le_rfl, R.eta_pos.le⟩, ⟨le_rfl, R.eta_pos.le⟩⟩)
  have hpM := sourceField_isTransportField R.eta_pos.le hp
  have hKm : Measurable K := measurable_sourceQ_integrand R hpM
  have hKeq : ∀ z ∈ quadrant η, K z =
      radiusA η R.r z * p z / (2 * Real.sqrt (R.r z)) := by
    intro z hz
    simp only [K, indicator_of_mem hz]
  have hKc : ContinuousOn K (quadrant η \ {(0, 0)}) := by
    have hraw : ContinuousOn (fun z => radiusA η R.r z * p z /
        (2 * Real.sqrt (R.r z))) (quadrant η \ {(0, 0)}) :=
      ((R.continuous_A.mono sdiff_subset).mul hp.1).div
      (continuousOn_const.mul (R.regular.continuousOn.mono sdiff_subset).sqrt)
      (fun z hz => mul_ne_zero (by norm_num) (Real.sqrt_pos.mpr (R.pos hz.1 hz.2)).ne')
    exact hraw.congr (fun z hz => hKeq z hz.1)
  have hbase : IntervalIntegrable (fun t : ℝ => 1 / (2 * Real.sqrt t)) volume 0 η :=
    (gtAxc_sqrt_weight_integral R.eta_pos.le continuousOn_id
      (fun t _ => hasDerivAt_id t) (fun _ ht => ht.1) (fun _ _ => by norm_num)).1
  let C := ((1 + (1 / 50 : ℝ)) * a * M) / Real.sqrt (b / 2)
  have hKb : ∀ t ∈ Ioc 0 η, ∀ y ∈ Icc 0 η,
      |K (t, y)| ≤ C * (1 / (2 * Real.sqrt t)) := by
    intro t ht y hy
    have hw : (t, y) ∈ quadrant η := ⟨⟨ht.1.le, ht.2⟩, hy⟩
    have hr : 0 < R.r (t, y) := R.pos hw
      (fun he => ht.1.ne' (congrArg Prod.fst he))
    have hl : b / 2 * t ≤ R.r (t, y) := by
      have h := radius_half_linear R hw
      nlinarith [mul_nonneg R.a_pos.le hy.1]
    have hroot : Real.sqrt (b / 2) * Real.sqrt t ≤ Real.sqrt (R.r (t, y)) := by
      rw [← Real.sqrt_mul (by positivity : 0 ≤ b / 2)]
      exact Real.sqrt_le_sqrt hl
    have hden : 0 < 2 * (Real.sqrt (b / 2) * Real.sqrt t) := by
      exact mul_pos (by norm_num) (mul_pos (Real.sqrt_pos.mpr (by linarith [R.b_pos]))
        (Real.sqrt_pos.mpr ht.1))
    rw [hKeq _ hw, abs_div, abs_mul, abs_of_pos (R.coefficients_pos hw).1,
      abs_of_pos (by positivity : 0 < 2 * Real.sqrt (R.r (t, y)))]
    calc
      radiusA η R.r (t, y) * |p (t, y)| / (2 * Real.sqrt (R.r (t, y))) ≤
          ((1 + (1 / 50 : ℝ)) * a * M) /
            (2 * (Real.sqrt (b / 2) * Real.sqrt t)) :=
        div_le_div₀ (by positivity)
          (mul_le_mul (R.bound_A _ hw).2 (hM _ hw) (abs_nonneg _)
            (by positivity)) hden
          (mul_le_mul_of_nonneg_left hroot (by norm_num))
      _ = C * (1 / (2 * Real.sqrt t)) := by dsimp [C]; ring
  have hi := weighted_primitiveX_continuousOn R.eta_pos.le hKm hKc
    (fun t => C * (1 / (2 * Real.sqrt t))) (hbase.const_mul C) hKb
  have hraw : ContinuousOn (fun z => primitiveX K z / Real.sqrt (R.r z))
      (quadrant η \ {(0, 0)}) :=
    (hi.mono sdiff_subset).div (R.regular.continuousOn.mono sdiff_subset).sqrt
      (fun z hz => (Real.sqrt_pos.mpr (R.pos hz.1 hz.2)).ne')
  apply hraw.congr
  intro z hz
  rw [sourceQForComposition_eq hz.1 hz.2]
  unfold transportQ primitiveX
  apply congrArg (fun v => v / Real.sqrt (R.r z))
  apply intervalIntegral.integral_congr
  intro t ht
  rw [uIcc_of_le hz.1.1.1] at ht
  exact (hKeq (t, z.2) ⟨⟨ht.1, ht.2.trans hz.1.1.2⟩, hz.1.2⟩).symm

end CriticalCollapse.AxcLip
