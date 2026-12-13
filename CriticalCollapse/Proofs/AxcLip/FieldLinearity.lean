module

public import CriticalCollapse.Proofs.AxcLip.FieldOperators

@[expose] public section

namespace CriticalCollapse.AxcLip

open Set MeasureTheory AxcK3Verified

/-- Graph node GT-AXC#lipschitz (CTMAIN-ORDER §B.4 L.309,L.318):
zero integration representatives preserve field subtraction. -/
theorem representative_sub {η : ℝ} (f g : Field η) :
    representative (f - g) = fun z => representative f z - representative g z := by
  classical
  funext z
  unfold representative
  split
  · rfl
  · simp

/-- Graph node GT-AXC#lipschitz (CTMAIN-ORDER §B.3 L.262):
each bundled horizontal transport kernel is absolutely integrable. -/
theorem qField_kernel_integrable {η a b : ℝ} (R : Radius η a b (1 / 50))
    (f : Field η) (z : Domain η) :
    IntervalIntegrable (fun t => radiusA η R.r (t, z.1.2) * representative f (t, z.1.2) /
      (2 * Real.sqrt (R.r (t, z.1.2)))) volume 0 z.1.1 := by
  exact (gtAxc_K1Q_of_bounds R z.2.1.1 z.2.1.2 z.2.2
    (sourceField_isTransportField R.eta_pos.le (representative_sourceField f))
    (fun t _ => representative_abs_le_norm f (t, z.1.2))
    (fun t ht => R.le_ratioQSup ⟨⟨ht.1, ht.2.trans z.2.1.1.2⟩, z.2.1.2⟩)).1

/-- Graph node GT-AXC#lipschitz (CTMAIN-ORDER §B.4 L.318):
the horizontal transport preserves subtraction on the actual field space. -/
theorem qField_sub {η a b : ℝ} (R : Radius η a b (1 / 50)) (f g : Field η) :
    qField R (f - g) = qField R f - qField R g := by
  apply BoundedContinuousFunction.ext
  intro z
  change transportQ η R.r (representative (f - g)) ⟨z.1, z.2⟩ =
    transportQ η R.r (representative f) ⟨z.1, z.2⟩ -
      transportQ η R.r (representative g) ⟨z.1, z.2⟩
  unfold transportQ
  rw [representative_sub, ← sub_div]
  apply congrArg (fun v => v / Real.sqrt (R.r z.1))
  have he : (fun t => radiusA η R.r (t, z.1.2) *
      (representative f (t, z.1.2) - representative g (t, z.1.2)) /
        (2 * Real.sqrt (R.r (t, z.1.2)))) =
      (fun t => radiusA η R.r (t, z.1.2) * representative f (t, z.1.2) /
        (2 * Real.sqrt (R.r (t, z.1.2))) -
        radiusA η R.r (t, z.1.2) * representative g (t, z.1.2) /
          (2 * Real.sqrt (R.r (t, z.1.2)))) := by funext t; ring
  rw [he, intervalIntegral.integral_sub (qField_kernel_integrable R f z) (qField_kernel_integrable R g z)]

/-- Graph node GT-AXC#lipschitz (CTMAIN-ORDER §B.4 L.318):
the horizontal transport preserves addition. -/
theorem qField_add {η a b : ℝ} (R : Radius η a b (1 / 50)) (f g : Field η) :
    qField R (f + g) = qField R f + qField R g := by
  have h := qField_sub R (f + g) g
  rw [add_sub_cancel_right] at h
  exact sub_eq_iff_eq_add.mp h.symm

/-- Graph node GT-AXC#lipschitz (CTMAIN-ORDER §B.4 L.316):
coordinate transposition preserves subtraction. -/
theorem swapField_sub {η : ℝ} (f g : Field η) :
    swapField (f - g) = swapField f - swapField g := by
  apply BoundedContinuousFunction.ext
  intro z
  rfl

/-- Graph node GT-AXC#lipschitz (CTMAIN-ORDER §B.4 L.318):
the vertical transport preserves subtraction. -/
theorem pField_sub {η a b : ℝ} (R : Radius η a b (1 / 50)) (f g : Field η) :
    pField R (f - g) = pField R f - pField R g := by
  simp only [pField, swapField_sub, qField_sub]

/-- Graph node GT-AXC#lipschitz (CTMAIN-ORDER §B.4 L.318):
the vertical transport preserves addition. -/
theorem pField_add {η a b : ℝ} (R : Radius η a b (1 / 50)) (f g : Field η) :
    pField R (f + g) = pField R f + pField R g := by
  have h := pField_sub R (f + g) g
  rw [add_sub_cancel_right] at h
  exact sub_eq_iff_eq_add.mp h.symm

/-- Graph node GT-AXC#lipschitz (CTMAIN-ORDER §B.4 L.318):
the zero representative of the bundled horizontal output is the landed
composition representative, including at the corner and outside Q_eta. -/
theorem representative_qField {η a b : ℝ} (R : Radius η a b (1 / 50)) (f : Field η) :
    representative (qField R f) = sourceQForComposition η R.r (representative f) := by
  classical
  funext z
  by_cases hz : z ∈ quadrant η ∧ z ≠ (0, 0)
  · rw [sourceQForComposition_eq hz.1 hz.2]
    simp only [representative, dite_eq_left hz, qField_apply]
  · simp only [representative, sourceQForComposition, dite_eq_right hz]

/-- Graph node GT-AXC#lipschitz (CTMAIN-ORDER §B.4 steps 3-4, L.307,L.319):
the two-step contraction from landed Lemma K acts on the genuine Banach norm. -/
theorem pField_qField_norm_le {η a b : ℝ} (R : Radius η a b (1 / 50)) (f : Field η) :
    ‖pField R (qField R f)‖ ≤ (2 / 3) * ‖f‖ := by
  have hp := sourceField_isTransportField R.eta_pos.le (representative_sourceField f)
  have h0 : (0, 0) ∈ quadrant η := ⟨⟨le_rfl, R.eta_pos.le⟩, ⟨le_rfl, R.eta_pos.le⟩⟩
  have hS0 : 0 ≤ fieldSup η (representative f) :=
    (abs_nonneg _).trans (gtAxc_abs_le_fieldSup hp h0)
  have hS : fieldSup η (representative f) ≤ ‖f‖ := by
    apply csSup_le
    · exact ⟨_, ⟨(0, 0), h0, rfl⟩⟩
    · rintro v ⟨z, hz, rfl⟩
      exact representative_abs_le_norm f z
  have hfactor : AxcK.axcLambda (1 / 50) ≤ 2 / 3 := by
    linarith [AxcK.axcLambda_one_fiftieth]
  apply (BoundedContinuousFunction.norm_le (by positivity)).2
  intro z
  change |pField R (qField R f) z| ≤ _
  rw [pField_apply, representative_qField]
  exact (gtAxc_K3_pointwise R hp z.2.1.1 z.2.1.2 z.2.2).trans
    ((mul_le_mul_of_nonneg_right hfactor hS0).trans
      (mul_le_mul_of_nonneg_left hS (by norm_num)))

end CriticalCollapse.AxcLip
