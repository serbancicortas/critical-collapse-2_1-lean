module

public import CriticalCollapse.Proofs.AxcGeo2.Calculus

@[expose] public section

namespace CriticalCollapse.AxcGeo2

open Set MeasureTheory AxcK3Verified

/-- Graph node GT-AXC#if-form (CTMAIN-ORDER §B.2 step 1, L.242):
a positive radius off the corner, with positive corner slopes and C1
regularity, has a uniform positive linear lower bound on the whole quadrant. -/
theorem gtAxcIfForm_lowerBound {η : ℝ} (hη : 0 < η) {r : ℝ × ℝ → ℝ}
    (hr : ContDiffOn ℝ 1 r (quadrant η)) (h0 : r (0, 0) = 0)
    (ha : 0 < partialV (quadrant η) r (0, 0))
    (hb : 0 < partialU (quadrant η) r (0, 0))
    (hp : ∀ z ∈ quadrant η, z ≠ (0, 0) → 0 < r z) :
    ∃ c > 0, ∀ z ∈ quadrant η, c * (z.1 + z.2) ≤ r z := by
  let a := partialV (quadrant η) r (0, 0)
  let b := partialU (quadrant η) r (0, 0)
  let m := min a b / 2
  have hm : 0 < m := half_pos (lt_min ha hb)
  have h00 : (0, 0) ∈ quadrant η := ⟨⟨le_rfl, hη.le⟩, ⟨le_rfl, hη.le⟩⟩
  obtain ⟨δa, hδa, hA⟩ := Metric.continuousWithinAt_iff.mp
    (c1_partialV_continuous hη hr (0, 0) h00) (a / 2) (half_pos ha)
  obtain ⟨δb, hδb, hB⟩ := Metric.continuousWithinAt_iff.mp
    (c1_partialU_continuous hη hr (0, 0) h00) (b / 2) (half_pos hb)
  let s := min δa δb / 2
  have hs : 0 < s := half_pos (lt_min hδa hδb)
  have hsA : s < δa := by dsimp [s]; linarith [min_le_left δa δb]
  have hsB : s < δb := by dsimp [s]; linarith [min_le_right δa δb]
  have hsmall : ∀ z ∈ quadrant η, z.1 + z.2 ≤ s →
      m ≤ partialV (quadrant η) r z ∧ m ≤ partialU (quadrant η) r z := by
    intro z hz hsz
    have hd : dist z (0, 0) ≤ s := by
      rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, sub_zero, sub_zero,
        abs_of_nonneg hz.1.1, abs_of_nonneg hz.2.1]
      exact max_le (by linarith [hz.2.1]) (by linarith [hz.1.1])
    have hAa := hA hz (hd.trans_lt hsA)
    have hBb := hB hz (hd.trans_lt hsB)
    rw [Real.dist_eq, abs_sub_lt_iff] at hAa hBb
    constructor
    · dsimp [m, a] at *; linarith [min_le_left a b]
    · dsimp [m, b] at *; linarith [min_le_right a b]
  have hlocal : ∀ z ∈ quadrant η, z.1 + z.2 ≤ s → m * (z.1 + z.2) ≤ r z := by
    rintro ⟨x, y⟩ ⟨hx, hy⟩ hxy
    have hxmap : MapsTo (fun t : ℝ => (t, 0)) (Icc 0 x) (quadrant η) :=
      fun t ht => ⟨⟨ht.1, ht.2.trans hx.2⟩, h00.2⟩
    have hymap : MapsTo (fun t : ℝ => (x, t)) (Icc 0 y) (quadrant η) :=
      fun t ht => ⟨hx, ⟨ht.1, ht.2.trans hy.2⟩⟩
    have hxi := ((c1_partialU_continuous hη hr).comp
      (continuous_id.prodMk continuous_const).continuousOn hxmap).intervalIntegrable_of_Icc (μ := volume) hx.1
    have hyi := ((c1_partialV_continuous hη hr).comp
      (continuous_const.prodMk continuous_id).continuousOn hymap).intervalIntegrable_of_Icc (μ := volume) hy.1
    have hxl := intervalIntegral.integral_mono_on hx.1
      (intervalIntegrable_const : IntervalIntegrable (fun _ : ℝ => m) volume 0 x) hxi
      (fun t ht => (hsmall (t, 0) (hxmap ht) (by dsimp; linarith [ht.2, hy.1])).2)
    have hyl := intervalIntegral.integral_mono_on hy.1
      (intervalIntegrable_const : IntervalIntegrable (fun _ : ℝ => m) volume 0 y) hyi
      (fun t ht => (hsmall (x, t) (hymap ht) (by dsimp; linarith [ht.2])).1)
    simp only [Function.comp_apply, id_eq] at hxl hyl
    rw [c1_integral_x hr hη hx h00.2, h0] at hxl
    rw [c1_integral_y hr hη hx hy] at hyl
    simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hxl hyl
    dsimp at hxy ⊢
    nlinarith
  let K := quadrant η ∩ {z : ℝ × ℝ | s ≤ z.1 + z.2}
  have hK : IsCompact K := (isCompact_Icc.prod isCompact_Icc).inter_right
    (isClosed_le continuous_const (continuous_fst.add continuous_snd))
  obtain ⟨d, hd, hdl⟩ := hK.exists_forall_le' (hr.continuousOn.mono inter_subset_left)
    (a := 0) (by
      intro z hz
      apply hp z hz.1
      intro he
      have := hz.2
      change s ≤ z.1 + z.2 at this
      rw [he] at this
      norm_num at this
      linarith)
  refine ⟨min m (d / (2 * η)), lt_min hm (div_pos hd (by positivity)), ?_⟩
  intro z hz
  by_cases hsz : z.1 + z.2 ≤ s
  · exact (mul_le_mul_of_nonneg_right (min_le_left _ _) (add_nonneg hz.1.1 hz.2.1)).trans
      (hlocal z hz hsz)
  · have hsum : z.1 + z.2 ≤ 2 * η := by linarith [hz.1.2, hz.2.2]
    calc
      min m (d / (2 * η)) * (z.1 + z.2) ≤ d / (2 * η) * (z.1 + z.2) :=
        mul_le_mul_of_nonneg_right (min_le_right _ _) (add_nonneg hz.1.1 hz.2.1)
      _ ≤ d / (2 * η) * (2 * η) := mul_le_mul_of_nonneg_left hsum (by positivity)
      _ = d := div_mul_cancel₀ _ (by positivity)
      _ ≤ r z := hdl z ⟨hz, (lt_of_not_ge hsz).le⟩

end CriticalCollapse.AxcGeo2
