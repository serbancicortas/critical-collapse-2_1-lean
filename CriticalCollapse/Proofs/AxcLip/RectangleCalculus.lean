module

public import CriticalCollapse.Proofs.AxcLip.PrimitiveContinuity
public import CriticalCollapse.Proofs.Gt05b.GaugeInterval

@[expose] public section

namespace CriticalCollapse.AxcLip

open Set MeasureTheory Filter Topology Asymptotics AxcK3Verified

/-- Rectangular increments of the source primitive I[g], CTMAIN-ORDER
§B.1 L.225 and §B.4 L.299,L.309. -/
noncomputable def boxIntegral (g : ℝ × ℝ → ℝ) (a b c d : ℝ) : ℝ :=
  ∫ s in a..b, ∫ t in c..d, g (s, t)

/-- Graph node GT-AXC#lipschitz (CTMAIN-ORDER §B.4 L.299):
the outer integral in any bounded measurable rectangular primitive converges. -/
theorem outer_intervalIntegrable {g : ℝ × ℝ → ℝ} {M a b c d : ℝ}
    (hg : Measurable g) (hb : ∀ z, |g z| ≤ M) :
    IntervalIntegrable (fun s => ∫ t in c..d, g (s, t)) volume a b := by
  have hm : Measurable (fun s => ∫ t in c..d, g (s, t)) := by
    simp only [intervalIntegral.intervalIntegral_eq_integral_uIoc]
    exact (measurable_const : Measurable (fun _ : ℝ => (if c ≤ d then 1 else -1 : ℝ))).smul
      (hg.stronglyMeasurable.integral_prod_right' (ν := volume.restrict (uIoc c d))).measurable
  apply bounded_intervalIntegrable hm
  intro s
  simpa only [Real.norm_eq_abs] using
    (intervalIntegral.norm_integral_le_of_norm_le_const (a := c) (b := d)
      (fun t _ => show ‖g (s, t)‖ ≤ M by simpa only [Real.norm_eq_abs] using hb (s, t)))

/-- Graph node GT-AXC#lipschitz (CTMAIN-ORDER §B.4 L.299):
Fubini applies to the bounded source primitive even at the singular corner. -/
theorem boxIntegral_swap {g : ℝ × ℝ → ℝ} {M a b c d : ℝ}
    (hg : Measurable g) (hb : ∀ z, |g z| ≤ M) :
    boxIntegral g a b c d = ∫ t in c..d, ∫ s in a..b, g (s, t) := by
  apply intervalIntegral_intervalIntegral_swap
  have hfinite : volume (uIoc a b ×ˢ uIoc c d : Set (ℝ × ℝ)) ≠ ⊤ :=
    ne_of_lt ((measure_mono (Set.prod_mono uIoc_subset_uIcc uIoc_subset_uIcc)).trans_lt
      ((isCompact_uIcc.prod isCompact_uIcc).measure_lt_top))
  exact Measure.integrableOn_of_bounded hfinite hg.aestronglyMeasurable
    (Eventually.of_forall fun z => by simpa only [Function.uncurry, Prod.eta, Real.norm_eq_abs] using hb z)

/-- Graph node GT-AXC#lipschitz (CTMAIN-ORDER §B.4 L.309):
rectangular increments have the sharp product-of-lengths bound. -/
theorem boxIntegral_abs_le {g : ℝ × ℝ → ℝ} {M a b c d : ℝ}
    (hb : ∀ z, |g z| ≤ M) :
    |boxIntegral g a b c d| ≤ M * |b - a| * |d - c| := by
  have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := a) (b := b)
    (fun s _ => show ‖∫ t in c..d, g (s, t)‖ ≤ M * |d - c| from
      intervalIntegral.norm_integral_le_of_norm_le_const
        (fun t _ => show ‖g (s, t)‖ ≤ M by simpa only [Real.norm_eq_abs] using hb (s, t)))
  simpa only [boxIntegral, Real.norm_eq_abs, mul_assoc, mul_comm, mul_left_comm] using h

/-- Graph node GT-AXC#lipschitz (CTMAIN-ORDER §B.4 L.299,L.309):
the rectangular primitive is the sum of two coordinate primitives and
a quadratic rectangular remainder. -/
theorem rectangleIntegral_decomposition {g : ℝ × ℝ → ℝ} {M : ℝ}
    (hg : Measurable g) (hb : ∀ z, |g z| ≤ M) (z w : ℝ × ℝ) :
    rectangleIntegral g z = rectangleIntegral g (z.1, w.2) +
      rectangleIntegral g (w.1, z.2) - rectangleIntegral g w +
        boxIntegral g w.1 z.1 w.2 z.2 := by
  have hinner : ∀ s, (∫ t in (0 : ℝ)..z.2, g (s, t)) =
      (∫ t in (0 : ℝ)..w.2, g (s, t)) + ∫ t in w.2..z.2, g (s, t) := by
    intro s
    exact (intervalIntegral.integral_add_adjacent_intervals
      (bounded_intervalIntegrable (hg.comp (measurable_const.prodMk measurable_id))
        (fun t => hb (s, t)))
      (bounded_intervalIntegrable (hg.comp (measurable_const.prodMk measurable_id))
        (fun t => hb (s, t)))).symm
  have hsplit : ∀ x : ℝ, rectangleIntegral g (x, z.2) =
      rectangleIntegral g (x, w.2) + boxIntegral g 0 x w.2 z.2 := by
    intro x
    unfold rectangleIntegral boxIntegral
    simp_rw [hinner]
    exact intervalIntegral.integral_add (outer_intervalIntegrable hg hb)
      (outer_intervalIntegrable hg hb)
  have houter : boxIntegral g 0 z.1 w.2 z.2 =
      boxIntegral g 0 w.1 w.2 z.2 + boxIntegral g w.1 z.1 w.2 z.2 := by
    exact (intervalIntegral.integral_add_adjacent_intervals
      (outer_intervalIntegrable hg hb) (outer_intervalIntegrable hg hb)).symm
  rw [hsplit z.1, houter]
  have h := hsplit w.1
  have hw : rectangleIntegral g (w.1, w.2) = rectangleIntegral g w := rfl
  rw [hw] at h
  linarith

/-- Graph node GT-AXC#lipschitz (CTMAIN-ORDER §B.4 L.299):
the bounded rectangular remainder has zero within-domain derivative. -/
theorem boxIntegral_hasFDerivWithinAt_zero {η M : ℝ} {g : ℝ × ℝ → ℝ}
    (hb : ∀ z, |g z| ≤ M) {w : ℝ × ℝ} (hw : w ∈ quadrant η) :
    HasFDerivWithinAt (fun z : ℝ × ℝ => boxIntegral g w.1 z.1 w.2 z.2)
      (0 : (ℝ × ℝ) →L[ℝ] ℝ) (quadrant η) w := by
  have hM : 0 ≤ M := (abs_nonneg (g (0, 0))).trans (hb (0, 0))
  have hO : (fun z : ℝ × ℝ => boxIntegral g w.1 z.1 w.2 z.2) =O[𝓝[quadrant η] w]
      (fun z => ‖z - w‖ ^ 2) := by
    apply isBigO_iff.mpr
    refine ⟨M, Eventually.of_forall fun z => ?_⟩
    have h1 : |z.1 - w.1| ≤ ‖z - w‖ := by
      simpa only [Real.norm_eq_abs, Prod.fst_sub] using norm_fst_le (z - w)
    have h2 : |z.2 - w.2| ≤ ‖z - w‖ := by
      simpa only [Real.norm_eq_abs, Prod.snd_sub] using norm_snd_le (z - w)
    have h := mul_le_mul h1 h2 (abs_nonneg _) (norm_nonneg _)
    rw [Real.norm_eq_abs, Real.norm_of_nonneg (sq_nonneg _)]
    exact (boxIntegral_abs_le hb).trans (by nlinarith [mul_le_mul_of_nonneg_left h hM])
  exact hO.hasFDerivWithinAt hw (by norm_num)

/-- Graph node GT-AXC#lipschitz (CTMAIN-ORDER §B.4 step 1, L.299):
a bounded source continuous off the corner has a C1 rectangular primitive,
with the two explicit line primitives as within-domain derivatives. -/
theorem rectangleIntegral_hasFDerivWithinAt {η M : ℝ} (hη : 0 < η)
    {g : ℝ × ℝ → ℝ} (hg : Measurable g)
    (hc : ContinuousOn g (quadrant η \ {(0, 0)})) (hb : ∀ z, |g z| ≤ M)
    {w : ℝ × ℝ} (hw : w ∈ quadrant η) :
    HasFDerivWithinAt (rectangleIntegral g)
      (primitiveY g w • ContinuousLinearMap.fst ℝ ℝ ℝ +
        primitiveX g w • ContinuousLinearMap.snd ℝ ℝ ℝ) (quadrant η) w := by
  have h0 : (0 : ℝ) ∈ Icc 0 η := ⟨le_rfl, hη.le⟩
  have hn : (Icc (0 : ℝ) η).Nontrivial := ⟨0, h0, η, ⟨hη.le, le_rfl⟩, hη.ne⟩
  have hcx : ContinuousOn (fun s : ℝ => primitiveY g (s, w.2)) (Icc 0 η) :=
    (primitiveY_continuousOn hη.le hg hc hb).comp
      (continuous_id.prodMk continuous_const).continuousOn (fun _ hs => ⟨hs, hw.2⟩)
  have hcy : ContinuousOn (fun t : ℝ => primitiveX g (w.1, t)) (Icc 0 η) :=
    (primitiveX_continuousOn hη.le hg hc hb).comp
      (continuous_const.prodMk continuous_id).continuousOn (fun _ ht => ⟨hw.1, ht⟩)
  have hx := (Gt05b.gt34_primitive_interval ordConnected_Icc hn h0
    (contDiffOn_zero.mpr hcx)).2 w.1 hw.1
  have hy := (Gt05b.gt34_primitive_interval ordConnected_Icc hn h0
    (contDiffOn_zero.mpr hcy)).2 w.2 hw.2
  have hdX := hx.comp_hasFDerivWithinAt w
    (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.hasFDerivWithinAt
    (fun (z : ℝ × ℝ) (hz : z ∈ quadrant η) => hz.1)
  have hdY := hy.comp_hasFDerivWithinAt w
    (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.hasFDerivWithinAt
    (fun (z : ℝ × ℝ) (hz : z ∈ quadrant η) => hz.2)
  have hdY' : HasFDerivWithinAt (fun z : ℝ × ℝ => rectangleIntegral g (w.1, z.2))
      (primitiveX g w • ContinuousLinearMap.snd ℝ ℝ ℝ) (quadrant η) w := by
    apply hdY.congr' _ hw
    intro z hz
    exact boxIntegral_swap hg hb
  have hdX' : HasFDerivWithinAt (fun z : ℝ × ℝ => rectangleIntegral g (z.1, w.2))
      (primitiveY g w • ContinuousLinearMap.fst ℝ ℝ ℝ) (quadrant η) w := hdX
  have hd := ((hdX'.add hdY').sub_const (rectangleIntegral g w)).add
    (boxIntegral_hasFDerivWithinAt_zero hb hw)
  simpa only [add_zero] using hd.congr'
    (fun z _ => rectangleIntegral_decomposition hg hb z w) hw

end CriticalCollapse.AxcLip
