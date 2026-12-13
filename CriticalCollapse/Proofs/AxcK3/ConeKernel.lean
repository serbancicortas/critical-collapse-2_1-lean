module

public import CriticalCollapse.Proofs.Geom2.AxcConstant

@[expose] public section

namespace CriticalCollapse.AxcK3Verified

open Set MeasureTheory Real

/-- The dimensionless tail kernel of Lemma K, CTMAIN-ORDER §B.3
L.274-L.277. -/
noncomputable def tailKernel (t : ℝ) : ℝ :=
  (Real.sqrt (1 + t) - Real.sqrt t) / (2 * (1 + t))

/-- The universal upper cone envelope after `s = R(y')`,
CTMAIN-ORDER §B.3 L.273-L.274. Real square root already truncates negative
arguments to zero. -/
noncomputable def coneKernel (D s : ℝ) : ℝ :=
  (1 - Real.sqrt (1 - D / s)) / (2 * Real.sqrt s)

/-- Graph node GT-AXC#two-step (CTMAIN-ORDER §B.3 (K2), L.274):
the dimensionless tail kernel is nonnegative. -/
theorem gtAxc_tailKernel_nonneg {t : ℝ} (ht : 0 ≤ t) : 0 ≤ tailKernel t := by
  apply div_nonneg
  · exact sub_nonneg.mpr (Real.sqrt_le_sqrt (by linarith))
  · linarith

/-- Graph node GT-AXC#two-step (CTMAIN-ORDER §B.3 (K2), L.274-L.277):
the landed improper-integral value also guarantees absolute integrability. -/
theorem gtAxc_tailKernel_integrable : IntegrableOn tailKernel (Ioi 0) := by
  by_contra h
  have hz := integral_undef h
  have hv : (∫ t in Ioi (0 : ℝ), tailKernel t) = Real.pi / 2 - 1 :=
    Geom2.gtAxc_contractionConstant
  have hp := Real.pi_gt_three
  linarith

/-- Graph node GT-AXC#two-step (CTMAIN-ORDER §B.3 (K2), L.274):
every finite initial piece of the tail integral is bounded by `C₀`. -/
theorem gtAxc_tailKernel_integral_le {T : ℝ} (hT : 0 ≤ T) :
    (∫ t in (0 : ℝ)..T, tailKernel t) ≤ Real.pi / 2 - 1 := by
  rw [intervalIntegral.integral_of_le hT]
  have hh := setIntegral_mono_set gtAxc_tailKernel_integrable
    (show 0 ≤ᵐ[volume.restrict (Ioi (0 : ℝ))] tailKernel from by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      exact gtAxc_tailKernel_nonneg ht.le)
    (show Ioc (0 : ℝ) T ≤ᵐ[volume] Ioi 0 from
      Filter.Eventually.of_forall (fun t ht => ht.1))
  exact hh.trans_eq Geom2.gtAxc_contractionConstant

/-- Graph node GT-AXC#two-step (CTMAIN-ORDER §B.3 (K2), L.274):
the change of scale `s = D(1+t)` produces exactly the dimensionless kernel. -/
theorem gtAxc_coneKernel_scale {D t : ℝ} (hD : 0 < D) (ht : 0 ≤ t) :
    D * coneKernel D (D * t + D) = Real.sqrt D * tailKernel t := by
  have h1 : 0 < 1 + t := by linarith
  have hD0 : D ≠ 0 := hD.ne'
  have h1' : (1 + t) ≠ 0 := h1.ne'
  have he : 1 - D / (D * t + D) = t / (1 + t) := by field_simp; ring
  have hs : Real.sqrt (D * t + D) = Real.sqrt D * Real.sqrt (1 + t) := by
    rw [show D * t + D = D * (1 + t) by ring, Real.sqrt_mul hD.le]
  unfold coneKernel tailKernel
  rw [he, hs, Real.sqrt_div ht]
  have hsd := Real.sqrt_pos.mpr hD
  have hst := Real.sqrt_pos.mpr h1
  field_simp
  rw [Real.sq_sqrt h1.le, Real.sq_sqrt hD.le]
  ring

/-- Graph node GT-AXC#two-step (CTMAIN-ORDER §B.3 (K2), L.274):
the scaled tail contributes at most `√D C₀`. -/
theorem gtAxc_coneKernel_tail {D E : ℝ} (hD : 0 < D) (hDE : D ≤ E) :
    (∫ s in D..E, coneKernel D s) ≤ Real.sqrt D * (Real.pi / 2 - 1) := by
  have hT : 0 ≤ E / D - 1 := by rw [sub_nonneg, le_div_iff₀ hD]; simpa using hDE
  have he : D * (E / D - 1) + D = E := by field_simp; ring
  have h := intervalIntegral.smul_integral_comp_mul_add (fun s => coneKernel D s)
    (a := 0) (b := E / D - 1) D D
  simp only [smul_eq_mul, mul_zero, zero_add, he] at h
  have hi : (∫ s in D..E, coneKernel D s) =
      Real.sqrt D * ∫ t in (0 : ℝ)..(E / D - 1), tailKernel t := by
    rw [← h, ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro t ht
    rw [uIcc_of_le hT] at ht
    exact gtAxc_coneKernel_scale hD ht.1
  rw [hi]
  exact mul_le_mul_of_nonneg_left (gtAxc_tailKernel_integral_le hT) (Real.sqrt_nonneg _)

/-- Graph node GT-AXC#two-step (CTMAIN-ORDER §B.3 (K2), L.273):
the cone envelope is continuous away from zero. -/
theorem gtAxc_coneKernel_continuous {D L E : ℝ} (hL : 0 < L) :
    ContinuousOn (coneKernel D) (Icc L E) := by
  unfold coneKernel
  apply ContinuousOn.div
  · exact continuousOn_const.sub
      ((continuousOn_const.sub (continuousOn_const.div continuousOn_id
        (fun s hs => (hL.trans_le hs.1).ne'))).sqrt)
  · exact continuousOn_const.mul continuousOn_id.sqrt
  · intro s hs
    exact mul_ne_zero (by norm_num) (Real.sqrt_pos.mpr (hL.trans_le hs.1)).ne'

/-- Graph node GT-AXC#two-step (CTMAIN-ORDER §B.3 (K2), L.274):
below the splitting threshold the cone envelope integrates to a square-root
difference. -/
theorem gtAxc_coneKernel_head {D L E : ℝ} (hL : 0 < L) (hLE : L ≤ E) (hED : E ≤ D) :
    (∫ s in L..E, coneKernel D s) = Real.sqrt E - Real.sqrt L := by
  have heq : (∫ s in L..E, coneKernel D s) = ∫ s in L..E, 1 / (2 * Real.sqrt s) := by
    apply intervalIntegral.integral_congr
    intro s hs
    rw [uIcc_of_le hLE] at hs
    have hs0 : 0 < s := hL.trans_le hs.1
    have h1 : 1 - D / s ≤ 0 := by
      rw [sub_nonpos, le_div_iff₀ hs0]
      simpa using hs.2.trans hED
    simp [coneKernel, Real.sqrt_eq_zero_of_nonpos h1]
  rw [heq]
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt
  · intro s hs
    rw [uIcc_of_le hLE] at hs
    exact Real.hasDerivAt_sqrt (hL.trans_le hs.1).ne'
  · apply ContinuousOn.intervalIntegrable
    exact continuousOn_const.div (continuousOn_const.mul continuousOn_id.sqrt)
      (fun s hs => by
        rw [uIcc_of_le hLE] at hs
        exact mul_ne_zero (by norm_num) (Real.sqrt_pos.mpr (hL.trans_le hs.1)).ne')

/-- Graph node GT-AXC#two-step (CTMAIN-ORDER §B.3 (K2), L.274-L.275):
the entire universal cone integral is bounded by `√D π/2 - √L`. -/
theorem gtAxc_coneKernel_integral_bound {D L E : ℝ}
    (hL : 0 < L) (hLD : L ≤ D) (hLE : L ≤ E) :
    (∫ s in L..E, coneKernel D s) ≤ Real.sqrt D * (Real.pi / 2) - Real.sqrt L := by
  have hD : 0 < D := hL.trans_le hLD
  by_cases hED : E ≤ D
  · rw [gtAxc_coneKernel_head hL hLE hED]
    have hs := Real.sqrt_le_sqrt hED
    have hp := mul_le_mul_of_nonneg_left Real.one_le_pi_div_two (Real.sqrt_nonneg D)
    nlinarith
  · have hDE : D ≤ E := le_of_not_ge hED
    have hi₁ := (gtAxc_coneKernel_continuous (D := D) (E := D) hL).intervalIntegrable_of_Icc (μ := volume) hLD
    have hi₂ := (gtAxc_coneKernel_continuous (D := D) (E := E) hD).intervalIntegrable_of_Icc (μ := volume) hDE
    rw [← intervalIntegral.integral_add_adjacent_intervals hi₁ hi₂,
      gtAxc_coneKernel_head hL hLD le_rfl]
    have ht := gtAxc_coneKernel_tail hD hDE
    nlinarith

/-- Graph node GT-AXC#two-step (CTMAIN-ORDER §B.3 (K2), L.273): the
universal cone envelope is nonnegative for a nonnegative threshold. -/
theorem gtAxc_coneKernel_nonneg {D s : ℝ} (hD : 0 ≤ D) (hs : 0 < s) :
    0 ≤ coneKernel D s := by
  have harg : 1 - D / s ≤ 1 := by linarith [div_nonneg hD hs.le]
  have hsqrt := Real.sqrt_le_sqrt harg
  apply div_nonneg
  · simpa using sub_nonneg.mpr hsqrt
  · positivity

/-- Graph node GT-AXC#two-step (CTMAIN-ORDER §B.3 (K2), L.274-L.275):
starting above the lower radius bound can only decrease the nonnegative
cone integral. -/
theorem gtAxc_coneKernel_integral_bound_from {D L R E : ℝ}
    (hL : 0 < L) (hLD : L ≤ D) (hLR : L ≤ R) (hRE : R ≤ E) :
    (∫ s in R..E, coneKernel D s) ≤ Real.sqrt D * (Real.pi / 2) - Real.sqrt L := by
  have hi := (gtAxc_coneKernel_continuous (D := D) (E := E) hL).intervalIntegrable_of_Icc
    (μ := volume) (hLR.trans hRE)
  have hh := intervalIntegral.integral_mono_interval hLR hRE le_rfl
    (show 0 ≤ᵐ[volume.restrict (Ioc L E)] coneKernel D from by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
      exact gtAxc_coneKernel_nonneg (hL.le.trans hLD) (hL.trans hs.1)) hi
  exact hh.trans (gtAxc_coneKernel_integral_bound hL hLD (hLR.trans hRE))

/-- Graph node GT-AXC#two-step (CTMAIN-ORDER §B.3 (K2), L.273-L.275):
change of variables through an increasing radius bounds every integrand
under the universal cone envelope. -/
theorem gtAxc_cone_integral_control {Y D L M : ℝ} {R R' f : ℝ → ℝ}
    (hY : 0 ≤ Y) (hL : 0 < L) (hLD : L ≤ D) (hM : 0 ≤ M)
    (hc : ContinuousOn R (Icc 0 Y))
    (hd : ∀ t ∈ Ioo 0 Y, HasDerivAt R (R' t) t)
    (hd0 : ∀ t ∈ Ioo 0 Y, 0 ≤ R' t) (hLR : L ≤ R 0)
    (hf : AEStronglyMeasurable f (volume.restrict (Ioo 0 Y)))
    (hb : ∀ t ∈ Icc 0 Y, |f t| ≤ M * (coneKernel D (R t) * R' t)) :
    IntervalIntegrable f volume 0 Y ∧
      |∫ t in (0 : ℝ)..Y, f t| ≤
        M * (Real.sqrt D * (Real.pi / 2) - Real.sqrt L) := by
  have hmono : MonotoneOn R (Icc 0 Y) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 Y) hc
    · simpa only [interior_Icc] using
        (fun t ht => (hd t ht).hasDerivWithinAt :
          ∀ t ∈ Ioo 0 Y, HasDerivWithinAt R (R' t) (Ioo 0 Y) t)
    · simpa only [interior_Icc] using hd0
  have hRE : R 0 ≤ R Y := hmono ⟨le_rfl, hY⟩ ⟨hY, le_rfl⟩ hY
  have hc' : ContinuousOn R (uIcc 0 Y) := by simpa only [uIcc_of_le hY] using hc
  have hd' : ∀ t ∈ Ioo (min 0 Y) (max 0 Y), HasDerivAt R (R' t) t := by
    simpa only [min_eq_left hY, max_eq_right hY] using hd
  have hd0' : ∀ t ∈ Ioo (min 0 Y) (max 0 Y), 0 ≤ R' t := by
    simpa only [min_eq_left hY, max_eq_right hY] using hd0
  have hg : IntervalIntegrable (coneKernel D) volume (R 0) (R Y) :=
    (gtAxc_coneKernel_continuous (D := D) (E := R Y) (hL.trans_le hLR)).intervalIntegrable_of_Icc hRE
  have hi : IntervalIntegrable (fun t => coneKernel D (R t) * R' t) volume 0 Y :=
    (intervalIntegral.integrable_comp_mul_deriv_iff_of_deriv_nonneg hc' hd' hd0').2 hg
  have hif : IntervalIntegrable f volume 0 Y := by
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hY]
    have hgi := (intervalIntegrable_iff_integrableOn_Ioo_of_le hY).1 (hi.const_mul M)
    apply hgi.mono' hf
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    simpa only [Real.norm_eq_abs] using hb t ⟨ht.1.le, ht.2.le⟩
  have hs : (∫ t in (0 : ℝ)..Y, coneKernel D (R t) * R' t) =
      ∫ s in R 0..R Y, coneKernel D s :=
    intervalIntegral.integral_comp_mul_deriv_of_deriv_nonneg (g := coneKernel D) hc' hd' hd0'
  have hn := intervalIntegral.norm_integral_le_of_norm_le (f := f) hY
    (Filter.Eventually.of_forall (fun t ht => by
      simpa only [Real.norm_eq_abs] using hb t (Ioc_subset_Icc_self ht))) (hi.const_mul M)
  rw [Real.norm_eq_abs, intervalIntegral.integral_const_mul, hs] at hn
  exact ⟨hif, hn.trans (mul_le_mul_of_nonneg_left
    (gtAxc_coneKernel_integral_bound_from hL hLD hLR hRE) hM)⟩

end CriticalCollapse.AxcK3Verified
