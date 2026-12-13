module

public import CriticalCollapse.Proofs.RrChainD.MixedChartSlope
public import CriticalCollapse.Proofs.GarfEight.Chart
public import CriticalCollapse.Proofs.Model2.DiffeoOf
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

@[expose] public section

namespace CriticalCollapse.RrChainD
open Set MeasureTheory GarfEight DoubleNull Filter
open scoped Topology
open scoped ContDiff

/-- Section 6 mixed chart (GT-CONT §2.9, L.549–555). The source's integral
is smooth and increasing on the negative v half-line. Its identity part
contains the first-strip seam when the splice point is chosen above it;
the shift on the overlap is exactly the source's value of κ. -/
theorem strip2G_mixedChartNegative {n vC : ℝ} (hC : vC < 0)
    {g : ℝ → ℝ} (hg : ContDiffOn ℝ ∞ g (Iio 0))
    (hgpos : ∀ v < 0, 0 < g v) (hgLeft : EqOn g (fun _ => 1) (Iic vC))
    (hgRight : EqOn g (fun v => (2*n)⁻¹*(-v)^((2*n)⁻¹-1)) (Ico (vC/2) 0)) :
    let H := fun v => vC + ∫ s in vC..v, g s
    let V := fun v : ℝ => -(-v)^((2*n)⁻¹ : ℝ)
    let κ := H (vC/2) - V (vC/2)
    ContDiffOn ℝ ∞ H (Iio 0) ∧ StrictMonoOn H (Iio 0) ∧
      (∀ v < 0, HasDerivAt H (g v) v) ∧ EqOn H id (Iic vC) ∧
      EqOn H (fun v => V v + κ) (Ico (vC/2) 0) := by
  intro H V κ
  have hcont := hg.continuousOn
  have hint (a b : ℝ) (ha : a < 0) (hb : b < 0) : IntervalIntegrable g volume a b :=
    (hcont.mono (fun x hx => (le_max_iff.mp hx.2).elim
      (fun h => h.trans_lt ha) (fun h => h.trans_lt hb))).intervalIntegrable
  have hder (v : ℝ) (hv : v < 0) : HasDerivAt H (g v) v := by
    have hc : ContinuousAt g v := (hcont v hv).continuousAt (Iio_mem_nhds hv)
    have hm : StronglyMeasurableAtFilter g (𝓝 v) :=
      hcont.stronglyMeasurableAtFilter isOpen_Iio v hv
    exact (intervalIntegral.integral_hasDerivAt_right (hint vC v hC hv) hm hc).const_add vC
  have hSmooth : ContDiffOn ℝ ∞ H (Iio 0) := by
    rw [contDiffOn_infty_iff_deriv_of_isOpen isOpen_Iio]
    exact ⟨fun v hv => (hder v hv).differentiableAt.differentiableWithinAt,
      hg.congr (fun v hv => (hder v hv).deriv)⟩
  refine ⟨hSmooth, strictMonoOn_of_deriv_pos (convex_Iio (0 : ℝ))
    hSmooth.continuousOn (fun v hv => ?_), hder, ?_, ?_⟩
  · rw [interior_Iio] at hv
    rw [(hder v hv).deriv]
    exact hgpos v hv
  · intro v hv
    have hi : ∫ s in vC..v, g s = ∫ _ in vC..v, (1 : ℝ) :=
      intervalIntegral.integral_congr (fun x hx => hgLeft
        (hx.2.trans (max_eq_left hv).le))
    rw [show H v = vC + ∫ s in vC..v, g s from rfl, hi]
    simp
  · intro v hv
    have hmid : vC / 2 < 0 := by linarith
    have hadd := intervalIntegral.integral_add_adjacent_intervals
      (hint vC (vC/2) hC hmid) (hint (vC/2) v hmid hv.2)
    have hFTC : (∫ x in vC/2..v, g x) = V v - V (vC/2) := by
      apply intervalIntegral.integral_eq_sub_of_hasDerivAt _ (hint (vC/2) v hmid hv.2)
      intro x hx
      rw [uIcc_of_le hv.1] at hx
      rw [hgRight ⟨hx.1,hx.2.trans_lt hv.2⟩]
      have hx0 : 0 < -x := neg_pos.mpr (hx.2.trans_lt hv.2)
      have hd := (((hasDerivAt_id x).neg).rpow_const
        (p := (2*n)⁻¹) (Or.inl (ne_of_gt hx0))).neg
      have hFunction : (-(fun y : ℝ => (-y)^((2*n)⁻¹ : ℝ))) = V := by
        funext y
        simp only [Pi.neg_apply, V]
      simpa only [id_eq, Pi.neg_apply, neg_one_mul, neg_mul, neg_neg, one_mul, hFunction]
        using hd
    dsimp [H, κ]
    linarith only [hadd, hFTC]

/-- Section 6 mixed chart (GT-CONT §2.9, L.549–562). The source's
strict-positive interpolation yields a smooth increasing map in the
physical V coordinate, with an affine formula on an open neighborhood
of V = 0. Its compact-interval inverses have the C⁴ regularity needed by
null covariance. -/
theorem strip2G_mixedChart_of_positiveSlope {n vC : ℝ} (hn : 0 < n) (hC : vC < 0)
    {g : ℝ → ℝ} (hg : ContDiffOn ℝ ∞ g (Iio 0))
    (hgpos : ∀ v < 0, 0 < g v) (hgLeft : EqOn g (fun _ => 1) (Iic vC))
    (hgRight : EqOn g (fun v => (2*n)⁻¹*(-v)^((2*n)⁻¹-1)) (Ico (vC/2) 0)) :
    let H := fun v => vC + ∫ s in vC..v, g s
    let V := fun v : ℝ => -(-v)^((2*n)⁻¹ : ℝ)
    let κ := H (vC/2) - V (vC/2)
    let ξ := fun x => if x < 0 then H (chartV n x) else x + κ
    ContDiff ℝ ∞ ξ ∧ (∀ x, 0 < deriv ξ x) ∧
      (∀ x < 0, HasDerivAt ξ (g (chartV n x)*chartJacobian n x) x) ∧
      EqOn (ξ ∘ V) id (Iic vC) ∧ EqOn ξ (fun x => x + κ) (Ici (V (vC/2))) ∧
      ∀ a b : ℝ, a < b →
        DoubleNull.IsIncrDiffeoOn 4 ξ (Function.invFunOn ξ (Icc a b))
          (Icc a b) (Icc (ξ a) (ξ b)) := by
  intro H V κ ξ
  obtain ⟨hH, _, hder, hLeft, hRight⟩ := strip2G_mixedChartNegative (n := n) hC hg hgpos hgLeft hgRight
  have hn2 : 0 < 2*n := mul_pos (by norm_num) hn
  have hVneg (v : ℝ) (hv : v < 0) : V v < 0 :=
    neg_neg_of_pos (Real.rpow_pos_of_pos (neg_pos.mpr hv) _)
  have hneg (x : ℝ) (hx : x < 0) : chartV n x < 0 :=
    neg_neg_of_pos (Real.rpow_pos_of_pos (neg_pos.mpr hx) _)
  have hleftInv (v : ℝ) (hv : v < 0) : chartV n (V v) = v := by
    dsimp [V, chartV]
    rw [neg_neg, ← Real.rpow_mul (neg_pos.mpr hv).le, inv_mul_cancel₀ hn2.ne',
      Real.rpow_one, neg_neg]
  have hrightInv (x : ℝ) (hx : x < 0) : V (chartV n x) = x := by
    dsimp [V, chartV]
    rw [neg_neg, ← Real.rpow_mul (neg_pos.mpr hx).le, mul_inv_cancel₀ hn2.ne',
      Real.rpow_one, neg_neg]
  have hmid : vC/2 < 0 := by linarith
  have h_affine : EqOn ξ (fun x => x+κ) (Ici (V (vC/2))) := by
    intro x hx
    by_cases hx0 : x < 0
    · have hvlow : vC/2 ≤ chartV n x := by
        rw [← hleftInv _ hmid]
        exact neg_le_neg (Real.rpow_le_rpow (neg_pos.mpr hx0).le (neg_le_neg hx) hn2.le)
      calc
        ξ x = H (chartV n x) := ite_eq_left hx0
        _ = V (chartV n x) + κ := hRight ⟨hvlow,hneg x hx0⟩
        _ = x + κ := by rw [hrightInv x hx0]
    · exact ite_eq_right hx0
  have hlocal (x : ℝ) (hx : x < 0) : ξ =ᶠ[𝓝 x] H ∘ chartV n := by
    filter_upwards [Iio_mem_nhds hx] with y hy
    exact ite_eq_left hy
  have hnear (x : ℝ) (hx : 0 ≤ x) : ξ =ᶠ[𝓝 x] fun y => y+κ := by
    filter_upwards [Ici_mem_nhds ((hVneg _ hmid).trans_le hx)] with y hy
    exact h_affine hy
  have hsmooth : ContDiff ℝ ∞ ξ := by
    rw [contDiff_iff_contDiffAt]
    intro x
    by_cases hx : x < 0
    · have hh := (hH _ (hneg x hx)).contDiffAt (Iio_mem_nhds (hneg x hx))
      have hv : ContDiffAt ℝ ∞ (chartV n) x := by
        unfold chartV
        exact ((contDiffAt_id.neg.rpow_const_of_ne (neg_ne_zero.mpr hx.ne)).neg)
      exact (hh.comp x hv).congr_of_eventuallyEq (hlocal x hx)
    · exact (show ContDiffAt ℝ ∞ (fun y : ℝ => y+κ) x by fun_prop).congr_of_eventuallyEq
        (hnear x (le_of_not_gt hx))
  have hDerivative (x : ℝ) (hx : x < 0) :
      HasDerivAt ξ (g (chartV n x)*chartJacobian n x) x :=
    ((hder _ (hneg x hx)).comp x (garfEight_chartJacobian n x hx)).congr_of_eventuallyEq
      (hlocal x hx)
  have hpos (x : ℝ) : 0 < deriv ξ x := by
    by_cases hx : x < 0
    · rw [(hDerivative x hx).deriv]
      exact mul_pos (hgpos _ (hneg x hx)) (mul_pos hn2
        (Real.rpow_pos_of_pos (neg_pos.mpr hx) _))
    · rw [(((hasDerivAt_id x).add_const κ).congr_of_eventuallyEq
        (hnear x (le_of_not_gt hx))).deriv]
      exact zero_lt_one
  refine ⟨hsmooth, hpos, hDerivative, ?_, h_affine, ?_⟩
  · intro v hv
    change ξ (V v) = v
    have hv0 : v < 0 := hv.trans_lt hC
    change (if V v < 0 then H (chartV n (V v)) else V v + κ) = v
    rw [ite_eq_left (hVneg v hv0), hleftInv v hv0]
    exact hLeft hv
  · intro a b hab
    have hS : IsIncrDiffeoOn 4 ξ (Function.invFunOn ξ (Icc a b))
        (Icc a b) (ξ '' Icc a b) := Model2.isIncrDiffeoOn_of_contDiffOn_derivWithin_pos
      ordConnected_Icc ⟨a,⟨le_rfl,hab.le⟩,b,⟨hab.le,le_rfl⟩,hab.ne⟩
      (hsmooth.of_le (by simp)).contDiffOn (by norm_num)
      (fun x hx => by
        rw [(hsmooth.differentiable (by simp) x).derivWithin (uniqueDiffOn_Icc hab x hx)]
        exact hpos x)
    rwa [ContinuousOn.image_Icc_of_monotoneOn hab.le hsmooth.continuous.continuousOn
        hS.strictMonoOn.monotoneOn]
      at hS

/-- Section 6 mixed chart (GT-CONT §2.9, L.548–562). The splice can
be chosen after the first-strip seam and the center neighborhood. The
mixed coordinates at the seam and at V = 0 are respectively the
physical negative v value and the source shift κ. In particular, the
whole second strip is a rectangle in the chosen mixed chart. -/
theorem strip2G_exists_mixedChart {n t eta ve : ℝ}
    (hn : 0 < n) (hcenter : t+eta < 0) (hve : ve < 0) :
    ∃ vC ∈ Ioo (max (t+eta) ve) 0, ∃ g : ℝ → ℝ,
      ContDiffOn ℝ ∞ g (Iio 0) ∧ (∀ v < 0, 0 < g v) ∧
      EqOn g (fun _ => 1) (Iic vC) ∧
      EqOn g (fun v => (2*n)⁻¹*(-v)^((2*n)⁻¹-1)) (Ico (vC/2) 0) ∧
      let H := fun v => vC + ∫ s in vC..v, g s
      let V := fun v : ℝ => -(-v)^((2*n)⁻¹ : ℝ)
      let κ := H (vC/2) - V (vC/2)
      let ξ := fun x => if x < 0 then H (chartV n x) else x+κ
      ξ (V ve) = ve ∧ HasDerivAt ξ (chartJacobian n (V ve)) (V ve) ∧
      ξ 0 = κ ∧ vC < κ ∧
      ContDiff ℝ ∞ ξ ∧ (∀ x, 0 < deriv ξ x) ∧
      ∀ a b : ℝ, a < b →
        IsIncrDiffeoOn 4 ξ (Function.invFunOn ξ (Icc a b))
          (Icc a b) (Icc (ξ a) (ξ b)) := by
  obtain ⟨vC,hCv,hC⟩ := exists_between (max_lt hcenter hve)
  obtain ⟨g,hg,hpos,hLeft,hRight⟩ := strip2G_exists_mixedChartSlope hn hC
  obtain ⟨hs,hd,hDerivative,hId,_,hDiff⟩ := strip2G_mixedChart_of_positiveSlope
    hn hC hg hpos hLeft hRight
  refine ⟨vC,⟨hCv,hC⟩,g,hg,hpos,hLeft,hRight,hId ((le_max_right _ _).trans hCv.le),
    ?_, by simp, ?_, hs,hd,hDiff⟩
  · let Ve : ℝ := -(-ve)^((2*n)⁻¹ : ℝ)
    have hVe : Ve < 0 := neg_neg_of_pos (Real.rpow_pos_of_pos (neg_pos.mpr hve) _)
    have hInv : chartV n Ve = ve := by
      dsimp [chartV, Ve]
      rw [neg_neg, ← Real.rpow_mul (neg_pos.mpr hve).le,
        inv_mul_cancel₀ (show 2*n ≠ 0 by positivity), Real.rpow_one, neg_neg]
    have hAt := hDerivative Ve hVe
    rwa [hInv, hLeft ((le_max_right _ _).trans hCv.le), one_mul] at hAt
  · obtain ⟨_, hmono, _, hHLeft, _⟩ := strip2G_mixedChartNegative (n := n) hC hg hpos hLeft hRight
    have hmid : vC/2 < 0 := by linarith
    have hlt := hmono hC hmid (by linarith : vC < vC/2)
    rw [hHLeft (show vC ∈ Iic vC from le_rfl)] at hlt
    have hVmid : -(-(vC/2))^((2*n)⁻¹ : ℝ) < 0 :=
      neg_neg_of_pos (Real.rpow_pos_of_pos (neg_pos.mpr hmid) _)
    dsimp only [id_eq] at hlt
    change vC < (vC + ∫ s in vC..vC/2, g s) - (-(-(vC/2))^((2*n)⁻¹ : ℝ))
    linarith only [hlt, hVmid]

end CriticalCollapse.RrChainD
