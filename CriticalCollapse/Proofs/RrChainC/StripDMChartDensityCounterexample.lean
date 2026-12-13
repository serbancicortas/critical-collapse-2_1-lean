module

public import CriticalCollapse.Proofs.RrChainC.StripDMChart

@[expose] public section

namespace CriticalCollapse.RrChainC

open Set MeasureTheory
open scoped ContDiff

/-- GT-CONT-DM6: if the nonnegative density
is arbitrary, the three printed density conditions allow an integral
map that is constant on a nontrivial part of the transition interval. -/
theorem strip2B_nonnegativeChartDensityCounterexample {p vc : ℝ}
    (hp : 0 < p) (hvc : vc < 0) :
    ∃ g : ℝ → ℝ, ContDiffOn ℝ ∞ g (Iio 0) ∧
      (∀ v < 0, 0 ≤ g v) ∧ (∀ v ≤ vc, g v = 1) ∧
      (∀ v, vc/2 ≤ v → v < 0 → g v = p*(-v)^(p-1)) ∧
      ¬ InjOn (fun v => vc + ∫ t in vc..v, g t) (Icc vc (vc/2)) := by
  let a := (5/6:ℝ)*vc
  let b := (2/3:ℝ)*vc
  have hva : vc < a := by dsimp [a]; linarith
  have hab : a < b := by dsimp [a,b]; linarith
  have hbv : b < vc/2 := by dsimp [b]; linarith
  have hb0 : b < 0 := hbv.trans (by linarith)
  let l := fun v : ℝ => Real.smoothTransition ((v-vc)/(a-vc))
  let r := fun v : ℝ => Real.smoothTransition ((v-b)/(vc/2-b))
  let d := fun v : ℝ => p*(-v)^(p-1)
  let g := fun v : ℝ => (1-l v)+r v*d v
  have hl : ContDiff ℝ ∞ l := Real.smoothTransition.contDiff.comp (by fun_prop)
  have hr : ContDiff ℝ ∞ r := Real.smoothTransition.contDiff.comp (by fun_prop)
  have hd : ContDiffOn ℝ ∞ d (Iio 0) :=
    contDiffOn_const.mul
      (contDiffOn_id.neg.rpow_const_of_ne fun v hv => (neg_pos.mpr hv).ne')
  have hg : ContDiffOn ℝ ∞ g (Iio 0) :=
    (contDiffOn_const.sub hl.contDiffOn).add (hr.contDiffOn.mul hd)
  have hlZero (v : ℝ) (hv : v ≤ vc) : l v = 0 :=
    Real.smoothTransition.zero_of_nonpos
      (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hv) (sub_nonneg.mpr hva.le))
  have hrZero (v : ℝ) (hv : v ≤ b) : r v = 0 :=
    Real.smoothTransition.zero_of_nonpos
      (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hv) (sub_nonneg.mpr hbv.le))
  have hlOne (v : ℝ) (hv : a ≤ v) : l v = 1 :=
    Real.smoothTransition.one_of_one_le
      ((le_div_iff₀ (sub_pos.mpr hva)).2 (by linarith))
  have hrOne (v : ℝ) (hv : vc/2 ≤ v) : r v = 1 :=
    Real.smoothTransition.one_of_one_le
      ((le_div_iff₀ (sub_pos.mpr hbv)).2 (by linarith))
  refine ⟨g,hg,?_,?_,?_,?_⟩
  · intro v hv
    exact add_nonneg (sub_nonneg.mpr (Real.smoothTransition.le_one _))
      (mul_nonneg (Real.smoothTransition.nonneg _) (mul_nonneg hp.le (Real.rpow_nonneg (neg_nonneg.mpr hv.le) _)))
  · intro v hv
    simp [g,hlZero v hv,hrZero v (hv.trans ((hva.trans hab).le))]
  · intro v hv _
    simp [g,d,hlOne v (hab.le.trans (hbv.le.trans hv)),hrOne v hv]
  · intro hinj
    have hFlat : (∫ t in a..b, g t) = 0 := by
      calc
        _ = ∫ _ : ℝ in a..b, (0:ℝ) := by
          apply intervalIntegral.integral_congr
          intro v hv
          rw [uIcc_of_le hab.le] at hv
          simp [g,hlOne v hv.1,hrZero v hv.2]
        _ = 0 := intervalIntegral.integral_zero
    have hInt {s t : ℝ} (hs : s < 0) (ht : t < 0) :
        IntervalIntegrable g volume s t :=
      (hg.continuousOn.mono (fun _ hx => hx.2.trans_lt (max_lt hs ht))).intervalIntegrable
    have heq := intervalIntegral.integral_add_adjacent_intervals
      (hInt hvc (hab.trans hb0)) (hInt (hab.trans hb0) hb0)
    rw [hFlat,add_zero] at heq
    exact hab.ne (hinj ⟨hva.le,hab.le.trans hbv.le⟩ ⟨(hva.trans hab).le,hbv.le⟩
      (congrArg (vc+·) heq))

end CriticalCollapse.RrChainC
