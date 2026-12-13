module

public import CriticalCollapse.Proofs.BpChainA.BackgroundRegion
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

@[expose] public section
namespace CriticalCollapse.BpChainA
open Set Filter Topology MeasureTheory

/-- Graph node BP-BG#initial-values-delta, scalar calculation
: the radius increment estimate and cone decay
give all three source delta bounds. This is an algebra helper; the radius
increment still has to be obtained from the solution's A1 bootstrap. -/
theorem bg_delta_chain {u0 u v b r : ℝ} (hu : u ∈ Ico u0 0)
    (hv : 0 ≤ v) (hvsmall : v ≤ |u0| / 2000)
    (hinc : r - |u| / 2 ≤ 100 * Real.exp (-b) * v)
    (hdecay : Real.exp (-b) ≤ (u / u0) ^ 2) :
    r / (|u| / 2) - 1 ≤ 200 * Real.exp (-b) * v / |u| ∧
    200 * Real.exp (-b) * v / |u| ≤ 200 * v * |u| / u0 ^ 2 ∧
    200 * v * |u| / u0 ^ 2 ≤ 1 / 10 := by
  have hu0 : u0 < 0 := hu.1.trans_lt hu.2
  have hau : 0 < |u| := abs_pos.mpr hu.2.ne
  have hau0 : 0 < |u0| := abs_pos.mpr hu0.ne
  have habs : |u| ≤ |u0| := by rw [abs_of_neg hu.2, abs_of_neg hu0]; linarith [hu.1]
  refine ⟨?_, ?_, ?_⟩
  · have hh : (r - |u| / 2) / (|u| / 2) ≤ (100 * Real.exp (-b) * v) / (|u| / 2) :=
      div_le_div_of_nonneg_right hinc (by positivity)
    convert hh using 1 <;> field_simp <;> ring
  · calc
      _ ≤ 200 * (u / u0) ^ 2 * v / |u| := by gcongr
      _ = _ := by rw [abs_of_neg hu.2]; field_simp
  · apply (div_le_iff₀ (sq_pos_of_ne_zero hu0.ne)).mpr
    have hh := mul_le_mul hvsmall habs (abs_nonneg _) (div_nonneg hau0.le (by norm_num))
    nlinarith [sq_abs u0]

/-- Graph node BP-BG#geometry-improve-A2, final exponential calculation
: a nonnegative logarithmic ratio at most
one half gives exactly the source two-sided gamma comparison. -/
theorem bg_gamma_comparison {gamma gamma0 : ℝ} (hg : 0 < gamma) (hg0 : 0 < gamma0)
    (hlow : 0 ≤ Real.log (gamma / gamma0)) (hhigh : Real.log (gamma / gamma0) ≤ 1 / 2) :
    gamma0 ≤ gamma ∧ gamma ≤ Real.exp (1 / 2) * gamma0 := by
  have hex : Real.exp (Real.log (gamma / gamma0)) = gamma / gamma0 :=
    Real.exp_log (div_pos hg hg0)
  constructor
  · have hh := Real.exp_le_exp.mpr hlow
    rw [Real.exp_zero, hex] at hh
    simpa only [one_mul] using (le_div_iff₀ hg0).mp hh
  · have hh := Real.exp_le_exp.mpr hhigh
    rw [hex] at hh
    exact (div_le_iff₀ hg0).mp hh

/-- Graph node BP-BG#improve-A1, constant calculation
: the source choices of epsilon-five and v-zero
make the displayed b-increment bound at most log 2. This helper leaves
the double-integral estimate as a separate mathematical obligation. -/
theorem bg_b_increment_small {L a0 u0 v s : ℝ}
    (hL : 0 < L) (ha0 : 0 < a0) (hu0 : u0 < 0)
    (hv : v ≤ 1 / (40000 * L * a0 * |u0|))
    (hvs : v * s ≤ bgEpsilon L a0) :
    10000 * L * a0 * |u0| * v + 16000000 * L * a0 * v * s ≤ Real.log 2 := by
  have hau0 : 0 < |u0| := abs_pos.mpr hu0.ne
  have hden : 0 < 40000 * L * a0 * |u0| := by positivity
  have hv' := (le_div_iff₀ hden).mp hv
  have heps := min_le_right (1 : ℝ) (Real.log 2 / (32000000 * L * a0))
  have hvs' : v * s ≤ Real.log 2 / (32000000 * L * a0) := hvs.trans heps
  have he' := (le_div_iff₀ (by positivity : 0 < 32000000 * L * a0)).mp hvs'
  nlinarith [Real.log_two_gt_d9]

/-- Graph node BP-BG#improve-A1, exponential calculation
: the logarithmic b comparison improves A1
with exactly the source lower and upper constants. -/
theorem bg_improve_a1_exp {b b0 dv : ℝ}
    (hb : |b - b0| ≤ Real.log 2) (hdv : dv = (1 / 2) * Real.exp (-b)) :
    Real.exp (-b0) / 4 ≤ dv ∧ dv ≤ Real.exp (-b0) := by
  have hb' := abs_le.mp hb
  have hlow : Real.exp (-b0) / 2 ≤ Real.exp (-b) := by
    have hh := Real.exp_le_exp.mpr (show -b0 - Real.log 2 ≤ -b by linarith [hb'.2])
    simpa only [Real.exp_sub, Real.exp_log (by norm_num : (0 : ℝ) < 2)] using hh
  have hhigh : Real.exp (-b) ≤ Real.exp (-b0) * 2 := by
    have hh := Real.exp_le_exp.mpr (show -b ≤ -b0 + Real.log 2 by linarith [hb'.1])
    simpa only [Real.exp_add, Real.exp_log (by norm_num : (0 : ℝ) < 2)] using hh
  rw [hdv]
  constructor <;> linarith

/-- Graph node BP-BG#bg4-energy-bound, pointwise calculation
: the source geometry and gamma comparison
turn the exact incoming mass equation into the stated energy domination. -/
theorem bg4_pointwise {u gamma0 gamma r duPhi duMass : ℝ}
    (hg0 : 0 < gamma0) (hg : 0 < gamma) (hr : |u| / 2 ≤ r)
    (hcomp : gamma ≤ 2 * gamma0) (hm : -duMass = 4 * r / gamma * duPhi ^ 2) :
    |u| * gamma0⁻¹ * duPhi ^ 2 ≤ -duMass := by
  have hratio : |u| / gamma0 ≤ 4 * r / gamma := by
    apply (div_le_div_iff₀ hg0 hg).mpr
    have hh := mul_le_mul_of_nonneg_left hcomp (abs_nonneg u)
    nlinarith [mul_nonneg (by linarith : 0 ≤ 2 * r - |u|) hg0.le]
  calc
    _ = (|u| / gamma0) * duPhi ^ 2 := rfl
    _ ≤ (4 * r / gamma) * duPhi ^ 2 := mul_le_mul_of_nonneg_right hratio (sq_nonneg _)
    _ = _ := hm.symm

/-- Graph node BP-BG#bg4-energy-bound, closed-slice integration
: integrate pointwise energy domination on
a closed subinterval of the P-slice. The improper endpoint and indicator
limit remain separate from this analysis helper. -/
theorem bg4_closed_slice {a b L u : ℝ} {energy mass dmass : ℝ → ℝ}
    (hab : a ≤ b) (hL : 0 ≤ L) (he : ContinuousOn energy (Icc a b))
    (hm : ContinuousOn mass (Icc a b)) (hdm : ContinuousOn dmass (Icc a b))
    (hd : ∀ t ∈ Ioo a b, HasDerivAt mass (dmass t) t)
    (hdom : ∀ t ∈ Icc a b, energy t ≤ -dmass t)
    (hdrop : mass a - mass b ≤ L * u ^ 2) :
    (∫ t in a..b, energy t) ≤ 50 * L * u ^ 2 := by
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab hm hd
    (hdm.intervalIntegrable_of_Icc (μ := volume) hab)
  have hh := intervalIntegral.integral_mono_on hab
    (he.intervalIntegrable_of_Icc (μ := volume) hab)
    (hdm.neg.intervalIntegrable_of_Icc (μ := volume) hab) hdom
  change (∫ t in a..b, energy t) ≤ ∫ t in a..b, -dmass t at hh
  rw [intervalIntegral.integral_neg, hFTC] at hh
  nlinarith [mul_nonneg hL (sq_nonneg u)]

end CriticalCollapse.BpChainA
