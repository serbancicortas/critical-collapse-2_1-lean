module

public import CriticalCollapse.Proofs.RrChainE.SharpnessSourceScale
public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

@[expose] public section
namespace CriticalCollapse.RrChainE
open Set Filter NCData
open scoped Topology

/-- RR-F1-FA (RR-F1-DOWNSTREAM §3.3): at the literal polynomial test
scale the ratio between the perturbed and background incoming powers
tends to one as epsilon tends to zero from the right. -/
theorem rrF1FA_testPowerRatio {uIn c delta : ℝ} (hu : uIn < 0) (hd : 0 < delta) :
    Tendsto (fun eps : ℝ =>
      (min |uIn| ((delta*eps)^((c^2+1)⁻¹)))^((cEps c eps)^2-c^2)) (𝓝[>] 0) (𝓝 1) := by
  let q : ℝ := c^2+1
  have hq : 0 < q := by dsimp [q]; positivity
  have hU : 0 < |uIn| := abs_pos.mpr hu.ne
  have hL : Tendsto (fun e : ℝ => e * Real.log e) (𝓝[>] 0) (𝓝 0) := by
    simpa using (Real.continuous_mul_log.continuousAt (x := (0 : ℝ))).tendsto.mono_left
      (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
  have hE : Tendsto (fun e : ℝ => e) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have hSum : Tendsto (fun e : ℝ => e * Real.log delta + e * Real.log e)
      (𝓝[>] 0) (𝓝 0) := by
    simpa using (hE.mul_const (Real.log delta)).add hL
  have hPoly : Tendsto (fun e : ℝ => (e-2)*c^2*q⁻¹) (𝓝[>] 0)
      (𝓝 ((0-2)*c^2*q⁻¹)) := (hE.sub_const 2 |>.mul_const (c^2)).mul_const q⁻¹
  have hLim : Tendsto (fun e : ℝ =>
      Real.exp (((e-2)*c^2*q⁻¹)*(e*Real.log delta+e*Real.log e))) (𝓝[>] 0) (𝓝 1) := by
    simpa only [mul_zero,Real.exp_zero] using (hPoly.mul hSum).rexp
  apply hLim.congr'
  filter_upwards [Ioo_mem_nhdsGT (div_pos (Real.rpow_pos_of_pos hU q) hd)] with e he
  have hde : 0 < delta*e := mul_pos hd he.1
  have hroot : (delta*e)^q⁻¹ ≤ |uIn| := by
    apply (Real.rpow_le_rpow_iff (Real.rpow_nonneg hde.le _) hU.le hq).mp
    rw [Real.rpow_inv_rpow hde.le hq.ne']
    simpa only [mul_comm e delta] using ((lt_div_iff₀ hd).mp he.2).le
  change _ = (min |uIn| ((delta*e)^q⁻¹))^((cEps c e)^2-c^2)
  rw [min_eq_right hroot,Real.rpow_def_of_pos (Real.rpow_pos_of_pos hde _),
    Real.log_rpow hde,Real.log_mul hd.ne' he.1.ne']
  congr 1
  unfold cEps
  ring

/-- RR-F1-FA (RR-F1-DOWNSTREAM §3.3): on the actual minimum scale
the smallness condition also holds for the perturbed power, with
a uniform factor of two. -/
theorem rrF1FA_testPerturbedPower {uIn c delta : ℝ} (hu : uIn < 0) (hd : 0 < delta) :
    ∀ᶠ eps : ℝ in 𝓝[>] 0,
      (min |uIn| ((delta*eps)^((c^2+1)⁻¹)))^((cEps c eps)^2+1) ≤ 2*delta*eps := by
  have hRatio := rrF1FA_testPowerRatio (c := c) hu hd (Iio_mem_nhds (show (1 : ℝ) < 2 by norm_num))
  filter_upwards [hRatio,self_mem_nhdsWithin] with e hR he
  have he' : 0 < e := he
  let U := min |uIn| ((delta*e)^((c^2+1)⁻¹))
  have hde := mul_pos hd he'
  have hU : 0 < U := lt_min (abs_pos.mpr hu.ne) (Real.rpow_pos_of_pos hde _)
  have hScale : U^(c^2+1) ≤ delta*e := by
    calc
      U^(c^2+1) ≤ (((delta*e)^((c^2+1)⁻¹)))^(c^2+1) :=
        Real.rpow_le_rpow hU.le (min_le_right _ _) (by positivity)
      _ = _ := Real.rpow_inv_rpow hde.le (by positivity)
  have hR' : U^((cEps c e)^2-c^2) < 2 := hR
  calc
    U^((cEps c e)^2+1) = U^((cEps c e)^2-c^2)*U^(c^2+1) := by
      rw [← Real.rpow_add hU]
      congr 1
      ring
    _ ≤ 2*(delta*e) := mul_le_mul hR'.le hScale (by positivity) (by norm_num)
    _ = _ := by ring

end CriticalCollapse.RrChainE
