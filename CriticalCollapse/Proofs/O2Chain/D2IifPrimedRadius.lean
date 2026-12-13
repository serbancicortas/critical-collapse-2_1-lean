module

public import CriticalCollapse.Proofs.Elem.BN01
public import CriticalCollapse.Proofs.MiscBGB.FirstStripScalarCoefficientLogs
public import CriticalCollapse.Proofs.O2Chain.WeakBounds

@[expose] public section

namespace CriticalCollapse.O2Chain

open MiscBGB

/-- Graph node O2-D2 (RR-63D-64C1 §3.4): convert the primed log-radius
row to a uniform lower bound and an additive difference in the two own
charts. The physical terminal ray gives the uniform exponential cap.
The positive lower comparison constant is fixed before the point. -/
theorem o2D2_iifPrimedRadius {θ L H : ℝ} (hθ : 0 < θ) (hθ1 : θ ≤ 1)
    (hL : 0 < L) (hH : 0 < H) :
    ∃ L' > 0, L' ≤ L ∧ ∃ C > 0, ∀ {ε s X d de : ℝ},
      0 < ε → ε ≤ 1 → |Elem.uEps ε| ≤ s →
      0 < X → L * X ≤ d → d ≤ H * X → 0 < de →
      |Real.log de - Real.log d| ≤ H * ε * (1 + Real.log (1 / s)) →
      L' * X ≤ de ∧ |de - d| ≤ C * ε * s ^ (-θ) * X := by
  let B := 1 + Real.log 2
  let E := Real.exp (H * B)
  have hB : 0 ≤ B := add_nonneg zero_le_one (Real.log_nonneg (by norm_num))
  have hE : 0 < E := Real.exp_pos _
  have hE1 : 1 ≤ E := (Real.one_le_exp_iff).mpr (mul_nonneg hH.le hB)
  refine ⟨L / E, div_pos hL hE, (div_le_self hL.le hE1), E * H ^ 2 * θ⁻¹, by positivity, ?_⟩
  intro ε s X d de hε hε1 hU hX hd hdu hde hLog
  have hTerm : 0 < |Elem.uEps ε| := abs_pos.mpr (Elem.uEps_neg hε).ne
  have hs := hTerm.trans_le hU
  have hd0 := (mul_pos hL hX).trans_le hd
  have hTermLog : ε * Real.log (1 / |Elem.uEps ε|) = Real.log 2 := by
    rw [Elem.abs_uEps, one_div, Real.log_inv, Real.log_rpow (by norm_num : (0 : ℝ) < 2)]
    field_simp
  have hlog := Real.log_le_log (one_div_pos.mpr hs) (one_div_le_one_div_of_le hTerm hU)
  have hcap : ε * (1 + Real.log (1 / s)) ≤ B := by
    linarith only [mul_le_mul_of_nonneg_left hlog hε.le, hTermLog, hε1]
  have hLog' : |Real.log d - Real.log de| ≤ H * ε * (1 + Real.log (1 / s)) :=
    (abs_sub_comm _ _).trans_le hLog
  obtain ⟨hInv, _⟩ := firstStrip_log_ratio_bounds hd0 hde hH.le hcap hLog'
  obtain ⟨_, hErr⟩ := firstStrip_log_ratio_bounds hde hd0 hH.le hcap hLog
  change d / de ≤ E at hInv
  change |de / d - 1| ≤ E * H * ε * (1 + Real.log (1 / s)) at hErr
  constructor
  · rw [div_mul_eq_mul_div, div_le_iff₀ hE]
    calc
      L * X ≤ d := hd
      _ ≤ E * de := (div_le_iff₀ hde).mp hInv
      _ = de * E := mul_comm _ _
  · have hquot : de - d = (de / d - 1) * d := by field_simp
    rw [hquot, abs_mul, abs_of_pos hd0]
    calc
      _ ≤ (E * H * ε * (1 + Real.log (1 / s))) * d :=
        mul_le_mul_of_nonneg_right hErr hd0.le
      _ ≤ (E * H * ε * (θ⁻¹ * s ^ (-θ))) * (H * X) :=
        mul_le_mul (mul_le_mul_of_nonneg_left (o2C2w_logLoss s θ hs hθ hθ1) (by positivity))
          hdu hd0.le (by positivity)
      _ = _ := by ring

end CriticalCollapse.O2Chain
