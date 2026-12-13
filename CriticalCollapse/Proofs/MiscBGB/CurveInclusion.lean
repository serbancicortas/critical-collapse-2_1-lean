module

public import CriticalCollapse.Proofs.MiscBGB.ParameterRestriction

@[expose] public section

namespace CriticalCollapse.MiscBGB

open Set NCData Ri211 Riabc272

/-- BG-STRIP / U9-BG source curve geometry (BG-CEPS Step 0(a),
RR-63A-CLOSE section 7): one cone threshold and one epsilon_P4 cutoff
put every admissible C_epsilon point in the enlarged background Region I.
Both thresholds precede u_in and epsilon. The diagonal condition is proved
from the compact parameter box rather than assumed as a seam adapter. -/
theorem bgStrip_curve_inclusion {n : ℕ} (hn : 4 ≤ n) {c Lambda : ℝ}
    (hc : c ^ 2 = 1 - 1 / (2 * (n : ℝ))) (hLambda : Lambda < 0) :
    ∃ U > 0, U ≤ 1 ∧ ∃ epsP4 > 0, epsP4 ≤ 1 / 16 ∧
      ∀ eps uIn u : ℝ, 0 < eps → eps ≤ epsP4 → |uIn| ≤ U →
        u ∈ Icc uIn (Elem.uEps eps) →
        (u, vCurveEps c Lambda eps u) ∈
          regionK (c ^ 2) ((4 : ℝ) ^ (zC c - 1) * |Lambda| ^ (1 / c ^ 2)) uIn := by
  obtain ⟨epsP4, hepsP4, heps16, hinc⟩ := u9Bg_epsilon_inclusion hn hc hLambda
  have hcompact := (riaBc_campaign_compact (by omega : 2 ≤ n) hLambda).1
  have hnonempty : (campaignParameters n Lambda).Nonempty := by
    exact ⟨_, u9Bg_parameters hn (Lambda := Lambda) hc (eps := 0) (by norm_num)
      (by norm_num) (shift := 0) (by norm_num) (by norm_num)⟩
  obtain ⟨pm, hpm, hmax⟩ := hcompact.exists_isMaxOn hnonempty continuousOn_snd
  let M := max 1 pm.2
  have hM : 1 ≤ M := le_max_left _ _
  have hM0 : 0 < M := by linarith
  let U := min 1 (2 * M)⁻¹
  have hU : 0 < U := lt_min (by norm_num) (by positivity)
  refine ⟨U, hU, min_le_left _ _, epsP4, hepsP4, heps16, ?_⟩
  intro eps uIn u he0 he1 huIn hu
  have hpar := u9Bg_parameters hn (Lambda := Lambda) hc he0.le (he1.trans heps16)
    (shift := 0) (by norm_num) (by norm_num)
  have hKbound : curveCoeffEps c Lambda eps ≤ M := by
    have hh := hmax hpar
    change (4 : ℝ) ^ (zEps c eps - 0) * |Lambda| ^ (1 / (cEps c eps) ^ 2) ≤ pm.2 at hh
    simp only [sub_zero] at hh
    change curveCoeffEps c Lambda eps ≤ pm.2 at hh
    have hKpm : curveCoeffEps c Lambda eps ≤ pm.2 := hh
    exact hKpm.trans (le_max_right _ _)
  have hKpos : 0 < curveCoeffEps c Lambda eps := by
    have hLp : 0 < |Lambda| := abs_pos.mpr hLambda.ne
    unfold curveCoeffEps
    exact mul_pos (Real.rpow_pos_of_pos (by norm_num) _) (Real.rpow_pos_of_pos hLp _)
  have hu0 : u < 0 := hu.2.trans_lt (Elem.uEps_neg he0)
  have hin0 : uIn < 0 := hu.1.trans_lt hu0
  have hUp : 0 < |u| := abs_pos.mpr hu0.ne
  have huAbs : |u| ≤ U := by
    rw [abs_of_neg hu0]
    rw [abs_of_neg hin0] at huIn
    linarith only [huIn, hu.1]
  have hu1 : |u| ≤ 1 := huAbs.trans (min_le_left _ _)
  have hp : |u| ^ ((cEps c eps) ^ 2 + 1) ≤ |u| := by
    simpa only [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_ge hUp hu1 (by nlinarith only [sq_nonneg (cEps c eps)] : (1 : ℝ) ≤ (cEps c eps) ^ 2 + 1)
  have hsmall : curveCoeffEps c Lambda eps * |u| ^ ((cEps c eps) ^ 2 + 1) ≤ 1 := by
    have hm : M * (2 * M)⁻¹ = (1 / 2 : ℝ) := by field_simp
    calc
      _ ≤ M * |u| := mul_le_mul hKbound hp (by positivity) hM0.le
      _ ≤ M * (2 * M)⁻¹ := mul_le_mul_of_nonneg_left (huAbs.trans (min_le_right _ _)) hM0.le
      _ ≤ 1 := by rw [hm]; norm_num
  have hcepos : 0 < (cEps c eps) ^ 2 :=
    lt_of_lt_of_le (by norm_num) ((riaBc_campaign_compact (by omega : 2 ≤ n) hLambda).2 hpar).1
  have hratio : alphaEps c eps / (cEps c eps) ^ 2 = (cEps c eps) ^ 2 + 1 := by
    unfold alphaEps
    exact mul_div_cancel_left₀ _ hcepos.ne'
  have hcurve : vCurveEps c Lambda eps u =
      -(curveCoeffEps c Lambda eps * |u| ^ ((cEps c eps) ^ 2 + 2)) := by
    unfold vCurveEps curveCoeffEps
    rw [hratio, show 1 + ((cEps c eps) ^ 2 + 1) = (cEps c eps) ^ 2 + 2 by ring]
    ring
  have hdiag : u ≤ vCurveEps c Lambda eps u := by
    rw [hcurve, show (cEps c eps) ^ 2 + 2 = ((cEps c eps) ^ 2 + 1) + 1 by ring,
      Real.rpow_add hUp, Real.rpow_one]
    have hh := mul_le_mul_of_nonneg_right hsmall hUp.le
    rw [abs_of_neg hu0] at hh ⊢
    nlinarith only [hh]
  apply hinc eps uIn he0 he1 (huIn.trans (min_le_left _ _))
  exact ⟨hu.1, hu.2, hdiag, le_rfl⟩

end CriticalCollapse.MiscBGB
