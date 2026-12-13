module

public import CriticalCollapse.Proofs.MiscBGB.FirstStripUniformGeometry
public import CriticalCollapse.Proofs.MiscBGB.CommonBackgroundChart

@[expose] public section
namespace CriticalCollapse.MiscBGB
open Set B0 NCData Ri211

/-- IIF-R source boundary logarithm (II-F-CLOSE sections 3.1–3.2):
the actual matching-curve coefficient has a uniform positive lower
bound, which controls the outgoing logarithm by the incoming logarithm. -/
theorem firstStrip_boundary_log {n : ℕ} (hn : 4 ≤ n)
    {c Lambda : ℝ} (hc : c ^ 2 = 1 - 1 / (2 * (n : ℝ))) (hLambda : Lambda < 0) :
    ∃ E > 0, E ≤ 1 / 16 ∧ ∃ H > 0, ∀ eps u : ℝ,
      0 ≤ eps → eps ≤ E → u < 0 → |u| ≤ 1 →
      -Real.log |B0.b0Vchart n (vCurveEps c Lambda eps u)| ≤
        H - 1 + (3 / (2 * (n : ℝ))) * Real.log (1 / |u|) ∧
      1 - Real.log |B0.b0Vchart n (vCurveEps c Lambda eps u)| ≤
        H * (1 + Real.log (1 / |u|)) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hc0 : c ≠ 0 := by
    have hh := (strip_exponent_margins hn).1
    rw [← hc] at hh
    intro h
    rw [h] at hh
    norm_num at hh
  have hc1 : c ^ 2 ≤ 1 := by
    rw [hc]
    linarith only [show 0 ≤ 1 / (2 * (n : ℝ)) by positivity]
  obtain ⟨E,hE,hE16,HE⟩ := u9Bg_coefficient_threshold hc0 hLambda
  let K := ((4 : ℝ) ^ zC c * |Lambda| ^ (1 / c ^ 2)) / 4
  let q := 1 / (2 * (n : ℝ))
  let H := 1 + q * |Real.log K| + 3 * q
  have hK : 0 < K := div_pos (mul_pos
    (Real.rpow_pos_of_pos (by norm_num) _) (Real.rpow_pos_of_pos (abs_pos.mpr hLambda.ne) _))
    (by norm_num)
  have hq : 0 < q := by dsimp [q]; positivity
  refine ⟨E,hE,hE16,H,by dsimp [H]; positivity,?_⟩
  intro eps u he heE hu hu1
  have he16 := heE.trans hE16
  have hce : cEps c eps ≠ 0 :=
    mul_ne_zero (by linarith only [he16]) hc0
  have hce1 : (cEps c eps) ^ 2 ≤ 1 := by
    have hsq : (1 - eps) ^ 2 ≤ 1 := by nlinarith only [he,he16]
    unfold cEps
    rw [mul_pow]
    exact (mul_le_mul_of_nonneg_right hsq (sq_nonneg c)).trans (by simpa using hc1)
  have hU := abs_pos.mpr hu.ne
  have hv := vCurveEps_neg c Lambda eps u hLambda hce hu
  have hraw : K * |u| ^ (3 : ℝ) ≤ |vCurveEps c Lambda eps u| := by
    rw [abs_of_neg hv,epsilon_curve_monomial hce,neg_neg]
    apply mul_le_mul (HE eps he heE) _ (by positivity) (hK.le.trans (HE eps he heE))
    exact Real.rpow_le_rpow_of_exponent_ge hU hu1 (by linarith only [hce1])
  have hlog := Real.log_le_log (mul_pos hK (Real.rpow_pos_of_pos hU _)) hraw
  rw [Real.log_mul hK.ne' (Real.rpow_pos_of_pos hU _).ne',Real.log_rpow hU] at hlog
  have hchart : Real.log |B0.b0Vchart n (vCurveEps c Lambda eps u)| =
      q * Real.log |vCurveEps c Lambda eps u| := by
    change Real.log |-(|vCurveEps c Lambda eps u| ^ q)| = _
    rw [abs_neg,abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _),
      Real.log_rpow (abs_pos.mpr hv.ne)]
  have hloginv : Real.log (1 / |u|) = -Real.log |u| := by
    rw [one_div,Real.log_inv]
  have hlog0 : 0 ≤ Real.log (1 / |u|) := by
    rw [hloginv]
    exact neg_nonneg.mpr (Real.log_nonpos hU.le hu1)
  have hslope : 3 / (2 * (n : ℝ)) = 3 * q := by dsimp [q]; ring
  have hconst : -q * Real.log K ≤ q * |Real.log K| := by
    simpa only [mul_neg,neg_mul] using
      mul_le_mul_of_nonneg_left (neg_le_abs (Real.log K)) hq.le
  have hbound : -Real.log |B0.b0Vchart n (vCurveEps c Lambda eps u)| ≤
      q * |Real.log K| + 3 * q * Real.log (1 / |u|) := by
    rw [hchart,hloginv]
    nlinarith only [mul_le_mul_of_nonneg_left hlog hq.le,hconst]
  rw [hslope]
  constructor
  · dsimp only [H]
    linarith only [hbound,hq]
  · have hH : 3 * q ≤ H := by
      dsimp [H]
      linarith only [mul_nonneg hq.le (abs_nonneg (Real.log K))]
    have hm := mul_le_mul_of_nonneg_right hH hlog0
    dsimp only [H] at hm ⊢
    nlinarith only [hbound,hm,hq]

/-- IIF-R uniform outgoing logarithmic window (II-F-CLOSE E1 and K2″):
every point below the terminal outgoing seam has a uniform bound on
epsilon times the sum of the two logarithms entering the common-chart
multiplier. The positive matching-curve coefficient fixes the bound. -/
theorem firstStrip_epsilon_two_log_scale {n : ℕ} (hn : 4 ≤ n)
    {c Lambda : ℝ} (hc : c ^ 2 = 1 - 1 / (2 * (n : ℝ))) (hLambda : Lambda < 0) :
    ∃ E > 0, E ≤ 1 / 16 ∧ ∃ L > 0, ∀ eps u v : ℝ,
      0 < eps → eps ≤ E → u ≤ Elem.uEps eps →
      v ≤ vCurveEps c Lambda eps (Elem.uEps eps) →
      eps * (1 + Real.log (1 / |u|) - Real.log |B0.b0Vchart n v|) ≤ L := by
  obtain ⟨E,hE,hE16,H,hH,HH⟩ := firstStrip_boundary_log hn hc hLambda
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hA : 0 < 3 / (2 * (n : ℝ)) := by positivity
  have hlog2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  let L := 1 + Real.log 2 + H + (3 / (2 * (n : ℝ))) * Real.log 2
  refine ⟨E,hE,hE16,L,by dsimp [L]; positivity,?_⟩
  intro eps u v he heE hu hv
  have he1 : eps ≤ 1 := by linarith only [heE.trans hE16]
  have hT := Elem.uEps_neg he
  have hT1 : |Elem.uEps eps| ≤ 1 := by
    rw [Elem.abs_uEps]
    exact Real.rpow_le_one_of_one_le_of_nonpos (by norm_num)
      (neg_nonpos.mpr (one_div_nonneg.mpr he.le))
  have hc0 : c ≠ 0 := by
    have hh := (strip_exponent_margins hn).1
    rw [← hc] at hh
    intro h
    rw [h] at hh
    norm_num at hh
  have hce : cEps c eps ≠ 0 :=
    mul_ne_zero (by have := heE.trans hE16; linarith) hc0
  have hb := vCurveEps_neg c Lambda eps (Elem.uEps eps) hLambda hce hT
  have hv0 := hv.trans_lt hb
  have hmono := (background_power_chart 2 hn).strictMonoOn.monotoneOn hv0 hb hv
  have hmass : |B0.b0Vchart n (vCurveEps c Lambda eps (Elem.uEps eps))| ≤
      |B0.b0Vchart n v| := by
    rw [abs_of_neg (B0.b0Vchart_neg hb),abs_of_neg (B0.b0Vchart_neg hv0)]
    exact neg_le_neg hmono
  have hlog := Real.log_le_log (abs_pos.mpr (B0.b0Vchart_neg (n := n) hb).ne) hmass
  have hcut : eps * Real.log (1 / |Elem.uEps eps|) = Real.log 2 := by
    rw [one_div,Real.log_inv,Elem.abs_uEps,Real.log_rpow (by norm_num : (0 : ℝ) < 2)]
    field_simp
  have hbound := (HH eps (Elem.uEps eps) he.le heE hT hT1).1
  have hout := mul_le_mul_of_nonneg_left (le_trans (neg_le_neg hlog) hbound) he.le
  have hin := firstStrip_epsilon_log_scale he he1 hu
  have hHcut := mul_le_mul_of_nonneg_right he1 hH.le
  dsimp only [L]
  nlinarith only [hout,hin,hcut,hHcut,he.le,
    congrArg (fun y : ℝ => (3 / (2 * (n : ℝ))) * y) hcut]

end CriticalCollapse.MiscBGB
