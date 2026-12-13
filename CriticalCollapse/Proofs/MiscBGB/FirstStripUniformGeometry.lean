module

public import CriticalCollapse.Proofs.MiscBGB.FirstStripCurveSize
public import CriticalCollapse.Proofs.MiscBGB.FirstStripWeights
public import CriticalCollapse.Proofs.MiscBGB.MonomialBounds
public import CriticalCollapse.Proofs.B0.Regions

@[expose] public section
namespace CriticalCollapse.MiscBGB
open Set Elem NCData Ri211

/-- IIF-R/IIF-GAM cutoff scale (II-F-CLOSE sections 3.1 and 5):
epsilon times the entire u logarithm is bounded uniformly before the
cone or point, directly from the source exponential cutoff. -/
theorem firstStrip_epsilon_log_scale {eps u : ℝ}
    (he : 0 < eps) (he1 : eps ≤ 1) (hu : u ≤ Elem.uEps eps) :
    eps*(1+Real.log (1/|u|)) ≤ 1+Real.log 2 := by
  have hu0 : u < 0 := hu.trans_lt (Elem.uEps_neg he)
  have hU : 0 < |u| := abs_pos.mpr hu0.ne
  have hT : 0 < |Elem.uEps eps| := abs_pos.mpr (Elem.uEps_neg he).ne
  have hTU : |Elem.uEps eps| ≤ |u| := by
    rw [abs_of_neg hu0,abs_of_neg (Elem.uEps_neg he)]
    linarith only [hu]
  have hlog := Real.log_le_log (one_div_pos.mpr hU)
    (one_div_le_one_div_of_le hT hTU)
  have hcut : eps*Real.log (1/|Elem.uEps eps|) = Real.log 2 := by
    rw [one_div,Real.log_inv,Elem.abs_uEps,Real.log_rpow (by norm_num : (0:ℝ) < 2)]
    field_simp <;> ring
  have hh := mul_le_mul_of_nonneg_left hlog he.le
  nlinarith only [hh,hcut,he1]

/-- IIF-R/IIF-GAM source width (II-F-CLOSE sections 2.1,3.2 and 5):
the actual perturbed matching curve bounds the background V width by
C U^((c^2+2)/(2n)), uniformly before epsilon and the initial cone.
The exponent perturbation is controlled at the exponential cutoff. -/
theorem firstStrip_uniform_source_width {n : ℕ} (hn : 4 ≤ n)
    {c Lambda : ℝ} (hc : c^2 = 1-1/(2*(n:ℝ))) (hLambda : Lambda < 0) :
    ∃ Z > 0, ∀ eps u v : ℝ, 0 < eps → eps ≤ 1/16 →
      u ≤ Elem.uEps eps → v < 0 → vCurveEps c Lambda eps u ≤ v →
      |B0.b0Vchart n v| ≤ Z*|u|^((c^2+2)/(2*(n:ℝ))) := by
  obtain ⟨M,hM,HM⟩ := epsilon_curve_coefficient_uniform hn hc hLambda
  have hM0 : 0 < M := by linarith only [hM]
  have hnR : (0:ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  let q := 1/(2*(n:ℝ))
  let Z := (4*M)^q
  have hq : 0 < q := by dsimp [q]; positivity
  refine ⟨Z,by dsimp [Z]; positivity,?_⟩
  intro eps u v he he16 hu hv hCurve
  have hu0 : u < 0 := hu.trans_lt (Elem.uEps_neg he)
  have hU : 0 < |u| := abs_pos.mpr hu0.ne
  have hT : 0 < |Elem.uEps eps| := abs_pos.mpr (Elem.uEps_neg he).ne
  have hTU : |Elem.uEps eps| ≤ |u| := by
    rw [abs_of_neg hu0,abs_of_neg (Elem.uEps_neg he)]
    linarith only [hu]
  have he1 : eps ≤ 1 := by linarith only [he16]
  have hc1 : c^2 ≤ 1 := by
    rw [hc]
    linarith only [show 0 ≤ 1/(2*(n:ℝ)) by positivity]
  have hce : cEps c eps ≠ 0 := by
    have hc0 : c ≠ 0 := by
      have h78 := (strip_exponent_margins hn).1
      rw [← hc] at h78
      intro h; rw [h] at h78; norm_num at h78
    exact mul_ne_zero (by linarith only [he16] : 1-eps ≠ 0) hc0
  have hExp : (cEps c eps)^2-c^2 ≤ 0 := by
    have hs : (1-eps)^2 ≤ 1 := by nlinarith only [he,he1]
    dsimp [cEps]
    nlinarith only [mul_le_mul_of_nonneg_right hs (sq_nonneg c)]
  have hpert := Real.rpow_le_rpow_of_nonpos hT hTU hExp
  rw [cutoff_exponent_ratio he] at hpert
  have htwo : (2:ℝ)^(c^2*(2-eps)) ≤ 4 := by
    have hexp : c^2*(2-eps) ≤ 2 := by
      nlinarith only [hc1,mul_nonneg (sq_nonneg c) he.le]
    exact (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2) hexp).trans_eq (by norm_num)
  have hpow : |u|^((cEps c eps)^2+2) ≤ 4*|u|^(c^2+2) := by
    calc
      _ = |u|^(c^2+2)*|u|^((cEps c eps)^2-c^2) := by
        rw [← Real.rpow_add hU]
        congr 1 <;> ring
      _ ≤ |u|^(c^2+2)*4 := mul_le_mul_of_nonneg_left (hpert.trans htwo) (by positivity)
      _ = _ := by ring
  have hvraw : |v| ≤ (4*M)*|u|^(c^2+2) := by
    rw [epsilon_curve_monomial hce] at hCurve
    rw [abs_of_neg hv]
    have hh := mul_le_mul (HM eps he.le he16).2 hpow (by positivity) hM0.le
    linarith only [hCurve,hh]
  change |-(|v|^q)| ≤ _
  rw [abs_neg,abs_of_nonneg (Real.rpow_nonneg (abs_nonneg v) q)]
  calc
    |v|^q ≤ ((4*M)*|u|^(c^2+2))^q := Real.rpow_le_rpow (abs_nonneg v) hvraw hq.le
    _ = Z*|u|^((c^2+2)/(2*(n:ℝ))) := by
      rw [Real.mul_rpow (by positivity : 0 ≤ 4*M) (by positivity : 0 ≤ |u|^(c^2+2)),
        ← Real.rpow_mul hU.le]
      dsimp only [Z,q]
      congr 2 <;> ring

end CriticalCollapse.MiscBGB
