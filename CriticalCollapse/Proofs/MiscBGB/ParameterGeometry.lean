module

public import CriticalCollapse.Proofs.MiscBGB.Background
public import CriticalCollapse.Proofs.NCData.Regions
public import CriticalCollapse.Proofs.Elem.BN01

@[expose] public section

namespace CriticalCollapse.MiscBGB

open Set NCData Ri211 Riabc272

/-- U9-BG parameter geometry (RR-63A-CLOSE section 7): both the
original and enlarged coefficients lie in the compact parameter box, at
c_epsilon and every shift between z_epsilon and z_epsilon-1. -/
theorem u9Bg_parameters {n : ℕ} (hn : 4 ≤ n) {c Lambda eps shift : ℝ}
    (hc : c ^ 2 = 1 - 1 / (2 * (n : ℝ))) (he0 : 0 ≤ eps) (he1 : eps ≤ 1 / 16)
    (hs0 : 0 ≤ shift) (hs1 : shift ≤ 1) :
    ((cEps c eps) ^ 2,
      (4 : ℝ) ^ (zEps c eps - shift) * |Lambda| ^ (1 / (cEps c eps) ^ 2)) ∈
      campaignParameters n Lambda := by
  have hnR : (4 : ℝ) ≤ n := by exact_mod_cast hn
  have hc78 : (7 / 8 : ℝ) ≤ c ^ 2 := by
    rw [hc]
    have hden : 1 / (2 * (n : ℝ)) ≤ 1 / 8 := by
      rw [one_div_le_one_div (by positivity) (by norm_num)]
      linarith
    linarith
  have h1eps0 : (15 / 16 : ℝ) ≤ 1 - eps := by linarith
  have h1eps1 : 1 - eps ≤ 1 := by linarith
  have hsq_low : (3 / 4 : ℝ) ≤ (cEps c eps) ^ 2 := by
    unfold cEps
    rw [mul_pow]
    have h225 : (225 / 256 : ℝ) ≤ (1 - eps) ^ 2 := by nlinarith only [h1eps0]
    nlinarith only [h225, hc78]
  have hsq_hi : (cEps c eps) ^ 2 ≤ 1 - 1 / (2 * (n : ℝ)) := by
    unfold cEps
    rw [mul_pow, ← hc]
    have h1sq : (1 - eps) ^ 2 ≤ 1 := by nlinarith only [h1eps0, h1eps1]
    nlinarith only [h1sq, hc78]
  have hz_low : -3 ≤ zEps c eps := by
    unfold zEps
    have hinv : 1 / (2 * (cEps c eps) ^ 2) ≤ 2 / 3 := by
      rw [div_le_iff₀ (by positivity)]
      linarith only [hsq_low]
    linarith only [hinv]
  have hz_hi : zEps c eps ≤ -2 := by
    unfold zEps
    have hpos : 0 ≤ 1 / (2 * (cEps c eps) ^ 2) := by positivity
    linarith only [hpos]
  exact ⟨((cEps c eps) ^ 2, zEps c eps - shift),
    ⟨⟨hsq_low, hsq_hi⟩, ⟨by linarith only [hz_low, hs1], by linarith only [hz_hi, hs0]⟩⟩, rfl⟩

/-- U9-BG coefficient threshold (RR-P4 and RR-63A-CLOSE section 7):
there is a positive epsilon_P4, independent of u_in, on which the actual
epsilon curve coefficient is at least a quarter of its background value.
This qualitative source threshold is proved by continuity. -/
theorem u9Bg_coefficient_threshold {c Lambda : ℝ} (hc : c ≠ 0) (hLambda : Lambda < 0) :
    ∃ epsP4 > 0, epsP4 ≤ 1 / 16 ∧ ∀ eps : ℝ, 0 ≤ eps → eps ≤ epsP4 →
      ((4 : ℝ) ^ zC c * |Lambda| ^ (1 / c ^ 2)) / 4 ≤ curveCoeffEps c Lambda eps := by
  let K := (4 : ℝ) ^ zC c * |Lambda| ^ (1 / c ^ 2)
  have hK : 0 < K := mul_pos (Real.rpow_pos_of_pos (by norm_num) _)
    (Real.rpow_pos_of_pos (abs_pos.mpr hLambda.ne) _)
  have hce : ContinuousAt (fun e : ℝ => cEps c e) 0 := by unfold cEps; fun_prop
  have hce0 : cEps c 0 ≠ 0 := by simpa [cEps] using hc
  have hinv : ContinuousAt (fun e : ℝ => 1 / (cEps c e) ^ 2) 0 :=
    continuousAt_const.div (hce.pow 2) (pow_ne_zero _ hce0)
  have hz : ContinuousAt (fun e : ℝ => zEps c e) 0 := by
    unfold zEps
    exact continuousAt_const.sub (continuousAt_const.div
      (continuousAt_const.mul (hce.pow 2)) (mul_ne_zero (by norm_num) (pow_ne_zero _ hce0)))
  have hcont : ContinuousAt (fun e : ℝ => curveCoeffEps c Lambda e) 0 := by
    unfold curveCoeffEps
    exact (continuousAt_const.rpow hz (Or.inl (by norm_num))).mul
      (continuousAt_const.rpow hinv (Or.inl (abs_pos.mpr hLambda.ne).ne'))
  have hzero : curveCoeffEps c Lambda 0 = K := by simp [curveCoeffEps, cEps, zEps, zC, K]
  obtain ⟨d, hd, hdelta⟩ := Metric.continuousAt_iff.mp hcont (K / 2) (half_pos hK)
  refine ⟨min (d / 2) (1 / 16), lt_min (half_pos hd) (by norm_num), min_le_right _ _, ?_⟩
  intro eps he0 he1
  have heD : dist eps 0 < d := by rw [Real.dist_eq, sub_zero, abs_of_nonneg he0]; linarith [he1.trans (min_le_left _ _)]
  have hh := hdelta heD
  rw [Real.dist_eq, hzero] at hh
  have hlo := (abs_lt.mp hh).1
  change K / 4 ≤ curveCoeffEps c Lambda eps
  linarith

/-- U9-BG enlarged-region geometry (RR-63A-CLOSE L273–284):
the actual epsilon Region I lies in the background enlarged region,
under the explicit epsilon_P4 cutoff. No RR-P fragment is assumed. -/
theorem u9Bg_epsilon_inclusion {n : ℕ} (hn : 4 ≤ n) {c Lambda : ℝ}
    (hc : c ^ 2 = 1 - 1 / (2 * (n : ℝ))) (hLambda : Lambda < 0) :
    ∃ epsP4 > 0, epsP4 ≤ 1 / 16 ∧ ∀ eps uIn : ℝ,
      0 < eps → eps ≤ epsP4 → |uIn| ≤ 1 →
      regionIEps uIn (Elem.uEps eps) c Lambda eps ⊆
        regionK (c ^ 2) ((4 : ℝ) ^ (zC c - 1) * |Lambda| ^ (1 / c ^ 2)) uIn := by
  have hpar0 := u9Bg_parameters hn (Lambda := Lambda) hc (eps := 0) (by norm_num) (by norm_num)
    (shift := 0) (by norm_num) (by norm_num)
  have hcpos : 0 < c ^ 2 := by
    have hp := (riaBc_campaign_compact (by omega : 2 ≤ n) hLambda).2 hpar0
    simpa only [cEps, sub_zero, one_mul] using lt_of_lt_of_le (by norm_num : (0 : ℝ) < 3 / 4) hp.1
  have hcne : c ≠ 0 := by intro hz; simp [hz] at hcpos
  obtain ⟨epsP4, heP, heP1, hcoeff⟩ := u9Bg_coefficient_threshold hcne hLambda
  refine ⟨epsP4, heP, heP1, ?_⟩
  intro eps uIn he0 he1 huIn p hp
  have hpar := u9Bg_parameters hn (Lambda := Lambda) hc he0.le (he1.trans heP1)
    (shift := 0) (by norm_num) (by norm_num)
  have hcepos : 0 < (cEps c eps) ^ 2 :=
    lt_of_lt_of_le (by norm_num) ((riaBc_campaign_compact (by omega : 2 ≤ n) hLambda).2 hpar).1
  have hratio : alphaEps c eps / (cEps c eps) ^ 2 = (cEps c eps) ^ 2 + 1 := by
    unfold alphaEps
    exact mul_div_cancel_left₀ _ hcepos.ne'
  have hcurve : vCurveEps c Lambda eps p.1 =
      -(curveCoeffEps c Lambda eps * |p.1| ^ ((cEps c eps) ^ 2 + 2)) := by
    unfold vCurveEps curveCoeffEps
    rw [hratio]
    congr 2
    ring
  have hu0 : p.1 < 0 := hp.2.1.trans_lt (Elem.uEps_neg he0)
  have hUp : 0 < |p.1| := abs_pos.mpr hu0.ne
  have hU1 : |p.1| ≤ 1 := by
    rw [abs_of_neg hu0]
    have hin : uIn < 0 := hp.1.trans_lt hu0
    rw [abs_of_neg hin] at huIn
    linarith only [hp.1, huIn]
  have hec : (cEps c eps) ^ 2 ≤ c ^ 2 := by
    have heps : eps ≤ 1 := (he1.trans heP1).trans (by norm_num)
    dsimp [cEps]
    rw [mul_pow]
    have hh : (1 - eps) ^ 2 ≤ 1 := by nlinarith only [he0, heps]
    nlinarith only [hh, sq_nonneg c]
  have hpow := Real.rpow_le_rpow_of_exponent_ge hUp hU1 (by linarith only [hec] : (cEps c eps) ^ 2 + 2 ≤ c ^ 2 + 2)
  have hLp : 0 < |Lambda| := abs_pos.mpr hLambda.ne
  have hKp : 0 < (4 : ℝ) ^ zC c * |Lambda| ^ (1 / c ^ 2) / 4 := by positivity
  have hweight := mul_le_mul (hcoeff eps he0.le he1) hpow
    (by positivity) ((hKp.le.trans (hcoeff eps he0.le he1)))
  have hKform : (4 : ℝ) ^ (zC c - 1) * |Lambda| ^ (1 / c ^ 2) =
      ((4 : ℝ) ^ zC c * |Lambda| ^ (1 / c ^ 2)) / 4 := by
    rw [Real.rpow_sub (by norm_num : (0 : ℝ) < 4), Real.rpow_one]
    ring
  refine ⟨hp.1, hu0, hp.2.2.1, ?_⟩
  have hv := hp.2.2.2
  rw [hcurve] at hv
  rw [hKform]
  linarith only [hv, hweight]

end CriticalCollapse.MiscBGB
