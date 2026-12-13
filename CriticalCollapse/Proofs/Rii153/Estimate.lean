module

public import CriticalCollapse.Proofs.Rii153.Gamma
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

@[expose] public section

namespace CriticalCollapse.Rii153

open Set MeasureTheory RiiX2

/-- The leading reciprocal gamma approximation in arXiv v1 L.1439–1441. -/
noncomputable def gammaLeadingDenom (L q u v : ℝ) : ℝ :=
  (4 : ℝ) ^ (2 * q - 1 / 2) * |v| ^ q / |u| ^ q + L / (4 * (q + 2)) * |u| ^ 2

/-- Graph node P:main-proposition-region-ii#approx-gamma-a-estimate
(arXiv v1 L.1437–1441): exact integration of the unperturbed power kernel
on a negative source slice. -/
theorem gamma_power_integral {q u s : ℝ} (hq : 0 < q) (hs : s < 0) (hu : u ≤ s) :
    (∫ t in u..s, |t| ^ (q + 1)) =
      (|u| ^ (q + 2) - |s| ^ (q + 2)) / (q + 2) := by
  have he : (∫ t in u..s, |t| ^ (q + 1)) = ∫ t in u..s, (-t) ^ (q + 1) := by
    apply intervalIntegral.integral_congr
    intro t ht
    rw [uIcc_of_le hu] at ht
    change |t| ^ (q + 1) = (-t) ^ (q + 1)
    rw [abs_of_neg (ht.2.trans_lt hs)]
  rw [he, intervalIntegral.integral_comp_neg (f := fun t : ℝ => t ^ (q + 1)),
    integral_rpow (Or.inl (by linarith : -1 < q + 1)),
    abs_of_neg (hu.trans_lt hs), abs_of_neg hs]
  simp only [show q + 1 + 1 = q + 2 by ring]

/-- Graph node P:main-proposition-region-ii#approx-gamma-a-estimate
(arXiv v1 L.1437–1441): the exponential perturbation is trapped between
exp(-|u|^β/β) and one on the entire source integration interval. -/
theorem gamma_reciprocal_sandwich {L q u v : ℝ}
    (hL : 0 < L) (hq : 0 < q) (hq1 : q < 1) (hv : v < 0)
    (hu : u ≤ curveU L q v) :
    let β := 2 - regionAlpha q
    let A := (4 : ℝ) ^ (2 * q - 1 / 2) * |v| ^ q / |u| ^ q
    let D := A + L / (4 * (q + 2)) *
      (|u| ^ (q + 2) - |curveU L q v| ^ (q + 2)) / |u| ^ q
    Real.exp (-(|u| ^ β / β)) * D ≤ (gammaA L q (u,v))⁻¹ ∧
      (gammaA L q (u,v))⁻¹ ≤ D := by
  let s := curveU L q v
  let β := 2 - regionAlpha q
  let A := (4 : ℝ) ^ (2 * q - 1 / 2) * |v| ^ q / |u| ^ q
  let E := Real.exp (-(|u| ^ β / β))
  have hs : s < 0 := curveU_neg hL hv
  have hun : u < 0 := hu.trans_lt hs
  have hβ : 0 < β := sub_pos.mpr (regionAlpha_lt_two hq hq1)
  have hX : 0 < |u| := abs_pos.mpr hun.ne
  have hA : 0 < A := div_pos
    (mul_pos (Real.rpow_pos_of_pos (by norm_num) _) (Real.rpow_pos_of_pos (abs_pos.mpr hv.ne) _))
    (Real.rpow_pos_of_pos hX _)
  have hw : ∀ t ∈ Icc u s, E ≤ Real.exp ((|t| ^ β - |u| ^ β) / β) ∧
      Real.exp ((|t| ^ β - |u| ^ β) / β) ≤ 1 := by
    intro t ht
    have ht0 : t < 0 := ht.2.trans_lt hs
    have htX : |t| ≤ |u| := by rw [abs_of_neg ht0, abs_of_neg hun]; linarith [ht.1]
    have hp := Real.rpow_le_rpow (abs_nonneg t) htX hβ.le
    have hp0 := Real.rpow_nonneg (abs_nonneg t) β
    constructor
    · apply Real.exp_le_exp.mpr
      rw [← neg_div]
      exact div_le_div_of_nonneg_right (by linarith) hβ.le
    · rw [← Real.exp_zero]
      exact Real.exp_le_exp.mpr (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hp) hβ.le)
  have hc : ContinuousOn (fun t : ℝ => |t| ^ (q + 1) / |u| ^ q) (Icc u s) :=
    (((Real.continuous_rpow_const (by linarith : 0 ≤ q + 1)).comp continuous_abs).div_const _).continuousOn
  have he : ContinuousOn (fun t : ℝ => Real.exp ((|t| ^ β - |u| ^ β) / β)) (Icc u s) :=
    (((((Real.continuous_rpow_const hβ.le).comp continuous_abs).sub continuous_const).div_const _).rexp).continuousOn
  have hi := hc.intervalIntegrable_of_Icc (μ := volume) hu
  have hj := (hc.mul he).intervalIntegrable_of_Icc (μ := volume) hu
  have hlo : E * (∫ t in u..s, |t| ^ (q + 1) / |u| ^ q) ≤
      ∫ t in u..s, |t| ^ (q + 1) / |u| ^ q * Real.exp ((|t| ^ β - |u| ^ β) / β) := by
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_mono_on hu (hi.const_mul E) hj
    intro t ht
    change E * (|t| ^ (q + 1) / |u| ^ q) ≤
      |t| ^ (q + 1) / |u| ^ q * Real.exp ((|t| ^ β - |u| ^ β) / β)
    simpa only [mul_comm] using
      mul_le_mul_of_nonneg_left (hw t ht).1 (show 0 ≤ |t| ^ (q + 1) / |u| ^ q by positivity)
  have hup : (∫ t in u..s, |t| ^ (q + 1) / |u| ^ q * Real.exp ((|t| ^ β - |u| ^ β) / β)) ≤
      ∫ t in u..s, |t| ^ (q + 1) / |u| ^ q := by
    apply intervalIntegral.integral_mono_on hu hj hi
    intro t ht
    change |t| ^ (q + 1) / |u| ^ q * Real.exp ((|t| ^ β - |u| ^ β) / β) ≤
      |t| ^ (q + 1) / |u| ^ q
    simpa only [mul_one] using
      mul_le_mul_of_nonneg_left (hw t ht).2 (show 0 ≤ |t| ^ (q + 1) / |u| ^ q by positivity)
  have hI : (∫ t in u..s, |t| ^ (q + 1) / |u| ^ q) =
      (|u| ^ (q + 2) - |s| ^ (q + 2)) / (q + 2) / |u| ^ q := by
    rw [intervalIntegral.integral_div, gamma_power_integral hq hs hu]
  have hf := approxGammaAFormula hL hq hv hu
  rw [one_div, intervalIntegral.integral_symm] at hf
  rw [mul_neg, sub_neg_eq_add, ← mul_div_assoc] at hf
  change (gammaA L q (u,v))⁻¹ = A * Real.exp ((|s| ^ β - |u| ^ β) / β) +
    L / 4 * (∫ t in u..s, |t| ^ (q + 1) / |u| ^ q * Real.exp ((|t| ^ β - |u| ^ β) / β)) at hf
  dsimp only
  rw [hf,show L / (4 * (q + 2)) = L / 4 / (q + 2) by field_simp]
  have hws := hw s ⟨hu,le_rfl⟩
  have hAslo := mul_le_mul_of_nonneg_left hws.1 hA.le
  have hAsup := mul_le_mul_of_nonneg_left hws.2 hA.le
  have hLlo := mul_le_mul_of_nonneg_left hlo (show 0 ≤ L / 4 by positivity)
  have hLup := mul_le_mul_of_nonneg_left hup (show 0 ≤ L / 4 by positivity)
  rw [hI] at hLlo hLup
  constructor
  · convert (add_le_add hAslo hLlo) using 1
    dsimp [A,E,β,s]
    ring
  · convert (add_le_add hAsup hLup) using 1
    dsimp [A,E,β,s]
    ring

/-- Graph node P:main-proposition-region-ii#approx-gamma-a-estimate
(arXiv v1 L.1441): the discarded lower-endpoint power is at most
A |u|^β/(q+2). This is the source's auxiliary curve estimate, with
an explicit constant and no assumption of it as an input. -/
theorem gamma_lowerEndpoint {L q u v : ℝ} (hL : 0 < L) (hq : 0 < q)
    (hq1 : q < 1) (hv : v < 0) (hu : u ≤ curveU L q v) :
    L / (4 * (q + 2)) * |curveU L q v| ^ (q + 2) / |u| ^ q ≤
      ((4 : ℝ) ^ (2 * q - 1 / 2) * |v| ^ q / |u| ^ q) *
        |u| ^ (2 - regionAlpha q) / (q + 2) := by
  have hs := curveU_neg (q := q) hL hv
  have hun := hu.trans_lt hs
  have hm : 0 < |curveU L q v| := abs_pos.mpr hs.ne
  have hβ : 0 < 2 - regionAlpha q := sub_pos.mpr (regionAlpha_lt_two hq hq1)
  have hmX : |curveU L q v| ≤ |u| := by rw [abs_of_neg hs, abs_of_neg hun]; linarith
  have hp := Real.rpow_le_rpow hm.le hmX hβ.le
  have he : |curveU L q v| ^ (q + 2) =
      |curveU L q v| ^ (q + regionAlpha q) * |curveU L q v| ^ (2 - regionAlpha q) := by
    rw [← Real.rpow_add hm]; congr 1; ring
  have hc := curveU_coefficient hL hq hv
  rw [he]
  have hc' : L / (4 * (q + 2)) * |curveU L q v| ^ (q + regionAlpha q) =
      (4 : ℝ) ^ (2 * q - 1 / 2) * |v| ^ q / (q + 2) := by
    rw [show L / (4 * (q + 2)) = (L / 4) / (q + 2) by field_simp]
    rw [div_mul_eq_mul_div, hc]
  calc
    _ = ((4 : ℝ) ^ (2 * q - 1 / 2) * |v| ^ q / (q + 2)) *
        |curveU L q v| ^ (2 - regionAlpha q) / |u| ^ q := by rw [← mul_assoc, hc']
    _ ≤ ((4 : ℝ) ^ (2 * q - 1 / 2) * |v| ^ q / (q + 2)) *
        |u| ^ (2 - regionAlpha q) / |u| ^ q := by gcongr
    _ = _ := by ring

/-- Graph node P:main-proposition-region-ii#approx-gamma-a-estimate
(arXiv v1 L.1439–1441): a pointwise relative error bound with explicit
parameter-only coefficient. The smallness condition is on the source
coordinate alone and will be discharged by a single parameter-only cutoff. -/
theorem approxGammaAEstimate_pointwise {L q u v : ℝ}
    (hL : 0 < L) (hq : 0 < q) (hq1 : q < 1) (hv : v < 0)
    (hu : u ≤ curveU L q v)
    (hsmall : |u| ^ (2 - regionAlpha q) ≤ 2 - regionAlpha q) :
    |gammaA L q (u,v) * gammaLeadingDenom L q u v - 1| ≤
      (2 / (2 - regionAlpha q) + 3 / (q + 2)) * |u| ^ (2 - regionAlpha q) := by
  let β := 2 - regionAlpha q
  let t := |u| ^ β
  let A := (4 : ℝ) ^ (2 * q - 1 / 2) * |v| ^ q / |u| ^ q
  let R := L / (4 * (q + 2)) * |curveU L q v| ^ (q + 2) / |u| ^ q
  let B := gammaLeadingDenom L q u v
  let D := A + L / (4 * (q + 2)) *
    (|u| ^ (q + 2) - |curveU L q v| ^ (q + 2)) / |u| ^ q
  let g := gammaA L q (u,v)
  have hs := curveU_neg (q := q) hL hv
  have hun := hu.trans_lt hs
  have hX : 0 < |u| := abs_pos.mpr hun.ne
  have hβ : 0 < β := sub_pos.mpr (regionAlpha_lt_two hq hq1)
  have hq2 : 0 < q + 2 := by linarith
  have ht : 0 ≤ t := Real.rpow_nonneg hX.le _
  have hg : 0 < g := riiGa_pos hL hq hv hu
  have hV : 0 < |v| := abs_pos.mpr hv.ne
  have hA : 0 < A := by dsimp [A]; positivity
  have hR : 0 ≤ R := by dsimp [R]; positivity
  have hpow : |u| ^ (q + 2) / |u| ^ q = |u| ^ 2 := by
    rw [show q + 2 = q + (2 : ℝ) by ring, Real.rpow_add hX, mul_div_cancel_left₀ _
      (Real.rpow_pos_of_pos hX q).ne', Real.rpow_two]
  have hDB : B = D + R := by
    have he : D + R = A + L / (4 * (q + 2)) * (|u| ^ (q + 2) / |u| ^ q) := by
      dsimp [D, R]; ring
    rw [he, hpow]
    rfl
  have hDA : A ≤ D := by
    have hmX : |curveU L q v| ≤ |u| := by rw [abs_of_neg hs, abs_of_neg hun]; linarith
    have hp := Real.rpow_le_rpow (abs_nonneg _) hmX hq2.le
    dsimp [D]
    exact le_add_of_nonneg_right (by positivity)
  have hD : 0 < D := hA.trans_le hDA
  have htail : R ≤ D * t / (q + 2) := by
    exact (gamma_lowerEndpoint hL hq hq1 hv hu).trans
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hDA ht) hq2.le)
  have hBD : B ≤ D * (1 + t / (q + 2)) := by
    rw [hDB]
    calc
      D + R ≤ D + D * t / (q + 2) := add_le_add le_rfl htail
      _ = _ := by ring
  obtain ⟨hlo,hup⟩ := gamma_reciprocal_sandwich hL hq hq1 hv hu
  change Real.exp (-(t / β)) * D ≤ g⁻¹ at hlo
  change g⁻¹ ≤ D at hup
  have hgg : g * g⁻¹ = 1 := mul_inv_cancel₀ hg.ne'
  have hlow : 1 ≤ g * B := by
    have h := mul_le_mul_of_nonneg_left (hup.trans (show D ≤ B by rw [hDB]; exact le_add_of_nonneg_right hR)) hg.le
    rwa [hgg] at h
  have hexp : Real.exp (t / β) ≤ 1 + 2 * (t / β) := by
    have hd0 : 0 ≤ t / β := div_nonneg ht hβ.le
    have hd1 : t / β ≤ 1 := (div_le_one hβ).2 hsmall
    have he := Real.abs_exp_sub_one_le (x := t / β) (by rwa [abs_of_nonneg hd0])
    rw [abs_of_nonneg hd0] at he
    have := le_abs_self (Real.exp (t / β) - 1)
    linarith
  have hgD : g * D ≤ Real.exp (t / β) := by
    have h := mul_le_mul_of_nonneg_left hlo hg.le
    rw [hgg] at h
    have h' := mul_le_mul_of_nonneg_left h (Real.exp_pos (t / β)).le
    have he : Real.exp (t / β) * Real.exp (-(t / β)) = 1 := by
      rw [← Real.exp_add]; simp
    calc
      g * D = Real.exp (t / β) * (g * (Real.exp (-(t / β)) * D)) := by linear_combination -(g * D) * he
      _ ≤ _ := by simpa using h'
  have hupp : g * B ≤ (1 + 2 * (t / β)) * (1 + t / (q + 2)) := by
    calc
      g * B ≤ g * (D * (1 + t / (q + 2))) := mul_le_mul_of_nonneg_left hBD hg.le
      _ = (g * D) * (1 + t / (q + 2)) := by ring
      _ ≤ (1 + 2 * (t / β)) * (1 + t / (q + 2)) :=
        mul_le_mul_of_nonneg_right (hgD.trans hexp) (by positivity)
  have hd1 : t / β ≤ 1 := (div_le_one hβ).2 hsmall
  have hcross := mul_le_mul_of_nonneg_right hd1 (show 0 ≤ t / (q + 2) by positivity)
  change |g * B - 1| ≤ (2 / β + 3 / (q + 2)) * t
  rw [abs_of_nonneg (by linarith)]
  simp only [div_eq_mul_inv] at hupp hcross ⊢
  nlinarith

/-- Graph node P:main-proposition-region-ii#approx-gamma-a-estimate
(arXiv v1 L.1437–1441): a single cutoff and relative-error constant are
chosen for n and |Lambda| before c or any source point. This is the
literal multiplicative O(|u|^(2-alpha)) statement, for either sign of c. -/
theorem approxGammaAEstimate (n : ℕ) (hn : 4 ≤ n) (L : ℝ) (hL : 0 < L) :
    ∃ U > 0, ∃ C > 0, ∀ c : ℝ, c ^ 2 = (2 * (n : ℝ) - 1) / (2 * (n : ℝ)) →
      ∀ u v : ℝ, -U ≤ u → v < 0 → u ≤ curveU L (c ^ 2) v →
      ∃ e : ℝ, |e| ≤ C * |u| ^ (2 - regionAlpha (c ^ 2)) ∧
        gammaA L (c ^ 2) (u,v) =
          ((4 : ℝ) ^ (2 * c ^ 2 - 1 / 2) * |v| ^ (c ^ 2) * |u| ^ (-(c ^ 2)) +
            L / (4 * (c ^ 2 + 2)) * |u| ^ 2)⁻¹ * (1 + e) := by
  let q : ℝ := (2 * (n : ℝ) - 1) / (2 * (n : ℝ))
  have hnR : (4 : ℝ) ≤ n := by exact_mod_cast hn
  have hq : 0 < q := by dsimp [q]; exact div_pos (by linarith) (by linarith)
  have hq1 : q < 1 := by dsimp [q]; exact (div_lt_one (by linarith)).2 (by linarith)
  let β := 2 - regionAlpha q
  have hβ : 0 < β := sub_pos.mpr (regionAlpha_lt_two hq hq1)
  let U := β ^ (1 / β)
  let C := 2 / β + 3 / (q + 2)
  have hU : 0 < U := Real.rpow_pos_of_pos hβ _
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨U,hU,C,hC,fun c hc u v hu0 hv hu => ?_⟩
  have hun : u < 0 := hu.trans_lt (curveU_neg (q := c ^ 2) hL hv)
  have hX : 0 < |u| := abs_pos.mpr hun.ne
  have hXu : |u| ≤ U := by rw [abs_of_neg hun]; linarith
  have hUp : U ^ β = β := by
    dsimp [U]; rw [one_div,Real.rpow_inv_rpow hβ.le hβ.ne']
  have hsmall : |u| ^ β ≤ β := (Real.rpow_le_rpow hX.le hXu hβ.le).trans_eq hUp
  have hp := approxGammaAEstimate_pointwise hL hq hq1 hv (show u ≤ curveU L q v by simpa [hc] using hu) hsmall
  let B := gammaLeadingDenom L q u v
  have hV : 0 < |v| := abs_pos.mpr hv.ne
  have hB : 0 < B := by dsimp [B,gammaLeadingDenom]; positivity
  refine ⟨gammaA L q (u,v) * B - 1, ?_, ?_⟩
  · simpa only [hc] using hp
  · have he : ((4 : ℝ) ^ (2 * c ^ 2 - 1 / 2) * |v| ^ (c ^ 2) * |u| ^ (-(c ^ 2)) +
        L / (4 * (c ^ 2 + 2)) * |u| ^ 2) = B := by
      dsimp [B,gammaLeadingDenom]
      rw [hc,Real.rpow_neg (abs_nonneg u)]
      ring
    rw [he,hc]
    field_simp
    ring

end CriticalCollapse.Rii153
