module

public import CriticalCollapse.Proofs.BpChainB.Region
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
public import Mathlib.Analysis.SpecialFunctions.Exp

@[expose] public section
namespace CriticalCollapse.BpChainC.General
open Set Filter Topology

/--: the explicit positive p-th root defining
v_sharp for the source integer p >= 2. The functions b and g are the background
cone integral and renormalized lapse. -/
noncomputable def curveHeight (p : ℕ) (lam : ℝ) (b g : ℝ → ℝ) (u : ℝ) : ℝ :=
  (Real.exp (-b u) * |u| ^ (1 / 2 - 1 / (10 * p) : ℝ) * Real.sqrt (g u) / |lam|) ^ (1 / p : ℝ)

/-- BP-CURVE, defining identity and strict positivity (L.733-736). -/
theorem curveHeight_identity {p : ℕ} (hp : 2 ≤ p) {lam u : ℝ} {b g : ℝ → ℝ}
    (hlam : lam ≠ 0) (hu : u < 0) (hg : 0 < g u) :
    0 < curveHeight p lam b g u ∧
      |lam| * curveHeight p lam b g u ^ p =
        Real.exp (-b u) * |u| ^ (1 / 2 - 1 / (10 * p) : ℝ) * Real.sqrt (g u) := by
  have hpR : (2 : ℝ) ≤ p := by exact_mod_cast hp
  have hp0 : (0 : ℝ) < p := by linarith
  have hpne : (p : ℝ) ≠ 0 := hp0.ne'
  have ha0 : (0 : ℝ) < 1 / 2 - 1 / (10 * p) := by
    have hden : (0 : ℝ) < 10 * p := by positivity
    apply sub_pos.mpr
    apply (div_lt_iff₀ hden).mpr
    linarith
  have hx : 0 < Real.exp (-b u) * |u| ^ (1 / 2 - 1 / (10 * p) : ℝ) * Real.sqrt (g u) / |lam| :=
    div_pos (mul_pos (mul_pos (Real.exp_pos _) (Real.rpow_pos_of_pos (abs_pos.mpr hu.ne) _))
      (Real.sqrt_pos.mpr hg)) (abs_pos.mpr hlam)
  refine ⟨Real.rpow_pos_of_pos hx _, ?_⟩
  unfold curveHeight
  rw [← Real.rpow_mul_natCast hx.le]
  rw [show (1 / p : ℝ) * (p : ℕ) = 1 by field_simp, Real.rpow_one]
  field_simp

/-- BP-CURVE, continuity (L.736): all powers are taken on the positive side. -/
theorem curveHeight_continuousOn {p : ℕ} (hp : 2 ≤ p) {lam u0 : ℝ} {b g : ℝ → ℝ}
    (hlam : lam ≠ 0) (hb : ContinuousOn b (Ico u0 0))
    (hg : ContinuousOn g (Ico u0 0)) :
    ContinuousOn (curveHeight p lam b g) (Ico u0 0) := by
  have hpR : (2 : ℝ) ≤ p := by exact_mod_cast hp
  have hp0 : (0 : ℝ) < p := by linarith
  have hpne : (p : ℝ) ≠ 0 := hp0.ne'
  have ha0 : (0 : ℝ) < 1 / 2 - 1 / (10 * p) := by
    have hden : (0 : ℝ) < 10 * p := by positivity
    apply sub_pos.mpr
    apply (div_lt_iff₀ hden).mpr
    linarith
  unfold curveHeight
  apply ContinuousOn.rpow_const _ (fun _ _ => Or.inr (by positivity))
  exact ((((Real.continuous_exp.comp_continuousOn hb.neg).mul (continuous_abs.continuousOn.rpow_const
    (fun _ _ => Or.inr (by positivity)))).mul hg.sqrt).div_const _)

/-- BP-CURVE size estimate (L.740): the cone lapse bound and exponential
decay give a fixed positive power of |u|, uniformly along the incoming cone. -/
theorem curveHeight_bound {p : ℕ} (hp : 2 ≤ p) {lam u u0 A : ℝ} {b g : ℝ → ℝ}
    (hlam : lam ≠ 0) (hu : u < 0) (hu0 : u0 < 0) (hA : 0 < A)
    (hg : 0 < g u) (hbg : Real.exp (-b u) * g u ≤ 2 * A)
    (hdecay : Real.exp (-b u) ≤ (u / u0)^2) :
    curveHeight p lam b g u ≤
      (Real.sqrt (2 * A) / (|lam| * |u0|)) ^ (1 / p : ℝ) * |u| ^ ((3 / 2 - 1 / (10 * p)) / p : ℝ) := by
  have hpR : (2 : ℝ) ≤ p := by exact_mod_cast hp
  have hp0 : (0 : ℝ) < p := by linarith
  have hpne : (p : ℝ) ≠ 0 := hp0.ne'
  have ha0 : (0 : ℝ) < 1 / 2 - 1 / (10 * p) := by
    have hden : (0 : ℝ) < 10 * p := by positivity
    apply sub_pos.mpr
    apply (div_lt_iff₀ hden).mpr
    linarith
  have hfactor : Real.exp (-b u) * Real.sqrt (g u) =
      Real.sqrt (Real.exp (-b u)) * Real.sqrt (Real.exp (-b u) * g u) := by
    rw [Real.sqrt_mul (Real.exp_pos _).le, ← mul_assoc,
      ← Real.sqrt_mul (Real.exp_pos _).le, Real.sqrt_mul_self (Real.exp_pos _).le]
  have he : Real.sqrt (Real.exp (-b u)) ≤ |u| / |u0| := by
    have hh := Real.sqrt_le_sqrt hdecay
    simpa only [Real.sqrt_sq_eq_abs, abs_div] using hh
  have hweight : Real.exp (-b u) * Real.sqrt (g u) ≤
      (|u| / |u0|) * Real.sqrt (2 * A) := by
    rw [hfactor]
    exact mul_le_mul he (Real.sqrt_le_sqrt hbg) (Real.sqrt_nonneg _) (by positivity)
  have habs : 0 < |u| := abs_pos.mpr hu.ne
  have hbase : Real.exp (-b u) * |u| ^ (1 / 2 - 1 / (10 * p) : ℝ) * Real.sqrt (g u) / |lam| ≤
      (Real.sqrt (2 * A) / (|lam| * |u0|)) * |u| ^ (3 / 2 - 1 / (10 * p) : ℝ) := by
    calc
      _ = |u| ^ (1 / 2 - 1 / (10 * p) : ℝ) * (Real.exp (-b u) * Real.sqrt (g u)) / |lam| := by ring
      _ ≤ |u| ^ (1 / 2 - 1 / (10 * p) : ℝ) * ((|u| / |u0|) * Real.sqrt (2 * A)) / |lam| := by gcongr
      _ = _ := by
        rw [show (3 / 2 - 1 / (10 * p) : ℝ) = (1 / 2 - 1 / (10 * p)) + 1 by ring, Real.rpow_add habs, Real.rpow_one]
        ring
  have hh := Real.rpow_le_rpow (show 0 ≤ Real.exp (-b u) * |u| ^ (1 / 2 - 1 / (10 * p) : ℝ) * Real.sqrt (g u) / |lam| by positivity)
    hbase (by positivity : (0 : ℝ) ≤ 1 / p)
  rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul (abs_nonneg u)] at hh
  rw [show (3 / 2 - 1 / (10 * p) : ℝ) * (1 / p) = (3 / 2 - 1 / (10 * p)) / p by ring] at hh
  exact hh

/-- BP-CURVE, limit (L.740): the source height tends to zero from the left. -/
theorem curveHeight_tendsto {p : ℕ} (hp : 2 ≤ p) {lam u0 A : ℝ} {b g : ℝ → ℝ}
    (hlam : lam ≠ 0) (hu0 : u0 < 0) (hA : 0 < A)
    (hg : ∀ u ∈ Ico u0 0, 0 < g u)
    (hbg : ∀ u ∈ Ico u0 0, Real.exp (-b u) * g u ≤ 2 * A)
    (hdecay : ∀ u ∈ Ico u0 0, Real.exp (-b u) ≤ (u / u0)^2) :
    Tendsto (curveHeight p lam b g) (𝓝[<] 0) (𝓝 0) := by
  have hpR : (2 : ℝ) ≤ p := by exact_mod_cast hp
  have hp0 : (0 : ℝ) < p := by linarith
  have hpne : (p : ℝ) ≠ 0 := hp0.ne'
  have ha0 : (0 : ℝ) < 1 / 2 - 1 / (10 * p) := by
    have hden : (0 : ℝ) < 10 * p := by positivity
    apply sub_pos.mpr
    apply (div_lt_iff₀ hden).mpr
    linarith
  have habs : Tendsto (fun u : ℝ => |u|) (𝓝[<] 0) (𝓝 0) := by
    simpa using continuous_abs.continuousAt.tendsto.mono_left
      (nhdsWithin_le_nhds : 𝓝[<] (0 : ℝ) ≤ 𝓝 0)
  have hsz : (0 : ℝ) < 3 / 2 - 1 / (10 * p) := by linarith
  have hlim := (habs.rpow_const (Or.inr (by positivity : (0 : ℝ) ≤ (3 / 2 - 1 / (10 * p)) / p))).const_mul
    ((Real.sqrt (2 * A) / (|lam| * |u0|)) ^ (1 / p : ℝ))
  rw [Real.zero_rpow (by positivity : ((3 / 2 - 1 / (10 * p)) / p : ℝ) ≠ 0), mul_zero] at hlim
  apply squeeze_zero' _ _ hlim
  · filter_upwards [Ico_mem_nhdsLT hu0] with u hu
    exact (curveHeight_identity hp hlam hu.2 (hg u hu)).1.le
  · filter_upwards [Ico_mem_nhdsLT hu0] with u hu
    exact curveHeight_bound hp hlam hu.2 hu0 hA (hg u hu) (hbg u hu) (hdecay u hu)

/-- BP-CURVE step 4 (L.744-747): the weighted height has an explicit
positive-power bound. The exponential factor absorbs arbitrarily large b. -/
theorem curveHeight_weight_bound {p : ℕ} (hp : 2 ≤ p) {lam u u0 A : ℝ} {b g s : ℝ → ℝ}
    (hlam : lam ≠ 0) (hu : u < 0) (hu0 : u0 < 0) (hA : 0 < A)
    (hg : 0 < g u) (hbg : Real.exp (-b u) * g u ≤ 2 * A)
    (hb : 0 ≤ b u) (hs : s u ≤ (|u0| / 4) * b u) :
    curveHeight p lam b g u ^ (1 / (10 * (p : ℝ)) : ℝ) * s u ≤
      ((Real.sqrt (2 * A) / |lam|) ^ (1 / (10 * (p : ℝ)^2) : ℝ) * (|u0| / 4) *
        ((20 * (p : ℝ)^2) * Real.exp (-1))) * |u| ^ ((1 / 2 - 1 / (10 * p)) / (10 * p^2) : ℝ) := by
  have hpR : (2 : ℝ) ≤ p := by exact_mod_cast hp
  have hp0 : (0 : ℝ) < p := by linarith
  have hpne : (p : ℝ) ≠ 0 := hp0.ne'
  have ha0 : (0 : ℝ) < 1 / 2 - 1 / (10 * p) := by
    have hden : (0 : ℝ) < 10 * p := by positivity
    apply sub_pos.mpr
    apply (div_lt_iff₀ hden).mpr
    linarith
  have habs : 0 < |u| := abs_pos.mpr hu.ne
  have hlam' : 0 < |lam| := abs_pos.mpr hlam
  have hfactor : Real.exp (-b u) * Real.sqrt (g u) =
      Real.exp (-b u / 2) * Real.sqrt (Real.exp (-b u) * g u) := by
    rw [Real.exp_half, Real.sqrt_mul (Real.exp_pos _).le, ← mul_assoc,
      ← Real.sqrt_mul (Real.exp_pos _).le, Real.sqrt_mul_self (Real.exp_pos _).le]
  have hweight : Real.exp (-b u) * Real.sqrt (g u) ≤
      Real.exp (-b u / 2) * Real.sqrt (2 * A) := by
    rw [hfactor]
    exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hbg) (Real.exp_pos _).le
  have hbase : Real.exp (-b u) * |u| ^ (1 / 2 - 1 / (10 * p) : ℝ) * Real.sqrt (g u) / |lam| ≤
      (Real.sqrt (2 * A) / |lam|) * Real.exp (-b u / 2) * |u| ^ (1 / 2 - 1 / (10 * p) : ℝ) := by
    calc
      _ = |u| ^ (1 / 2 - 1 / (10 * p) : ℝ) * (Real.exp (-b u) * Real.sqrt (g u)) / |lam| := by ring
      _ ≤ |u| ^ (1 / 2 - 1 / (10 * p) : ℝ) * (Real.exp (-b u / 2) * Real.sqrt (2 * A)) / |lam| := by gcongr
      _ = _ := by ring
  have hroot := Real.rpow_le_rpow
    (show 0 ≤ Real.exp (-b u) * |u| ^ (1 / 2 - 1 / (10 * p) : ℝ) * Real.sqrt (g u) / |lam| by positivity)
    hbase (by positivity : (0 : ℝ) ≤ 1 / (10 * p^2))
  rw [Real.mul_rpow (by positivity) (by positivity),
    Real.mul_rpow (by positivity) (Real.exp_pos _).le,
    ← Real.exp_mul, ← Real.rpow_mul (abs_nonneg u)] at hroot
  rw [show (1 / 2 - 1 / (10 * p) : ℝ) * (1 / (10 * p^2)) = (1 / 2 - 1 / (10 * p)) / (10 * p^2) by ring,
    show -b u / 2 * (1 / (10 * (p : ℝ)^2) : ℝ) = -b u / (20 * (p : ℝ)^2) by ring] at hroot
  have heq : curveHeight p lam b g u ^ (1 / (10 * (p : ℝ)) : ℝ) =
      (Real.exp (-b u) * |u| ^ (1 / 2 - 1 / (10 * p) : ℝ) * Real.sqrt (g u) / |lam|) ^ (1 / (10 * (p : ℝ)^2) : ℝ) := by
    unfold curveHeight
    rw [← Real.rpow_mul (by positivity)]
    norm_num only [show (1 / p : ℝ) * (1 / (10 * p)) = 1 / (10 * p^2) by field_simp]
  rw [← heq] at hroot
  have hbounded : b u * Real.exp (-b u / (20 * (p : ℝ)^2)) ≤ (20 * (p : ℝ)^2) * Real.exp (-1) := by
    have hh := Real.mul_exp_neg_le_exp_neg_one (b u / (20 * (p : ℝ)^2))
    rw [← neg_div] at hh
    have hh2 := mul_le_mul_of_nonneg_right hh (show (0 : ℝ) ≤ 20 * p^2 by positivity)
    convert hh2 using 1 <;> field_simp <;> ring
  calc
    _ ≤ curveHeight p lam b g u ^ (1 / (10 * (p : ℝ)) : ℝ) * ((|u0| / 4) * b u) :=
      mul_le_mul_of_nonneg_left hs (Real.rpow_nonneg (by unfold curveHeight; positivity) _)
    _ ≤ ((Real.sqrt (2 * A) / |lam|) ^ (1 / (10 * (p : ℝ)^2) : ℝ) *
        Real.exp (-b u / (20 * (p : ℝ)^2)) * |u| ^ ((1 / 2 - 1 / (10 * p)) / (10 * p^2) : ℝ)) * ((|u0| / 4) * b u) :=
      mul_le_mul_of_nonneg_right hroot (by positivity)
    _ = ((Real.sqrt (2 * A) / |lam|) ^ (1 / (10 * (p : ℝ)^2) : ℝ) * (|u0| / 4) *
        (b u * Real.exp (-b u / (20 * (p : ℝ)^2)))) * |u| ^ ((1 / 2 - 1 / (10 * p)) / (10 * p^2) : ℝ) := by ring
    _ ≤ _ := by gcongr

/-- BP-CURVE step 4 (L.744-747): the third defining expression of P_λ
tends to zero, so a fixed positive epsilon suffices. -/
theorem curveHeight_weight_tendsto {p : ℕ} (hp : 2 ≤ p) {lam u0 A : ℝ} {b g s : ℝ → ℝ}
    (hlam : lam ≠ 0) (hu0 : u0 < 0) (hA : 0 < A)
    (hg : ∀ u ∈ Ico u0 0, 0 < g u)
    (hbg : ∀ u ∈ Ico u0 0, Real.exp (-b u) * g u ≤ 2 * A)
    (hb : ∀ u ∈ Ico u0 0, 0 ≤ b u)
    (hs0 : ∀ u ∈ Ico u0 0, 0 ≤ s u)
    (hs : ∀ u ∈ Ico u0 0, s u ≤ (|u0| / 4) * b u) :
    Tendsto (fun u => curveHeight p lam b g u ^ (1 / (10 * (p : ℝ)) : ℝ) * s u)
      (𝓝[<] 0) (𝓝 0) := by
  have hpR : (2 : ℝ) ≤ p := by exact_mod_cast hp
  have hp0 : (0 : ℝ) < p := by linarith
  have hpne : (p : ℝ) ≠ 0 := hp0.ne'
  have ha0 : (0 : ℝ) < 1 / 2 - 1 / (10 * p) := by
    have hden : (0 : ℝ) < 10 * p := by positivity
    apply sub_pos.mpr
    apply (div_lt_iff₀ hden).mpr
    linarith
  have habs : Tendsto (fun u : ℝ => |u|) (𝓝[<] 0) (𝓝 0) := by
    simpa using continuous_abs.continuousAt.tendsto.mono_left
      (nhdsWithin_le_nhds : 𝓝[<] (0 : ℝ) ≤ 𝓝 0)
  have hlim := (habs.rpow_const (Or.inr (by positivity : (0 : ℝ) ≤ (1 / 2 - 1 / (10 * p)) / (10 * p^2)))).const_mul
    (((Real.sqrt (2 * A) / |lam|) ^ (1 / (10 * (p : ℝ)^2) : ℝ) * (|u0| / 4)) * ((20 * (p : ℝ)^2) * Real.exp (-1)))
  rw [Real.zero_rpow (by positivity : ((1 / 2 - 1 / (10 * p)) / (10 * p^2) : ℝ) ≠ 0), mul_zero] at hlim
  apply squeeze_zero' _ _ hlim
  · filter_upwards [Ico_mem_nhdsLT hu0] with u hu
    exact mul_nonneg (Real.rpow_nonneg (by unfold curveHeight; positivity) _) (hs0 u hu)
  · filter_upwards [Ico_mem_nhdsLT hu0] with u hu
    exact curveHeight_weight_bound hp hlam hu.2 hu0 hA (hg u hu) (hbg u hu) (hb u hu) (hs u hu)

/-- BP-CURVE steps 1-2 (L.740-741): the stronger positive-power estimate
makes v_sharp smaller than |u|^(1/p) near zero. -/
theorem curveHeight_first_condition {p : ℕ} (hp : 2 ≤ p) {lam u0 A : ℝ} {b g : ℝ → ℝ}
    (hlam : lam ≠ 0) (hu0 : u0 < 0) (hA : 0 < A)
    (hg : ∀ u ∈ Ico u0 0, 0 < g u)
    (hbg : ∀ u ∈ Ico u0 0, Real.exp (-b u) * g u ≤ 2 * A)
    (hdecay : ∀ u ∈ Ico u0 0, Real.exp (-b u) ≤ (u / u0)^2) :
    ∀ᶠ u in 𝓝[<] 0, curveHeight p lam b g u ≤ |u| ^ (1 / p : ℝ) := by
  have hpR : (2 : ℝ) ≤ p := by exact_mod_cast hp
  have hp0 : (0 : ℝ) < p := by linarith
  have hpne : (p : ℝ) ≠ 0 := hp0.ne'
  have ha0 : (0 : ℝ) < 1 / 2 - 1 / (10 * p) := by
    have hden : (0 : ℝ) < 10 * p := by positivity
    apply sub_pos.mpr
    apply (div_lt_iff₀ hden).mpr
    linarith
  have habs : Tendsto (fun u : ℝ => |u|) (𝓝[<] 0) (𝓝 0) := by
    simpa using continuous_abs.continuousAt.tendsto.mono_left
      (nhdsWithin_le_nhds : 𝓝[<] (0 : ℝ) ≤ 𝓝 0)
  let K := (Real.sqrt (2 * A) / (|lam| * |u0|)) ^ (1 / p : ℝ)
  have hlim := (habs.rpow_const (Or.inr (by positivity : (0 : ℝ) ≤ (1 / 2 - 1 / (10 * p)) / p))).const_mul K
  rw [Real.zero_rpow (by positivity : ((1 / 2 - 1 / (10 * p)) / p : ℝ) ≠ 0), mul_zero] at hlim
  filter_upwards [Ico_mem_nhdsLT hu0, hlim.eventually (Iio_mem_nhds (by positivity : (0 : ℝ) < 1))]
    with u hu hK
  apply (curveHeight_bound hp hlam hu.2 hu0 hA (hg u hu) (hbg u hu) (hdecay u hu)).trans
  have habspos : 0 < |u| := abs_pos.mpr hu.2.ne
  calc
    K * |u| ^ ((3 / 2 - 1 / (10 * p)) / p : ℝ) =
      (K * |u| ^ ((1 / 2 - 1 / (10 * p)) / p : ℝ)) * |u| ^ (1 / p : ℝ) := by
      rw [show ((3 / 2 - 1 / (10 * p)) / p : ℝ) = (1 / 2 - 1 / (10 * p)) / p + 1 / p by ring, Real.rpow_add habspos]
      ring
    _ ≤ 1 * |u| ^ (1 / p : ℝ) := mul_le_mul_of_nonneg_right hK.le (by positivity)
    _ = _ := one_mul _

/-- BP-CURVE step 3 (L.742-743): the second condition follows from the
first condition and the exact defining identity. -/
theorem curveHeight_second_condition {p : ℕ} (hp : 2 ≤ p) {lam u : ℝ} {b g : ℝ → ℝ}
    (hlam : lam ≠ 0) (hu : u < 0) (hu1 : |u| ≤ 1) (hg : 0 < g u)
    (hfirst : curveHeight p lam b g u ≤ |u| ^ (1 / p : ℝ)) :
    |lam| * curveHeight p lam b g u ^ (p + 1 / 4 : ℝ) ≤
      Real.exp (-b u) * |u| ^ (1 / 2 + 1 / (10 * p) : ℝ) * Real.sqrt (g u) := by
  have hpR : (2 : ℝ) ≤ p := by exact_mod_cast hp
  have hp0 : (0 : ℝ) < p := by linarith
  have hpne : (p : ℝ) ≠ 0 := hp0.ne'
  have ha0 : (0 : ℝ) < 1 / 2 - 1 / (10 * p) := by
    have hden : (0 : ℝ) < 10 * p := by positivity
    apply sub_pos.mpr
    apply (div_lt_iff₀ hden).mpr
    linarith
  obtain ⟨hv, hid⟩ := curveHeight_identity hp hlam hu hg
  have hroot := Real.rpow_le_rpow hv.le hfirst (by positivity : (0 : ℝ) ≤ 1 / 4)
  rw [← Real.rpow_mul (abs_nonneg u), show (1 / p : ℝ) * (1 / 4) = 1 / (4 * p) by ring] at hroot
  have hroot' := hroot.trans (Real.rpow_le_rpow_of_exponent_ge'
    (abs_nonneg u) hu1 (by positivity : (0 : ℝ) ≤ 1 / (5 * p)) (by apply one_div_le_one_div_of_le (by positivity); nlinarith : (1 / (5 * (p : ℝ)) : ℝ) ≤ 1 / (4 * p)))
  have hprod := mul_le_mul_of_nonneg_left hroot'
    (show 0 ≤ |lam| * curveHeight p lam b g u ^ p by positivity)
  calc
    _ = (|lam| * curveHeight p lam b g u ^ p) * curveHeight p lam b g u ^ (1 / 4 : ℝ) := by
      rw [Real.rpow_add hv]
      norm_num [Real.rpow_natCast, mul_assoc]
    _ ≤ (|lam| * curveHeight p lam b g u ^ p) * |u| ^ (1 / (5 * (p : ℝ)) : ℝ) := hprod
    _ = _ := by
      rw [hid, show (1 / 2 + 1 / (10 * p) : ℝ) = (1 / 2 - 1 / (10 * p)) + 1 / (5 * p) by ring,
        Real.rpow_add (abs_pos.mpr hu.ne)]
      ring

/-- BP-CURVE (L.737-748), analytic membership step at integer p >= 2: one fixed
negative cutoff ensures every defining condition of P_lambda. -/
theorem curveHeight_mem_region {p : ℕ} (hp : 2 ≤ p) {lam u0 A epsPrime v0Prime : ℝ} {b g s : ℝ → ℝ}
    (hlam : lam ≠ 0) (hu0 : u0 < 0) (hA : 0 < A)
    (heps : 0 < epsPrime) (hv0 : 0 < v0Prime)
    (hg : ∀ u ∈ Ico u0 0, 0 < g u)
    (hbg : ∀ u ∈ Ico u0 0, Real.exp (-b u) * g u ≤ 2 * A)
    (hdecay : ∀ u ∈ Ico u0 0, Real.exp (-b u) ≤ (u / u0)^2)
    (hb : ∀ u ∈ Ico u0 0, 0 ≤ b u)
    (hs0 : ∀ u ∈ Ico u0 0, 0 ≤ s u)
    (hs : ∀ u ∈ Ico u0 0, s u ≤ (|u0| / 4) * b u) :
    ∃ uC ∈ Ioo u0 0, ∀ u ∈ Ico uC 0,
      (u, curveHeight p lam b g u) ∈ BpChainB.perturbationRegion p u0 lam epsPrime v0Prime b g s := by
  have hpR : (2 : ℝ) ≤ p := by exact_mod_cast hp
  have hp0 : (0 : ℝ) < p := by linarith
  have hpne : (p : ℝ) ≠ 0 := hp0.ne'
  have ha0 : (0 : ℝ) < 1 / 2 - 1 / (10 * p) := by
    have hden : (0 : ℝ) < 10 * p := by positivity
    apply sub_pos.mpr
    apply (div_lt_iff₀ hden).mpr
    linarith
  have hlim := curveHeight_tendsto hp hlam hu0 hA hg hbg hdecay
  have hweight := curveHeight_weight_tendsto hp hlam hu0 hA hg hbg hb hs0 hs
  have habs : Tendsto (fun u : ℝ => |u|) (𝓝[<] 0) (𝓝 0) := by
    simpa using continuous_abs.continuousAt.tendsto.mono_left
      (nhdsWithin_le_nhds : 𝓝[<] (0 : ℝ) ≤ 𝓝 0)
  have hall : ∀ᶠ u in 𝓝[<] 0,
      (u, curveHeight p lam b g u) ∈ BpChainB.perturbationRegion p u0 lam epsPrime v0Prime b g s := by
    filter_upwards [Ico_mem_nhdsLT hu0,
      hlim.eventually (Iio_mem_nhds hv0),
      hlim.eventually (Iio_mem_nhds (pow_pos (abs_pos.mpr hlam) 4)),
      curveHeight_first_condition hp hlam hu0 hA hg hbg hdecay,
      hweight.eventually (Iio_mem_nhds heps),
      habs.eventually (Iio_mem_nhds (by positivity : (0 : ℝ) < 1))]
      with u hu hv0' hlam4 hfirst hw hu1
    have hv := (curveHeight_identity (b := b) hp hlam hu.2 (hg u hu)).1
    refine ⟨hu, hv.le, ?_, ?_, ?_⟩
    · exact le_min hv0'.le (le_min (by simpa only [← abs_pow, abs_of_nonneg (show 0 ≤ lam ^ 4 by positivity)] using hlam4.le) hfirst)
    · convert curveHeight_second_condition hp hlam hu.2 hu1.le (hg u hu) hfirst using 1
    · convert hw.le using 1
  obtain ⟨a, ha, hasub⟩ := mem_nhdsLT_iff_exists_Ico_subset.mp hall
  refine ⟨max a (u0 / 2), ⟨lt_of_lt_of_le (by linarith) (le_max_right _ _), max_lt ha (by linarith)⟩, ?_⟩
  intro u hu
  exact hasub ⟨(le_max_left _ _).trans hu.1, hu.2⟩

end CriticalCollapse.BpChainC.General
