module

public import CriticalCollapse.Proofs.MiscBGB.CurveInclusion
public import CriticalCollapse.Proofs.MiscBGB.StripCorner

@[expose] public section
namespace CriticalCollapse.MiscBGB
open Set NCData Ri211 Riabc272

/-- IIF-BG uniform matching coefficient (II-F-CLOSE section 2.1;
RR-63A-CLOSE table U): compactness of the full parameter box bounds every
epsilon-curve coefficient before epsilon is selected. -/
theorem epsilon_curve_coefficient_uniform {n : ℕ} (hn : 4 ≤ n)
    {c Λ : ℝ} (hc : c^2 = 1-1/(2*(n:ℝ))) (hΛ : Λ < 0) :
    ∃ M ≥ 1, ∀ eps : ℝ, 0 ≤ eps → eps ≤ 1/16 →
      0 < curveCoeffEps c Λ eps ∧ curveCoeffEps c Λ eps ≤ M := by
  have hcpt := (riaBc_campaign_compact (by omega : 2 ≤ n) hΛ).1
  have hne : (campaignParameters n Λ).Nonempty :=
    ⟨_,u9Bg_parameters hn (Lambda := Λ) hc (eps := 0) (by norm_num)
      (by norm_num) (shift := 0) (by norm_num) (by norm_num)⟩
  obtain ⟨pm,_,hmax⟩ := hcpt.exists_isMaxOn hne continuousOn_snd
  refine ⟨max 1 pm.2,le_max_left _ _,?_⟩
  intro eps he he16
  have hp := u9Bg_parameters hn (Lambda := Λ) hc he he16
    (shift := 0) (by norm_num) (by norm_num)
  have hb := hmax hp
  change (4 : ℝ)^(zEps c eps-0)*|Λ|^(1/(cEps c eps)^2) ≤ pm.2 at hb
  simp only [sub_zero] at hb
  constructor
  · unfold curveCoeffEps
    exact mul_pos (Real.rpow_pos_of_pos (by norm_num) _)
      (Real.rpow_pos_of_pos (abs_pos.mpr hΛ.ne) _)
  · exact hb.trans (le_max_right _ _)

/-- IIF-BG first-strip distance from the centre (II-F-CLOSE S1):
the actual epsilon matching curve is at most |u|/6 in raw v for one
uniform cone cutoff. No pointwise width assumption is introduced. -/
theorem epsilon_curve_sixth {n : ℕ} (hn : 4 ≤ n)
    {c Λ : ℝ} (hc : c^2 = 1-1/(2*(n:ℝ))) (hΛ : Λ < 0) :
    ∃ U > 0, U ≤ 1 ∧ ∀ eps uIn u : ℝ,
      0 < eps → eps ≤ 1/16 → |uIn| ≤ U → u ∈ Icc uIn (Elem.uEps eps) →
      |vCurveEps c Λ eps u| ≤ |u|/6 := by
  obtain ⟨M,hM,HM⟩ := epsilon_curve_coefficient_uniform hn hc hΛ
  have hM0 : 0 < M := by linarith only [hM]
  let U := min 1 (6*M)⁻¹
  have hU : 0 < U := lt_min (by norm_num) (by positivity)
  refine ⟨U,hU,min_le_left _ _,?_⟩
  intro eps uIn u he he16 hcut hu
  have hpar := u9Bg_parameters hn (Lambda := Λ) hc he.le he16
    (shift := 0) (by norm_num) (by norm_num)
  have hce : cEps c eps ≠ 0 := by
    have hh := ((riaBc_campaign_compact (by omega : 2 ≤ n) hΛ).2 hpar).1
    change (3/4 : ℝ) ≤ (cEps c eps)^2 at hh
    intro hz
    rw [hz] at hh
    norm_num at hh
  have hu0 : u < 0 := hu.2.trans_lt (Elem.uEps_neg he)
  have hUp : 0 < |u| := abs_pos.mpr hu0.ne
  have huIn : uIn < 0 := hu.1.trans_lt hu0
  have hUU : |u| ≤ U := by
    rw [abs_of_neg hu0]
    rw [abs_of_neg huIn] at hcut
    linarith only [hu.1,hcut]
  have hU1 : |u| ≤ 1 := hUU.trans (min_le_left _ _)
  have hp : |u|^((cEps c eps)^2+2) ≤ |u|^(2:ℝ) :=
    Real.rpow_le_rpow_of_exponent_ge hUp hU1 (by nlinarith only [sq_nonneg (cEps c eps)])
  have hmul : M*|u| ≤ 1/6 := by
    have hh := mul_le_mul_of_nonneg_left (hUU.trans (min_le_right _ _)) hM0.le
    have heq : M*(6*M)⁻¹ = (1/6:ℝ) := by field_simp
    rwa [heq] at hh
  rw [epsilon_curve_monomial hce,abs_neg,abs_of_pos (mul_pos (HM eps he.le he16).1
    (Real.rpow_pos_of_pos hUp _))]
  calc
    _ ≤ M*|u|^(2:ℝ) := mul_le_mul (HM eps he.le he16).2 hp (by positivity) hM0.le
    _ ≤ |u|/6 := by rw [Real.rpow_two]; nlinarith only [mul_le_mul_of_nonneg_right hmul hUp.le]

end CriticalCollapse.MiscBGB
