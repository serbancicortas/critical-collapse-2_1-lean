module

public import CriticalCollapse.Proofs.Pa236.Main

@[expose] public section
namespace CriticalCollapse.Ext244

/-- Graph node P:energy-estimate-dv-ext#energy-multiplier-argument
(source L2074; P52-GAPS §2.6): PA's P1 and P4 imply the abstract energy
coefficient bounds with c0=3/8, after one uniform smallness choice.
The threshold precedes the radius and its two derivatives. -/
theorem energy_coefficientBounds_of_pa
    (w γ κ C_PA : ℝ) (hw : 0 < w) (hγ : 0 < γ) (hκ : 0 < κ) (hC : 0 ≤ C_PA) :
    ∃ C₀ U : ℝ, 1 ≤ C₀ ∧ 0 < U ∧ U ≤ 1 ∧
      ∀ x : ℝ, 0 < x → x ≤ U → ∀ r du dv : ℝ,
        x/4 ≤ r → r ≤ x →
        |du+1/2| ≤ C_PA*x^w →
        |dv-(κ/2)*x^(w+1)| ≤ C_PA*x^(w+1)*x^γ →
        -C₀/x ≤ du/r ∧ du/r ≤ -(3/8)/x ∧
        0 ≤ dv/r ∧ dv/r ≤ C₀*x^w := by
  obtain ⟨U₁,hU₁,hU₁1,hsmall₁⟩ := P52gData.datar_smallness hw (by norm_num : (0:ℝ) < 1/8) C_PA
  obtain ⟨U₂,hU₂,hU₂1,hsmall₂⟩ := P52gData.datar_smallness hγ (by positivity : (0:ℝ) < κ/4) C_PA
  let A := κ/2+C_PA+1
  let C₀ := 4*A+4
  have hA : 0 < A := by dsimp [A]; positivity
  refine ⟨C₀,min U₁ U₂,(by dsimp [C₀]; linarith),lt_min hU₁ hU₂,(min_le_left _ _).trans hU₁1,?_⟩
  intro x hx hxU r du dv hrlo hrhi hdu hdv
  have hx1 : x ≤ 1 := hxU.trans ((min_le_left _ _).trans hU₁1)
  have hr : 0 < r := (by positivity : 0 < x/4).trans_le hrlo
  have hs₁ := hsmall₁ x hx (hxU.trans (min_le_left _ _))
  have hs₂ := hsmall₂ x hx (hxU.trans (min_le_right _ _))
  have hdu1 : -1 ≤ du := by linarith [(abs_le.mp hdu).1]
  have hdu2 : du ≤ -(3/8:ℝ) := by linarith [(abs_le.mp hdu).2]
  have hdv0 : 0 ≤ dv := by
    have hh := mul_le_mul_of_nonneg_right hs₂ (Real.rpow_nonneg hx.le (w+1))
    have hh' := (abs_le.mp hdv).1
    nlinarith [Real.rpow_pos_of_pos hx (w+1)]
  have hdv1 : dv ≤ A*x^(w+1) := by
    have hp : x^γ ≤ 1 := Real.rpow_le_one hx.le hx1 hγ.le
    have hh := mul_le_mul_of_nonneg_left hp (show 0 ≤ C_PA*x^(w+1) by positivity)
    have hh' := (abs_le.mp hdv).2
    dsimp [A]
    nlinarith [Real.rpow_nonneg hx.le (w+1)]
  have hdu0 : du ≤ 0 := hdu2.trans (by norm_num)
  have hratio : 1/r ≤ 4/x := by
    have hh := div_le_div_of_nonneg_left (by norm_num : (0:ℝ) ≤ 1) (by positivity : 0 < x/4) hrlo
    exact hh.trans_eq (by field_simp)
  have hdx : (3/8:ℝ)/x ≤ (3/8:ℝ)/r := div_le_div_of_nonneg_left (by norm_num) hr hrhi
  have hfour : (4:ℝ) ≤ C₀ := by dsimp [C₀]; linarith
  refine ⟨?_,?_,div_nonneg hdv0 hr.le,?_⟩
  · have hh : -(4/x) ≤ du/r := by
      have hh1 := div_le_div_of_nonneg_right hdu1 hr.le
      have hh2 : -(4/x) ≤ -(1/r) := by linarith only [hratio]
      rw [neg_div] at hh1
      exact hh2.trans hh1
    have hh0 : -C₀/x ≤ -(4/x) := by rw [neg_div]; exact neg_le_neg (div_le_div_of_nonneg_right hfour hx.le)
    exact hh0.trans hh
  · have hh := div_le_div_of_nonneg_right hdu2 hr.le
    rw [neg_div] at hh ⊢
    exact hh.trans (neg_le_neg hdx)
  · have hh := div_le_div_of_nonneg_right hdv1 hr.le
    have hh2 : A*x^(w+1)/r ≤ 4*A*x^w := by
      have he : A*x^(w+1)/r = A*x^w*x/r := by rw [Real.rpow_add hx,Real.rpow_one]; ring
      rw [he]
      have hh := mul_le_mul_of_nonneg_left hratio (show 0 ≤ A*x^w*x by positivity)
      convert hh using 1 <;> field_simp
    exact (hh.trans hh2).trans (mul_le_mul_of_nonneg_right (by dsimp [C₀]; linarith : 4*A ≤ C₀) (Real.rpow_nonneg hx.le _))

end CriticalCollapse.Ext244
