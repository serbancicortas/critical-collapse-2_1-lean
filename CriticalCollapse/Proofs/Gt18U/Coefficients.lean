module

public import CriticalCollapse.Proofs.Gt18U.Radius

@[expose] public section

namespace CriticalCollapse.Gt18U

open Set DoubleNull Gt18p

/-- GENERAL-THEORY L.1214, L.1235: a uniform width preserving the lapse
lower bound forced by the centre identity. -/
noncomputable def lapseWidth (K c₀ : ℝ) : ℝ := c₀ ^ 2 / (2 * K)

/-- Graph node GT-18p (GENERAL-THEORY L.1214, L.1238): the centre identity
and explicit first-derivative bound give Ω² ≥ c₀²/2 on a uniform width. -/
theorem gt18p_uniform_lapse_lower {Λ d K c₀ a : ℝ}
    (hK : 0 < K) (hc : 0 < c₀) (had : a ≤ d) (haw : a ≤ lapseWidth K c₀)
    {Ω r φ : ℝ × ℝ → ℝ}
    (h : IsDoubleNullSolution 2 Λ (CentreExt.centreTriangle 0 d) Ω r φ)
    (hrc : BPIds2.RegularCentre Λ (CentreExt.centreTriangle 0 d) Ω r φ)
    (hb : C2Bound (CentreExt.centreTriangle 0 d) K Ω)
    (hρ : ∀ t ∈ Icc 0 d,
      c₀ ≤ partialRho (CentreExt.centreTriangle 0 d) r (t, t)) :
    ∀ p ∈ CentreExt.centreTriangle 0 a, c₀ ^ 2 / 2 ≤ Ω p := by
  intro p hp
  let D := CentreExt.centreTriangle 0 d
  have hpD : p ∈ D := ⟨hp.1, hp.2.1, hp.2.2.trans had⟩
  have ht : p.1 ∈ Icc 0 d := ⟨hp.1, hp.2.1.trans (hp.2.2.trans had)⟩
  obtain ⟨he, hv, hΩ, -⟩ := BPIds2.gt04_centre_firstOrder hrc ⟨ht.1, le_rfl, ht.2⟩
  have hρt := hρ p.1 ht
  change c₀ ≤ partialV D r (p.1, p.1) - partialU D r (p.1, p.1) at hρt
  rw [he] at hρt
  have hdiag : c₀ ^ 2 ≤ Ω (p.1, p.1) := by
    rw [hΩ]
    nlinarith only [hρt, hc, hv, sq_nonneg (2 * partialV D r (p.1, p.1) - c₀)]
  have hdif := outgoing_difference_bound (h.2.2.1.of_le (by norm_num)) h.2.1 hb.dv hpD
  have hsmall : K * (p.2 - p.1) ≤ c₀ ^ 2 / 2 := by
    have hgap : p.2 - p.1 ≤ a := by linarith only [hp.1, hp.2.2]
    have hi := mul_le_mul_of_nonneg_left (hgap.trans haw) hK.le
    have heq : K * lapseWidth K c₀ = c₀ ^ 2 / 2 := by unfold lapseWidth; field_simp
    exact hi.trans_eq heq
  have hlo := (abs_le.mp hdif).1
  linarith only [hdiag, hsmall, hlo]

/-- Graph node GT-18p (GENERAL-THEORY L.1238–1239): an explicit Lipschitz
bound for log on positive numbers bounded below by m. -/
theorem log_difference_bound {m x y : ℝ} (hm : 0 < m) (hx : m ≤ x) (hy : m ≤ y) :
    |Real.log x - Real.log y| ≤ m⁻¹ * |x - y| := by
  have hp : ∀ z ∈ Ici m, 0 < z := fun z hz => hm.trans_le hz
  have hb : ∀ z ∈ Ici m, ‖deriv Real.log z‖ ≤ m⁻¹ := by
    intro z hz
    rw [Real.deriv_log, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (hp z hz))]
    exact inv_le_inv₀ (hp z hz) hm |>.2 hz
  simpa only [Real.norm_eq_abs] using
    Convex.norm_image_sub_le_of_norm_deriv_le
      (fun z hz => Real.differentiableAt_log (hp z hz).ne') hb (convex_Ici m) hy hx

/-- Graph node GT-18p (GENERAL-THEORY L.1239): an explicit Lipschitz bound
for exp between logarithms of positive lapse values bounded above by K. -/
theorem lapse_difference_bound {K x y : ℝ} (hx : 0 < x) (hy : 0 < y)
    (hxK : x ≤ K) (hyK : y ≤ K) :
    |x - y| ≤ K * |Real.log x - Real.log y| := by
  have hK : 0 < K := hx.trans_le hxK
  have hxlog : Real.log x ≤ Real.log K := Real.log_le_log hx hxK
  have hylog : Real.log y ≤ Real.log K := Real.log_le_log hy hyK
  have hb : ∀ z ∈ Iic (Real.log K), ‖deriv Real.exp z‖ ≤ K := by
    intro z hz
    rw [Real.deriv_exp, Real.norm_eq_abs, abs_of_pos (Real.exp_pos z)]
    exact (Real.exp_le_exp.mpr hz).trans_eq (Real.exp_log hK)
  have hh := Convex.norm_image_sub_le_of_norm_deriv_le
    (fun z (_hz : z ∈ Iic (Real.log K)) => Real.differentiableAt_exp) hb
    (convex_Iic (Real.log K)) hylog hxlog
  simpa only [Real.exp_log hx, Real.exp_log hy, Real.norm_eq_abs] using hh

/-- Graph node GT-18p (GENERAL-THEORY L.1235): an explicit bound for the
outgoing log-lapse coefficient from the lapse lower bound and the C² sup bound. -/
theorem log_partialV_bound {D : Set (ℝ × ℝ)} {K m : ℝ} {Ω : ℝ × ℝ → ℝ}
    (hm : 0 < m) (hD : UniqueDiffOn ℝ D) (hΩ : ContDiffOn ℝ 1 Ω D)
    (hb : ∀ p ∈ D, |partialV D Ω p| ≤ K)
    (hl : ∀ p ∈ D, m ≤ Ω p) :
    ∀ p ∈ D, |partialV D (fun q => Real.log (Ω q)) p| ≤ K / m := by
  intro p hp
  have hpos := hm.trans_le (hl p hp)
  rw [GT03.partialV_log (hD p hp) (hΩ.differentiableOn (by norm_num) p hp) hpos.ne']
  rw [← div_eq_inv_mul, abs_div, abs_of_pos hpos]
  exact div_le_div₀ ((abs_nonneg _).trans (hb p hp)) (hb p hp) hm (hl p hp)

end CriticalCollapse.Gt18U
