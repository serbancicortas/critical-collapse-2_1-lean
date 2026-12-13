module

public import Mathlib

/-!
# FL-A: the arcsine centre representation (partial)

Source: L.1050–1056 (FL-A) and L.393–404 (GT-13(a), proof).
`A[F](t,ρ) := (1/π)∫_{−1}^{1} F(t+ρs)(1−s²)^{−1/2} ds`. Proved here: the substitution
`s = sin θ`, `A[F](t,0) = F(t)`, `∂_ρA[F](t,0) = 0`, `L₀A[F] = 0` for `ρ > 0`, and joint `C²`
regularity of `(t,ρ) ↦ A[F](t,ρ)` on `ℝ²`, for `F ∈ C²(ℝ)`. The `C^m` bound
`‖A[F]‖_{C^m(Δ)} ≤ ‖F‖_{C^m}` is not proved here (the node does not fix `Δ` or the norm of `F`).
Coordinates of the parameter are `p = (t,ρ)`.
-/

@[expose] public section

namespace CriticalCollapse.Flat

open Real Set MeasureTheory intervalIntegral Filter Topology

/-- The arcsine centre representation `A[F](t,ρ) := (1/π)∫_{−1}^{1} F(t+ρs)(1−s²)^{−1/2} ds`
(GT-13(a), L.396). -/
noncomputable def flatA (F : ℝ → ℝ) (t ρ : ℝ) : ℝ :=
  (1 / π) * ∫ s in (-1 : ℝ)..1, F (t + ρ * s) * (1 - s ^ 2) ^ (-(1 / 2 : ℝ))

/-- `sin` maps `(−π/2,π/2)` onto `(−1,1)`. -/
lemma sin_image_Ioo : sin '' Ioo (-(π / 2)) (π / 2) = Ioo (-1) 1 := by
  ext y
  constructor
  · rintro ⟨θ, hθ, rfl⟩
    constructor
    · have := Real.sin_lt_sin_of_lt_of_le_pi_div_two (le_refl (-(π / 2))) hθ.2.le hθ.1
      simpa using this
    · have := Real.sin_lt_sin_of_lt_of_le_pi_div_two hθ.1.le (le_refl (π / 2)) hθ.2
      simpa using this
  · intro hy
    refine ⟨arcsin y, ⟨Real.neg_pi_div_two_lt_arcsin.2 hy.1, Real.arcsin_lt_pi_div_two.2 hy.2⟩,
      Real.sin_arcsin hy.1.le hy.2.le⟩

/-- The substitution `s = sin θ` (GT-13(a), L.396): for any `g`,
`∫_{−1}^{1} g(s)(1−s²)^{−1/2} ds = ∫_{−π/2}^{π/2} g(sin θ) dθ`. -/
lemma integral_arcsine_weight (g : ℝ → ℝ) :
    ∫ s in (-1 : ℝ)..1, g s * (1 - s ^ 2) ^ (-(1 / 2 : ℝ)) =
      ∫ θ in (-(π / 2))..(π / 2), g (sin θ) := by
  have hpi : -(π / 2) ≤ π / 2 := by linarith [Real.pi_pos]
  rw [intervalIntegral.integral_of_le (by norm_num), intervalIntegral.integral_of_le hpi,
    integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo, ← sin_image_Ioo]
  rw [integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo
    (fun θ _ => (Real.hasDerivAt_sin θ).hasDerivWithinAt)
    (Real.injOn_sin.mono Ioo_subset_Icc_self)]
  refine setIntegral_congr_fun measurableSet_Ioo (fun θ hθ => ?_)
  have hc : 0 < cos θ := Real.cos_pos_of_mem_Ioo hθ
  have e1 : 1 - sin θ ^ 2 = cos θ ^ 2 := by rw [Real.cos_sq']
  have e2 : (cos θ ^ 2) ^ (-(1 / 2 : ℝ)) = (cos θ)⁻¹ := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hc.le]
    norm_num
    exact Real.rpow_neg_one _
  simp only [smul_eq_mul]
  rw [abs_of_pos hc, e1, e2]
  field_simp

/-- The `θ`-form `A[F](t,ρ) = (1/π)∫_{−π/2}^{π/2} F(t+ρ sin θ) dθ`. -/
lemma flatA_eq_theta (F : ℝ → ℝ) (t ρ : ℝ) :
    flatA F t ρ = (1 / π) * ∫ θ in (-(π / 2))..(π / 2), 1 * F (t + ρ * sin θ) := by
  unfold flatA
  rw [integral_arcsine_weight (fun s => F (t + ρ * s))]
  simp

/-- Differentiation under the integral for an affine argument `a θ + x e θ`. -/
lemma hasDerivAt_integral_affine {G G' : ℝ → ℝ} (hG : ∀ y, HasDerivAt G (G' y) y)
    (hG' : Continuous G') {φ a e : ℝ → ℝ} (hφ : Continuous φ) (ha : Continuous a)
    (he : Continuous e) (lo hi x₀ : ℝ) :
    HasDerivAt (fun x => ∫ θ in lo..hi, φ θ * G (a θ + x * e θ))
      (∫ θ in lo..hi, φ θ * e θ * G' (a θ + x₀ * e θ)) x₀ := by
  have hGc : Continuous G := continuous_iff_continuousAt.2 fun y => (hG y).continuousAt
  set K : Set (ℝ × ℝ) := uIcc lo hi ×ˢ Metric.closedBall x₀ 1
  have hK : IsCompact K := isCompact_uIcc.prod (isCompact_closedBall x₀ 1)
  have hcont : Continuous fun p : ℝ × ℝ => φ p.1 * e p.1 * G' (a p.1 + p.2 * e p.1) := by
    fun_prop
  obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn hcont.continuousOn
  have key := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume) (a := lo) (b := hi) (x₀ := x₀)
    (F := fun x θ => φ θ * G (a θ + x * e θ))
    (F' := fun x θ => φ θ * e θ * G' (a θ + x * e θ)) (bound := fun _ => B) (Metric.ball_mem_nhds x₀ zero_lt_one)
    (Eventually.of_forall fun x => (by fun_prop : Continuous fun θ =>
      φ θ * G (a θ + x * e θ)).aestronglyMeasurable)
    ((by fun_prop : Continuous fun θ => φ θ * G (a θ + x₀ * e θ)).intervalIntegrable _ _)
    ((by fun_prop : Continuous fun θ =>
      φ θ * e θ * G' (a θ + x₀ * e θ)).aestronglyMeasurable)
    (Eventually.of_forall fun θ hθ x hx => by
      have hmem : (θ, x) ∈ K := ⟨uIoc_subset_uIcc hθ, Metric.ball_subset_closedBall hx⟩
      exact hB (θ, x) hmem)
    intervalIntegrable_const
    (Eventually.of_forall fun θ _ x _ => by
      have h1 : HasDerivAt (fun x => a θ + x * e θ) (e θ) x := by
        simpa using ((hasDerivAt_id x).mul_const (e θ)).const_add (a θ)
      have h2 := ((hG (a θ + x * e θ)).comp x h1).const_mul (φ θ)
      exact h2.congr_deriv (by ring))
  exact key.2

/-- `∂_ρ` of a `θ`-integral `∫ φ(θ) G(t+ρ sin θ) dθ`. -/
lemma hasDerivAt_theta_rho {G G' : ℝ → ℝ} (hG : ∀ y, HasDerivAt G (G' y) y)
    (hG' : Continuous G') {φ : ℝ → ℝ} (hφ : Continuous φ) (t ρ₀ : ℝ) :
    HasDerivAt (fun ρ => ∫ θ in (-(π / 2))..(π / 2), φ θ * G (t + ρ * sin θ))
      (∫ θ in (-(π / 2))..(π / 2), (φ θ * sin θ) * G' (t + ρ₀ * sin θ)) ρ₀ :=
  hasDerivAt_integral_affine hG hG' hφ continuous_const continuous_sin _ _ ρ₀

/-- `∂_t` of a `θ`-integral `∫ φ(θ) G(t+ρ sin θ) dθ`. -/
lemma hasDerivAt_theta_t {G G' : ℝ → ℝ} (hG : ∀ y, HasDerivAt G (G' y) y)
    (hG' : Continuous G') {φ : ℝ → ℝ} (hφ : Continuous φ) (t₀ ρ : ℝ) :
    HasDerivAt (fun t => ∫ θ in (-(π / 2))..(π / 2), φ θ * G (t + ρ * sin θ))
      (∫ θ in (-(π / 2))..(π / 2), φ θ * G' (t₀ + ρ * sin θ)) t₀ := by
  have h := hasDerivAt_integral_affine hG hG' hφ (continuous_const.mul continuous_sin)
    continuous_const (-(π / 2)) (π / 2) t₀ (a := fun θ => ρ * sin θ) (e := fun _ => 1)
  have e1 : (fun x => ∫ θ in (-(π / 2))..(π / 2), φ θ * G (ρ * sin θ + x * 1)) =
      fun t => ∫ θ in (-(π / 2))..(π / 2), φ θ * G (t + ρ * sin θ) := by
    funext x
    refine intervalIntegral.integral_congr fun θ _ => ?_
    ring_nf
  have e2 : (∫ θ in (-(π / 2))..(π / 2), φ θ * 1 * G' (ρ * sin θ + t₀ * 1)) =
      ∫ θ in (-(π / 2))..(π / 2), φ θ * G' (t₀ + ρ * sin θ) := by
    refine intervalIntegral.integral_congr fun θ _ => ?_
    ring_nf
  rw [e1, e2] at h
  exact h

/-- Graph node FL-A, boundary value: `A[F]|_Γ = F`. -/
theorem flA_gamma (F : ℝ → ℝ) (t : ℝ) : flatA F t 0 = F t := by
  rw [flatA_eq_theta]
  simp only [zero_mul, add_zero, one_mul, intervalIntegral.integral_const, smul_eq_mul]
  have := Real.pi_pos
  field_simp
  ring

section C2

variable {F : ℝ → ℝ} (hF : ContDiff ℝ 2 F)
include hF

lemma flA_derivs :
    (∀ y, HasDerivAt F (deriv F y) y) ∧ (∀ y, HasDerivAt (deriv F) (deriv (deriv F) y) y) ∧
      Continuous (deriv F) ∧ Continuous (deriv (deriv F)) := by
  have h1 : ContDiff ℝ 1 (deriv F) := (contDiff_succ_iff_deriv.1 hF).2.2
  have h0 : ContDiff ℝ 0 (deriv (deriv F)) := (contDiff_succ_iff_deriv.1 h1).2.2
  refine ⟨fun y => (hF.differentiable (by norm_num) y).hasDerivAt,
    fun y => (h1.differentiable (by norm_num) y).hasDerivAt, h1.continuous, ?_⟩
  exact contDiff_zero.1 h0

/-- Graph node FL-A, Neumann value: `∂_ρA[F]|_Γ = 0`, i.e.
`ρ ↦ A[F](t,ρ)` has derivative `0` at `ρ = 0`. -/
theorem flA_drho_gamma (t : ℝ) : HasDerivAt (fun ρ => flatA F t ρ) 0 0 := by
  obtain ⟨hF1, -, hF1c, -⟩ := flA_derivs hF
  have h := (hasDerivAt_theta_rho hF1 hF1c continuous_const t 0 (φ := fun _ => 1)).const_mul
    (1 / π)
  have e : (fun ρ => flatA F t ρ) =
      fun ρ => (1 / π) * ∫ θ in (-(π / 2))..(π / 2), 1 * F (t + ρ * sin θ) := by
    funext ρ; exact flatA_eq_theta F t ρ
  rw [e]
  convert h using 1
  simp only [zero_mul, add_zero, one_mul]
  rw [intervalIntegral.integral_mul_const, integral_sin]
  simp

/-- Graph node FL-A, the equation (GT-13(a) L.401–404):
`L₀A[F] = ∂_ρ²A + ρ⁻¹∂_ρA − ∂_t²A = 0` for `ρ > 0`, the partial derivatives being the
derivatives of the sections `ρ ↦ A[F](t,ρ)` and `t ↦ A[F](t,ρ)`. -/
theorem flA_L0 (t ρ : ℝ) (hρ : 0 < ρ) :
    deriv (fun r => deriv (fun r' => flatA F t r') r) ρ +
        ρ⁻¹ * deriv (fun r => flatA F t r) ρ -
      deriv (fun s => deriv (fun s' => flatA F s' ρ) s) t = 0 := by
  obtain ⟨hF1, hF2, hF1c, hF2c⟩ := flA_derivs hF
  set F' := deriv F
  set F'' := deriv (deriv F)
  set I : (ℝ → ℝ) → (ℝ → ℝ) → ℝ → ℝ → ℝ :=
    fun φ G t ρ => ∫ θ in (-(π / 2))..(π / 2), φ θ * G (t + ρ * sin θ) with hI
  have hA : ∀ t ρ, flatA F t ρ = (1 / π) * I (fun _ => 1) F t ρ :=
    fun t ρ => flatA_eq_theta F t ρ
  -- first and second `ρ`-derivatives
  have hAρ : ∀ r, deriv (fun r' => flatA F t r') r = (1 / π) * I (fun θ => 1 * sin θ) F' t r := by
    intro r
    have h := (hasDerivAt_theta_rho hF1 hF1c continuous_const t r (φ := fun _ => 1)).const_mul
      (1 / π)
    have e : (fun r' => flatA F t r') = fun r' => (1 / π) * I (fun _ => 1) F t r' := by
      funext r'; exact hA t r'
    rw [e]; exact h.deriv
  have hAρρ : deriv (fun r => deriv (fun r' => flatA F t r') r) ρ =
      (1 / π) * I (fun θ => 1 * sin θ * sin θ) F'' t ρ := by
    have h := (hasDerivAt_theta_rho hF2 hF2c (continuous_const.mul continuous_sin) t ρ
      (φ := fun θ => 1 * sin θ)).const_mul (1 / π)
    have e : (fun r => deriv (fun r' => flatA F t r') r) =
        fun r => (1 / π) * I (fun θ => 1 * sin θ) F' t r := by
      funext r; exact hAρ r
    rw [e]; exact h.deriv
  -- first and second `t`-derivatives
  have hAt : ∀ s, deriv (fun s' => flatA F s' ρ) s = (1 / π) * I (fun _ => 1) F' s ρ := by
    intro s
    have h := (hasDerivAt_theta_t hF1 hF1c continuous_const s ρ (φ := fun _ => 1)).const_mul
      (1 / π)
    have e : (fun s' => flatA F s' ρ) = fun s' => (1 / π) * I (fun _ => 1) F s' ρ := by
      funext s'; exact hA s' ρ
    rw [e]; exact h.deriv
  have hAtt : deriv (fun s => deriv (fun s' => flatA F s' ρ) s) t =
      (1 / π) * I (fun _ => 1) F'' t ρ := by
    have h := (hasDerivAt_theta_t hF2 hF2c continuous_const t ρ (φ := fun _ => 1)).const_mul
      (1 / π)
    have e : (fun s => deriv (fun s' => flatA F s' ρ) s) =
        fun s => (1 / π) * I (fun _ => 1) F' s ρ := by
      funext s; exact hAt s
    rw [e]; exact h.deriv
  rw [hAρρ, hAρ ρ, hAtt]
  -- integration by parts: `ρ ∫ cos²θ F''(t+ρ sin θ) = ∫ sin θ F'(t+ρ sin θ)`
  have hibp : (∫ θ in (-(π / 2))..(π / 2), cos θ * (F'' (t + ρ * sin θ) * (ρ * cos θ))) =
      ∫ θ in (-(π / 2))..(π / 2), sin θ * F' (t + ρ * sin θ) := by
    have hv : ∀ θ ∈ uIcc (-(π / 2)) (π / 2),
        HasDerivAt (fun θ => F' (t + ρ * sin θ)) (F'' (t + ρ * sin θ) * (ρ * cos θ)) θ :=
      fun θ _ => (hF2 _).comp θ (((Real.hasDerivAt_sin θ).const_mul ρ).const_add t)
    have h := intervalIntegral.integral_mul_deriv_eq_deriv_mul
      (fun θ _ => Real.hasDerivAt_cos θ) hv
      ((continuous_neg.comp continuous_sin).intervalIntegrable _ _)
      ((by fun_prop : Continuous fun θ => F'' (t + ρ * sin θ) * (ρ * cos θ)).intervalIntegrable
        _ _)
    rw [h]
    simp only [Real.cos_pi_div_two, Real.cos_neg, zero_mul, sub_zero, zero_sub]
    rw [← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_congr fun θ _ => ?_
    ring
  have hint : ∀ φ : ℝ → ℝ, Continuous φ → ∀ G : ℝ → ℝ, Continuous G →
      IntervalIntegrable (fun θ => φ θ * G (t + ρ * sin θ)) volume (-(π / 2)) (π / 2) :=
    fun φ hφ G hG => (by fun_prop : Continuous fun θ => φ θ * G (t + ρ * sin θ)).intervalIntegrable _ _
  have hcomb : I (fun θ => 1 * sin θ * sin θ) F'' t ρ - I (fun _ => 1) F'' t ρ =
      -(ρ⁻¹ * ∫ θ in (-(π / 2))..(π / 2), cos θ * (F'' (t + ρ * sin θ) * (ρ * cos θ))) := by
    simp only [hI]
    rw [← intervalIntegral.integral_sub (hint _ (by fun_prop) _ hF2c)
      (hint _ continuous_const _ hF2c), ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_congr fun θ _ => ?_
    have hs : sin θ ^ 2 + cos θ ^ 2 = 1 := Real.sin_sq_add_cos_sq θ
    have hρ' : ρ⁻¹ * ρ = 1 := inv_mul_cancel₀ hρ.ne'
    linear_combination (F'' (t + ρ * sin θ)) * hs + (F'' (t + ρ * sin θ) * cos θ ^ 2) * hρ'
  have hsin : I (fun θ => 1 * sin θ) F' t ρ =
      ∫ θ in (-(π / 2))..(π / 2), sin θ * F' (t + ρ * sin θ) := by
    simp only [hI, one_mul]
  rw [hibp] at hcomb
  rw [hsin]
  have : (1 / π) * I (fun θ => 1 * sin θ * sin θ) F'' t ρ - (1 / π) * I (fun _ => 1) F'' t ρ =
      (1 / π) * (-(ρ⁻¹ * ∫ θ in (-(π / 2))..(π / 2), sin θ * F' (t + ρ * sin θ))) := by
    rw [← mul_sub, hcomb]
  linear_combination this

end C2

/-- The linear map `(t,ρ) ↦ t + ρ sin θ`. -/
noncomputable def thetaCLM (θ : ℝ) : ℝ × ℝ →L[ℝ] ℝ :=
  ContinuousLinearMap.fst ℝ ℝ ℝ + sin θ • ContinuousLinearMap.snd ℝ ℝ ℝ

lemma thetaCLM_apply (θ : ℝ) (p : ℝ × ℝ) : thetaCLM θ p = p.1 + p.2 * sin θ := by
  simp [thetaCLM]; ring

lemma continuous_thetaCLM : Continuous thetaCLM := by
  unfold thetaCLM
  exact continuous_const.add (continuous_sin.smul continuous_const)

/-- Fréchet differentiation under the integral in the parameter `p = (t,ρ)`. -/
lemma hasFDerivAt_theta2 {G G' : ℝ → ℝ} (hG : ∀ y, HasDerivAt G (G' y) y)
    (hG' : Continuous G') {φ : ℝ → ℝ} (hφ : Continuous φ) (lo hi : ℝ) (p₀ : ℝ × ℝ) :
    HasFDerivAt (fun p : ℝ × ℝ => ∫ θ in lo..hi, φ θ * G (p.1 + p.2 * sin θ))
      (∫ θ in lo..hi, (φ θ * G' (p₀.1 + p₀.2 * sin θ)) • thetaCLM θ) p₀ := by
  have hGc : Continuous G := continuous_iff_continuousAt.2 fun y => (hG y).continuousAt
  set K : Set (ℝ × (ℝ × ℝ)) := uIcc lo hi ×ˢ Metric.closedBall p₀ 1
  have hK : IsCompact K := isCompact_uIcc.prod (isCompact_closedBall p₀ 1)
  have hcont : Continuous fun q : ℝ × (ℝ × ℝ) =>
      (φ q.1 * G' (q.2.1 + q.2.2 * sin q.1)) • thetaCLM q.1 :=
    ((hφ.comp continuous_fst).mul (hG'.comp (by fun_prop))).smul
      (continuous_thetaCLM.comp continuous_fst)
  obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn hcont.continuousOn
  refine intervalIntegral.hasFDerivAt_integral_of_dominated_of_fderiv_le
    (μ := volume) (bound := fun _ => B)
    (F := fun p θ => φ θ * G (p.1 + p.2 * sin θ))
    (F' := fun p θ => (φ θ * G' (p.1 + p.2 * sin θ)) • thetaCLM θ)
    (Metric.ball_mem_nhds p₀ zero_lt_one)
    (Eventually.of_forall fun p => (by fun_prop : Continuous fun θ =>
      φ θ * G (p.1 + p.2 * sin θ)).aestronglyMeasurable)
    ((by fun_prop : Continuous fun θ => φ θ * G (p₀.1 + p₀.2 * sin θ)).intervalIntegrable _ _)
    (((by fun_prop : Continuous fun θ => φ θ * G' (p₀.1 + p₀.2 * sin θ)).smul
      continuous_thetaCLM).aestronglyMeasurable)
    (Eventually.of_forall fun θ hθ p hp => ?_) intervalIntegrable_const
    (Eventually.of_forall fun θ _ p _ => ?_)
  · exact hB (θ, p) ⟨uIoc_subset_uIcc hθ, Metric.ball_subset_closedBall hp⟩
  · have hin : HasFDerivAt (fun p : ℝ × ℝ => p.1 + p.2 * sin θ) (thetaCLM θ) p := by
      have := (thetaCLM θ).hasFDerivAt (x := p)
      convert this using 1
      funext q; rw [thetaCLM_apply]
    have h2 := ((hG (p.1 + p.2 * sin θ)).comp_hasFDerivAt p hin).const_mul (φ θ)
    exact h2.congr_fderiv (smul_smul _ _ _)

lemma theta2_deriv_eq {G' φ : ℝ → ℝ} (hG' : Continuous G') (hφ : Continuous φ) (lo hi : ℝ)
    (p : ℝ × ℝ) :
    (∫ θ in lo..hi, (φ θ * G' (p.1 + p.2 * sin θ)) • thetaCLM θ) =
      (∫ θ in lo..hi, φ θ * G' (p.1 + p.2 * sin θ)) • ContinuousLinearMap.fst ℝ ℝ ℝ +
        (∫ θ in lo..hi, (φ θ * sin θ) * G' (p.1 + p.2 * sin θ)) •
          ContinuousLinearMap.snd ℝ ℝ ℝ := by
  have e : ∀ θ, (φ θ * G' (p.1 + p.2 * sin θ)) • thetaCLM θ =
      (φ θ * G' (p.1 + p.2 * sin θ)) • ContinuousLinearMap.fst ℝ ℝ ℝ +
        ((φ θ * sin θ) * G' (p.1 + p.2 * sin θ)) • ContinuousLinearMap.snd ℝ ℝ ℝ := by
    intro θ
    simp only [thetaCLM, smul_add, smul_smul]
    congr 2; ring
  simp only [e]
  rw [intervalIntegral.integral_add, intervalIntegral.integral_smul_const,
    intervalIntegral.integral_smul_const]
  · exact ((by fun_prop : Continuous fun θ => φ θ * G' (p.1 + p.2 * sin θ)).smul
      continuous_const).intervalIntegrable _ _
  · exact ((by fun_prop : Continuous fun θ => (φ θ * sin θ) * G' (p.1 + p.2 * sin θ)).smul
      continuous_const).intervalIntegrable _ _

/-- `C¹` regularity of a `θ`-integral in `p = (t,ρ)` for `G ∈ C¹`. -/
lemma contDiff_one_theta {G G' : ℝ → ℝ} (hG : ∀ y, HasDerivAt G (G' y) y)
    (hG' : Continuous G') {φ : ℝ → ℝ} (hφ : Continuous φ) (lo hi : ℝ) :
    ContDiff ℝ 1 (fun p : ℝ × ℝ => ∫ θ in lo..hi, φ θ * G (p.1 + p.2 * sin θ)) := by
  rw [show (1 : WithTop ℕ∞) = ((0 : ℕ) : WithTop ℕ∞) + 1 by norm_num,
    contDiff_succ_iff_hasFDerivAt]
  refine ⟨fun p => (∫ θ in lo..hi, φ θ * G' (p.1 + p.2 * sin θ)) • ContinuousLinearMap.fst ℝ ℝ ℝ +
        (∫ θ in lo..hi, (φ θ * sin θ) * G' (p.1 + p.2 * sin θ)) • ContinuousLinearMap.snd ℝ ℝ ℝ,
    ?_, fun p => ?_⟩
  · rw [Nat.cast_zero, contDiff_zero]
    have c1 : Continuous fun p : ℝ × ℝ => ∫ θ in lo..hi, φ θ * G' (p.1 + p.2 * sin θ) :=
      intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
        (by fun_prop) lo hi
    have c2 : Continuous fun p : ℝ × ℝ =>
        ∫ θ in lo..hi, (φ θ * sin θ) * G' (p.1 + p.2 * sin θ) :=
      intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
        (by fun_prop) lo hi
    exact (c1.smul continuous_const).add (c2.smul continuous_const)
  · dsimp only
    rw [← theta2_deriv_eq hG' hφ]
    exact hasFDerivAt_theta2 hG hG' hφ lo hi p

/-- Graph node FL-A, regularity clause (GT-13(a) L.401): for
`F ∈ C²(ℝ)`, `(t,ρ) ↦ A[F](t,ρ)` is `C²` on all of `ℝ²` (in particular it extends `C²` up to
`Γ = {ρ = 0}`). -/
theorem flA_C2 {F : ℝ → ℝ} (hF : ContDiff ℝ 2 F) :
    ContDiff ℝ 2 (fun p : ℝ × ℝ => flatA F p.1 p.2) := by
  obtain ⟨hF1, hF2, hF1c, hF2c⟩ := flA_derivs hF
  have e : (fun p : ℝ × ℝ => flatA F p.1 p.2) =
      fun p => (1 / π) * ∫ θ in (-(π / 2))..(π / 2), 1 * F (p.1 + p.2 * sin θ) := by
    funext p; exact flatA_eq_theta F p.1 p.2
  rw [e]
  refine contDiff_const.mul ?_
  rw [show (2 : WithTop ℕ∞) = ((1 : ℕ) : WithTop ℕ∞) + 1 by norm_num,
    contDiff_succ_iff_hasFDerivAt]
  refine ⟨fun p => (∫ θ in (-(π / 2))..(π / 2), 1 * deriv F (p.1 + p.2 * sin θ)) •
        ContinuousLinearMap.fst ℝ ℝ ℝ +
      (∫ θ in (-(π / 2))..(π / 2), (1 * sin θ) * deriv F (p.1 + p.2 * sin θ)) •
        ContinuousLinearMap.snd ℝ ℝ ℝ, ?_, fun p => ?_⟩
  · rw [Nat.cast_one]
    exact ((contDiff_one_theta hF2 hF2c continuous_const _ _).smul contDiff_const).add
      ((contDiff_one_theta hF2 hF2c (continuous_const.mul continuous_sin) _ _).smul
        contDiff_const)
  · dsimp only
    rw [← theta2_deriv_eq hF1c continuous_const]
    exact hasFDerivAt_theta2 hF1 hF1c continuous_const _ _ p


end CriticalCollapse.Flat
