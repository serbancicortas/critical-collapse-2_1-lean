module

public import CriticalCollapse.Proofs.Abel.Legendre
public import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# GT-CT-P2: the Legendre ODE for `P_{-1/2}`

Source: §2.1, GT-CT-P2, L.169–179.
`P = legendreP` is the Laplace-form definition (`CriticalCollapse.Proofs.Abel.Legendre`,
GT-CT-P1). For `z > 1` the ODE is obtained by differentiating twice under the integral sign
(L.172) and integrating the pointwise identity of L.173–176 in `θ` (L.178); it is extended to
`z = 1` by continuity, using the analytic extension `legendrePExt` of GT-CT-P1 (L.179).
Derivatives of `P` on `[1, ∞)` are within-domain derivatives (`derivWithin … (Ici 1)`;
one-sided at `z = 1`).
-/

@[expose] public section

namespace CriticalCollapse.Legendre

open Real Set MeasureTheory intervalIntegral Filter Topology CriticalCollapse.Abel

/-- Helper: differentiation under `∫_a^b` when the `z`-derivative is jointly continuous on
`U × ℝ`, `U` open (dominated by its maximum on a compact neighbourhood). -/
theorem hasDerivAt_integral_of_continuousOn {F F' : ℝ → ℝ → ℝ} {U : Set ℝ} (hU : IsOpen U)
    {a b : ℝ} (hab : a ≤ b)
    (hFc : ContinuousOn (Function.uncurry F) (U ×ˢ univ))
    (hF'c : ContinuousOn (Function.uncurry F') (U ×ˢ univ))
    (hd : ∀ z ∈ U, ∀ θ, HasDerivAt (fun y => F y θ) (F' z θ) z) {z₀ : ℝ} (hz₀ : z₀ ∈ U) :
    HasDerivAt (fun z => ∫ θ in a..b, F z θ) (∫ θ in a..b, F' z₀ θ) z₀ := by
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 hU z₀ hz₀
  have hK : IsCompact (Metric.closedBall z₀ (δ / 2) ×ˢ Icc a b) :=
    (isCompact_closedBall _ _).prod isCompact_Icc
  have hKU : Metric.closedBall z₀ (δ / 2) ×ˢ Icc a b ⊆ U ×ˢ univ := by
    intro p hp
    exact ⟨hball (Metric.closedBall_subset_ball (by linarith) hp.1), trivial⟩
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn (hF'c.mono hKU)
  have hsec : ∀ {G : ℝ → ℝ → ℝ}, ContinuousOn (Function.uncurry G) (U ×ˢ univ) →
      ∀ z ∈ U, Continuous (G z) := by
    intro G hG z hz
    have := hG.comp_continuous (Continuous.prodMk continuous_const continuous_id)
      (fun θ => ⟨hz, trivial⟩)
    exact this
  refine (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le (bound := fun _ => C)
    (Metric.ball_mem_nhds z₀ (half_pos hδ)) ?_ ?_ ?_ ?_ ?_ ?_).2
  · filter_upwards [hU.mem_nhds hz₀] with z hz
    exact (hsec hFc z hz).aestronglyMeasurable
  · exact (hsec hFc z₀ hz₀).intervalIntegrable _ _
  · exact (hsec hF'c z₀ hz₀).aestronglyMeasurable
  · refine Eventually.of_forall fun θ hθ x hx => ?_
    have hθ' : θ ∈ Icc a b := by
      rw [uIoc_of_le hab] at hθ; exact ⟨hθ.1.le, hθ.2⟩
    exact hC (x, θ) ⟨Metric.ball_subset_closedBall hx, hθ'⟩
  · exact intervalIntegrable_const
  · exact Eventually.of_forall fun θ _ x hx =>
      hd x (hball (Metric.ball_subset_ball (by linarith) hx)) θ

/-! ### The integrand and its `z`-derivatives (L.152, L.174) -/

/-- The Laplace integrand `h(z,θ)^{-1/2}`, `h = z + √(z²−1) cos θ`; `legendreP z = (1/π) ∫₀^π lgF z θ dθ` by definition. -/
noncomputable def lgF (z θ : ℝ) : ℝ := (z + √(z ^ 2 - 1) * cos θ) ^ (-(1 / 2 : ℝ))

/-- `h_z = (q + z cos θ)/q = 1 + z cos θ / q` (L.174). -/
noncomputable def lgHz (z θ : ℝ) : ℝ := 1 + z * cos θ / √(z ^ 2 - 1)

/-- `h_zz = −cos θ / q³` (L.174). -/
noncomputable def lgHzz (z θ : ℝ) : ℝ := -cos θ / √(z ^ 2 - 1) ^ 3

/-- `∂_z(h^ν) = ν h^{ν−1} h_z`, `ν = −1/2`. -/
noncomputable def lgF1 (z θ : ℝ) : ℝ :=
  -(1 / 2) * (z + √(z ^ 2 - 1) * cos θ) ^ (-(3 / 2 : ℝ)) * lgHz z θ

/-- `∂_z²(h^ν) = ν(ν−1) h^{ν−2} h_z² + ν h^{ν−1} h_zz`, `ν = −1/2`. -/
noncomputable def lgF2 (z θ : ℝ) : ℝ :=
  (3 / 4) * (z + √(z ^ 2 - 1) * cos θ) ^ (-(5 / 2 : ℝ)) * lgHz z θ ^ 2 +
    -(1 / 2) * (z + √(z ^ 2 - 1) * cos θ) ^ (-(3 / 2 : ℝ)) * lgHzz z θ

lemma lg_q_facts {z : ℝ} (hz : 1 ≤ z) :
    0 ≤ √(z ^ 2 - 1) ∧ √(z ^ 2 - 1) ^ 2 = z ^ 2 - 1 ∧ √(z ^ 2 - 1) < z := by
  have h0 : 0 ≤ z ^ 2 - 1 := by nlinarith
  have hq2 := Real.sq_sqrt h0
  have hq0 := Real.sqrt_nonneg (z ^ 2 - 1)
  exact ⟨hq0, hq2, by nlinarith⟩

lemma lg_h_pos {z : ℝ} (hz : 1 ≤ z) (θ : ℝ) : 0 < z + √(z ^ 2 - 1) * cos θ := by
  obtain ⟨hq0, -, hqz⟩ := lg_q_facts hz
  have h1 : -1 ≤ cos θ := neg_one_le_cos θ
  have h2 : cos θ ≤ 1 := cos_le_one θ
  nlinarith

lemma lg_q_pos {z : ℝ} (hz : 1 < z) : 0 < √(z ^ 2 - 1) :=
  Real.sqrt_pos.2 (by nlinarith)

lemma hasDerivAt_lgQ {z : ℝ} (hz : 1 < z) :
    HasDerivAt (fun y => √(y ^ 2 - 1)) (z / √(z ^ 2 - 1)) z := by
  have hne : z ^ 2 - 1 ≠ 0 := by nlinarith
  have := ((hasDerivAt_pow 2 z).sub_const 1).sqrt hne
  convert this using 1
  have hq := lg_q_pos hz
  field_simp
  norm_num
  ring

lemma hasDerivAt_lgH {z : ℝ} (hz : 1 < z) (θ : ℝ) :
    HasDerivAt (fun y => y + √(y ^ 2 - 1) * cos θ) (lgHz z θ) z := by
  have := (hasDerivAt_id z).add ((hasDerivAt_lgQ hz).mul_const (cos θ))
  convert this using 1
  · rfl
  simp only [lgHz]
  ring

lemma hasDerivAt_lgHz {z : ℝ} (hz : 1 < z) (θ : ℝ) :
    HasDerivAt (fun y => lgHz y θ) (lgHzz z θ) z := by
  have hq := lg_q_pos hz
  have := (((hasDerivAt_id z).mul_const (cos θ)).div (hasDerivAt_lgQ hz) hq.ne').const_add 1
  convert this using 1
  · rfl
  obtain ⟨-, hq2, -⟩ := lg_q_facts hz.le
  set q := √(z ^ 2 - 1)
  simp only [lgHzz, id]
  have e : q ^ 2 - (z ^ 2 - 1) = 0 := by rw [hq2]; ring
  have key : -cos θ / q ^ 3 - (1 * cos θ * q - z * cos θ * (z / q)) / q ^ 2 =
      (-cos θ / q ^ 3) * (q ^ 2 - (z ^ 2 - 1)) := by
    field_simp
    ring
  rw [e, mul_zero, sub_eq_zero] at key
  exact key

lemma hasDerivAt_lgF {z : ℝ} (hz : 1 < z) (θ : ℝ) :
    HasDerivAt (fun y => lgF y θ) (lgF1 z θ) z := by
  have := (hasDerivAt_lgH hz θ).rpow_const (p := -(1 / 2 : ℝ)) (Or.inl (lg_h_pos hz.le θ).ne')
  convert this using 1
  · rfl
  rw [show (-(1 / 2 : ℝ)) - 1 = -(3 / 2) by norm_num, lgF1]
  ring

lemma hasDerivAt_lgF1 {z : ℝ} (hz : 1 < z) (θ : ℝ) :
    HasDerivAt (fun y => lgF1 y θ) (lgF2 z θ) z := by
  have h1 := (hasDerivAt_lgH hz θ).rpow_const (p := -(3 / 2 : ℝ)) (Or.inl (lg_h_pos hz.le θ).ne')
  have := (h1.const_mul (-(1 / 2 : ℝ))).mul (hasDerivAt_lgHz hz θ)
  convert this using 1
  · rfl
  rw [show (-(3 / 2 : ℝ)) - 1 = -(5 / 2) by norm_num, lgF2]
  ring

/-! ### Joint continuity on `(1,∞) × ℝ` -/

lemma continuous_lgBase : Continuous fun p : ℝ × ℝ => p.1 + √(p.1 ^ 2 - 1) * cos p.2 := by
  fun_prop

lemma continuous_lgQ : Continuous fun p : ℝ × ℝ => √(p.1 ^ 2 - 1) := by
  fun_prop

lemma continuousAt_lgBase_rpow (r : ℝ) {p : ℝ × ℝ} (hp : 1 < p.1) :
    ContinuousAt (fun p : ℝ × ℝ => (p.1 + √(p.1 ^ 2 - 1) * cos p.2) ^ r) p :=
  continuous_lgBase.continuousAt.rpow_const (Or.inl (lg_h_pos hp.le p.2).ne')

lemma continuousAt_lgHz {p : ℝ × ℝ} (hp : 1 < p.1) :
    ContinuousAt (fun p : ℝ × ℝ => lgHz p.1 p.2) p :=
  continuousAt_const.add ((by fun_prop : Continuous fun p : ℝ × ℝ => p.1 * cos p.2).continuousAt.div
    continuous_lgQ.continuousAt (lg_q_pos hp).ne')

lemma continuousAt_lgHzz {p : ℝ × ℝ} (hp : 1 < p.1) :
    ContinuousAt (fun p : ℝ × ℝ => lgHzz p.1 p.2) p :=
  (by fun_prop : Continuous fun p : ℝ × ℝ => -cos p.2).continuousAt.div
    (continuous_lgQ.pow 3).continuousAt (pow_ne_zero 3 (lg_q_pos hp).ne')

lemma continuousOn_lgF : ContinuousOn (Function.uncurry lgF) (Ioi 1 ×ˢ univ) :=
  fun _p hp => (continuousAt_lgBase_rpow (-(1 / 2)) hp.1).continuousWithinAt

lemma continuousOn_lgF1 : ContinuousOn (Function.uncurry lgF1) (Ioi 1 ×ˢ univ) := fun _p hp =>
  ((continuousAt_const.mul (continuousAt_lgBase_rpow (-(3 / 2)) hp.1)).mul
    (continuousAt_lgHz hp.1)).continuousWithinAt

lemma continuousOn_lgF2 : ContinuousOn (Function.uncurry lgF2) (Ioi 1 ×ˢ univ) := fun _p hp =>
  (((continuousAt_const.mul (continuousAt_lgBase_rpow (-(5 / 2)) hp.1)).mul
    ((continuousAt_lgHz hp.1).pow 2)).add
    ((continuousAt_const.mul (continuousAt_lgBase_rpow (-(3 / 2)) hp.1)).mul
      (continuousAt_lgHzz hp.1))).continuousWithinAt

lemma continuous_section {G : ℝ → ℝ → ℝ} (hG : ContinuousOn (Function.uncurry G) (Ioi 1 ×ˢ univ))
    {z : ℝ} (hz : 1 < z) : Continuous (G z) :=
  hG.comp_continuous (Continuous.prodMk continuous_const continuous_id) (fun _ => ⟨hz, trivial⟩)

/-! ### The pointwise identity (L.173–176) and its `θ`-integral (L.178) -/

/-- Helper: the algebraic core of L.173–176 (`w = h^{−5/2}`, `h^{−3/2} = h w`,
`h^{−1/2} = h² w`, `c = cos θ`, `s = sin θ`). -/
lemma lg_alg {z q c s w : ℝ} (hq : q ≠ 0) (hq2 : q ^ 2 = z ^ 2 - 1) (hsc : s ^ 2 + c ^ 2 = 1) :
    (1 - z ^ 2) * ((3 / 4) * w * (1 + z * c / q) ^ 2 +
        -(1 / 2) * ((z + q * c) * w) * (-c / q ^ 3)) -
      2 * z * (-(1 / 2) * ((z + q * c) * w) * (1 + z * c / q)) -
      (1 / 4) * ((z + q * c) ^ 2 * w) =
    (c * ((z + q * c) * w) + s * (q * -s * (-(3 / 2)) * w)) / (2 * q) := by
  have e1 : q ^ 2 - (z ^ 2 - 1) = 0 := by rw [hq2]; ring
  have e2 : s ^ 2 + c ^ 2 - 1 = 0 := by rw [hsc]; ring
  have key : ((1 - z ^ 2) * ((3 / 4) * w * (1 + z * c / q) ^ 2 +
        -(1 / 2) * ((z + q * c) * w) * (-c / q ^ 3)) -
      2 * z * (-(1 / 2) * ((z + q * c) * w) * (1 + z * c / q)) -
      (1 / 4) * ((z + q * c) ^ 2 * w)) -
      (c * ((z + q * c) * w) + s * (q * -s * (-(3 / 2)) * w)) / (2 * q) =
      c * w * (-c * q ^ 3 + 3 * c * q * z ^ 2 + 2 * c * q + 2 * q ^ 2 * z + 2 * z) / (4 * q ^ 3) *
        (q ^ 2 - (z ^ 2 - 1)) + (-(3 / 4) * w) * (s ^ 2 + c ^ 2 - 1) := by
    field_simp
    ring
  rw [e1, e2, mul_zero, mul_zero, add_zero, sub_eq_zero] at key
  exact key

/-- The `θ`-antiderivative `G = −(ν/q) sin θ h^{ν−1} = sin θ · h^{−3/2}/(2q)` (L.175). -/
noncomputable def lgG (z θ : ℝ) : ℝ :=
  sin θ * (z + √(z ^ 2 - 1) * cos θ) ^ (-(3 / 2 : ℝ)) / (2 * √(z ^ 2 - 1))

/-- `∂_θ G` (L.176). -/
noncomputable def lgGθ (z θ : ℝ) : ℝ :=
  (cos θ * (z + √(z ^ 2 - 1) * cos θ) ^ (-(3 / 2 : ℝ)) +
    sin θ * (√(z ^ 2 - 1) * -sin θ * (-(3 / 2)) *
      (z + √(z ^ 2 - 1) * cos θ) ^ (-(5 / 2 : ℝ)))) / (2 * √(z ^ 2 - 1))

lemma hasDerivAt_lgG {z : ℝ} (hz : 1 ≤ z) (θ : ℝ) :
    HasDerivAt (fun t => lgG z t) (lgGθ z θ) θ := by
  have hH : HasDerivAt (fun t => z + √(z ^ 2 - 1) * cos t) (√(z ^ 2 - 1) * -sin θ) θ :=
    ((hasDerivAt_cos θ).const_mul _).const_add z
  have := ((hasDerivAt_sin θ).mul
    (hH.rpow_const (p := -(3 / 2 : ℝ)) (Or.inl (lg_h_pos hz θ).ne'))).div_const
      (2 * √(z ^ 2 - 1))
  convert this using 1
  · rfl
  rw [show (-(3 / 2 : ℝ)) - 1 = -(5 / 2) by norm_num, lgGθ]

/-- The pointwise identity of L.173–176 with `ν = −1/2`:
`(1−z²)∂_z²(h^ν) − 2z∂_z(h^ν) + ν(ν+1)h^ν = ∂_θ[−(ν/q) sin θ h^{ν−1}]`, `z > 1`. -/
lemma lg_pointwise {z : ℝ} (hz : 1 < z) (θ : ℝ) :
    (1 - z ^ 2) * lgF2 z θ - 2 * z * lgF1 z θ - (1 / 4) * lgF z θ = lgGθ z θ := by
  obtain ⟨-, hq2, -⟩ := lg_q_facts hz.le
  have hq := lg_q_pos hz
  have hh := lg_h_pos hz.le θ
  set q := √(z ^ 2 - 1)
  set h := z + q * cos θ with hhdef
  have r1 : h ^ (-(1 / 2 : ℝ)) = h ^ 2 * h ^ (-(5 / 2 : ℝ)) := by
    have := Real.rpow_add hh (2 : ℝ) (-(5 / 2))
    rw [show (2 : ℝ) + -(5 / 2) = -(1 / 2) by norm_num, Real.rpow_two] at this
    exact this
  have r2 : h ^ (-(3 / 2 : ℝ)) = h * h ^ (-(5 / 2 : ℝ)) := by
    have := Real.rpow_add hh (1 : ℝ) (-(5 / 2))
    rw [show (1 : ℝ) + -(5 / 2) = -(3 / 2) by norm_num, Real.rpow_one] at this
    exact this
  simp only [lgF2, lgF1, lgF, lgGθ, lgHz, lgHzz]
  rw [← hhdef, r1, r2, hhdef]
  have := lg_alg (z := z) (c := cos θ) (s := sin θ) (w := h ^ (-(5 / 2 : ℝ))) hq.ne' hq2
    (sin_sq_add_cos_sq θ)
  rw [hhdef] at this
  linear_combination this

lemma integral_lgGθ {z : ℝ} (hz : 1 < z) : ∫ θ in (0 : ℝ)..π, lgGθ z θ = 0 := by
  have hcont : Continuous (lgGθ z) := by
    have : lgGθ z = fun θ => (1 - z ^ 2) * lgF2 z θ - 2 * z * lgF1 z θ - (1 / 4) * lgF z θ :=
      funext fun θ => (lg_pointwise hz θ).symm
    rw [this]
    have h0 := continuous_section continuousOn_lgF hz
    have h1 := continuous_section continuousOn_lgF1 hz
    have h2 := continuous_section continuousOn_lgF2 hz
    fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun θ _ => hasDerivAt_lgG hz.le θ)
    (hcont.intervalIntegrable _ _)]
  simp [lgG, sin_pi]

/-! ### The ODE on `(1, ∞)` -/

/-- `P′` on `(1,∞)` as a parametric integral. -/
noncomputable def lgP1 (z : ℝ) : ℝ := (1 / π) * ∫ θ in (0 : ℝ)..π, lgF1 z θ

/-- `P″` on `(1,∞)` as a parametric integral. -/
noncomputable def lgP2 (z : ℝ) : ℝ := (1 / π) * ∫ θ in (0 : ℝ)..π, lgF2 z θ

lemma hasDerivAt_legendreP {z : ℝ} (hz : 1 < z) : HasDerivAt legendreP (lgP1 z) z :=
  (hasDerivAt_integral_of_continuousOn isOpen_Ioi pi_pos.le continuousOn_lgF continuousOn_lgF1
    (fun _ hy θ => hasDerivAt_lgF hy θ) hz).const_mul (1 / π)

lemma hasDerivAt_lgP1 {z : ℝ} (hz : 1 < z) : HasDerivAt lgP1 (lgP2 z) z :=
  (hasDerivAt_integral_of_continuousOn isOpen_Ioi pi_pos.le continuousOn_lgF1 continuousOn_lgF2
    (fun _ hy θ => hasDerivAt_lgF1 hy θ) hz).const_mul (1 / π)

lemma lg_ode_gt {z : ℝ} (hz : 1 < z) :
    (1 - z ^ 2) * lgP2 z - 2 * z * lgP1 z - (1 / 4) * legendreP z = 0 := by
  have h0 := (continuous_section continuousOn_lgF hz).intervalIntegrable (μ := volume) 0 π
  have h1 := (continuous_section continuousOn_lgF1 hz).intervalIntegrable (μ := volume) 0 π
  have h2 := (continuous_section continuousOn_lgF2 hz).intervalIntegrable (μ := volume) 0 π
  have hI : ∫ θ in (0 : ℝ)..π, lgGθ z θ =
      (1 - z ^ 2) * (∫ θ in (0 : ℝ)..π, lgF2 z θ) - 2 * z * (∫ θ in (0 : ℝ)..π, lgF1 z θ) -
        (1 / 4) * ∫ θ in (0 : ℝ)..π, lgF z θ := by
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_sub
        ((h2.const_mul _)) (h1.const_mul _),
      ← intervalIntegral.integral_sub ((h2.const_mul _).sub (h1.const_mul _)) (h0.const_mul _)]
    exact intervalIntegral.integral_congr fun θ _ => (lg_pointwise hz θ).symm
  rw [integral_lgGθ hz] at hI
  have hP : legendreP z = (1 / π) * ∫ θ in (0 : ℝ)..π, lgF z θ := rfl
  rw [lgP2, lgP1, hP]
  linear_combination (-(1 / π)) * hI

/-! ### Extension to `z = 1` (L.179) and the node statement -/

lemma one_le_mem_Ioi {z : ℝ} (hz : 1 ≤ z) : z ∈ Ioi ((2 : ℝ) ^ (-(1 / 2 : ℝ))) :=
  gtCtP1_legendre.1 hz

lemma legendrePExt_eventuallyEq {z : ℝ} (hz : 1 < z) : legendrePExt =ᶠ[𝓝 z] legendreP := by
  filter_upwards [Ioi_mem_nhds hz] with y hy
  exact (legendreP_eq_ext (le_of_lt hy)).symm

lemma deriv_legendrePExt_eventuallyEq {z : ℝ} (hz : 1 < z) :
    deriv legendrePExt =ᶠ[𝓝 z] lgP1 := by
  filter_upwards [Ioi_mem_nhds hz] with y hy
  exact ((hasDerivAt_legendreP hy).congr_of_eventuallyEq
    (legendrePExt_eventuallyEq hy)).deriv

/-- The ODE expression for the analytic extension `E = legendrePExt`. -/
noncomputable def lgOde (z : ℝ) : ℝ :=
  (1 - z ^ 2) * deriv (deriv legendrePExt) z - 2 * z * deriv legendrePExt z -
    (1 / 4) * legendrePExt z

lemma lgOde_gt {z : ℝ} (hz : 1 < z) : lgOde z = 0 := by
  have h1 : deriv legendrePExt z = lgP1 z := (deriv_legendrePExt_eventuallyEq hz).eq_of_nhds
  have h2 : deriv (deriv legendrePExt) z = lgP2 z := by
    rw [(deriv_legendrePExt_eventuallyEq hz).deriv_eq]
    exact (hasDerivAt_lgP1 hz).deriv
  rw [lgOde, h1, h2, ← legendreP_eq_ext hz.le]
  exact lg_ode_gt hz

lemma lgOde_eq_zero {z : ℝ} (hz : 1 ≤ z) : lgOde z = 0 := by
  rcases hz.lt_or_eq with hz | rfl
  · exact lgOde_gt hz
  · have hA := analyticOnNhd_legendrePExt
    have hA1 := hA.deriv
    have hA2 := hA1.deriv
    have hO : IsOpen (Ioi ((2 : ℝ) ^ (-(1 / 2 : ℝ)))) := isOpen_Ioi
    have hm := one_le_mem_Ioi (le_refl (1 : ℝ))
    have hc : ContinuousAt lgOde 1 := by
      have c0 := (hA 1 hm).continuousAt
      have c1 := (hA1 1 hm).continuousAt
      have c2 := (hA2 1 hm).continuousAt
      unfold lgOde
      fun_prop
    have ht : Tendsto lgOde (𝓝[>] 1) (𝓝 (lgOde 1)) := hc.mono_left nhdsWithin_le_nhds
    have ht0 : Tendsto lgOde (𝓝[>] 1) (𝓝 0) :=
      tendsto_const_nhds.congr' (eventually_nhdsWithin_of_forall fun y hy => (lgOde_gt hy).symm)
    exact tendsto_nhds_unique ht ht0

lemma derivWithin_legendreP {z : ℝ} (hz : 1 ≤ z) :
    derivWithin legendreP (Ici 1) z = deriv legendrePExt z := by
  rw [derivWithin_congr (f₁ := legendreP) (s := Ici 1) (f := legendrePExt)
    (fun y (hy : y ∈ Ici 1) => legendreP_eq_ext hy) (legendreP_eq_ext hz)]
  exact (analyticOnNhd_legendrePExt z (one_le_mem_Ioi hz)).differentiableAt.derivWithin
    (uniqueDiffOn_Ici 1 z hz)

lemma derivWithin_derivWithin_legendreP {z : ℝ} (hz : 1 ≤ z) :
    derivWithin (derivWithin legendreP (Ici 1)) (Ici 1) z = deriv (deriv legendrePExt) z := by
  rw [derivWithin_congr (f₁ := derivWithin legendreP (Ici 1)) (s := Ici 1)
    (f := deriv legendrePExt) (fun y (hy : y ∈ Ici 1) => derivWithin_legendreP hy)
    (derivWithin_legendreP hz)]
  exact (analyticOnNhd_legendrePExt.deriv z (one_le_mem_Ioi hz)).differentiableAt.derivWithin
    (uniqueDiffOn_Ici 1 z hz)

/-- GT-CT-P2: the Legendre function
`P = P_{-1/2}` (Laplace form, `legendreP`) is `C²` on `[1, ∞)` and satisfies, for every `z ≥ 1`,
`(1 − z²)P″ − 2zP′ − ¼P = 0`, equivalently `((z² − 1)P′)′ = −¼P`. Here `P′`, `P″` are the
derivatives within `[1, ∞)` (one-sided at `z = 1`). -/
theorem gtCtP2_legendreODE :
    ContDiffOn ℝ 2 legendreP (Ici 1) ∧
    ∀ z : ℝ, 1 ≤ z →
      (1 - z ^ 2) * derivWithin (derivWithin legendreP (Ici 1)) (Ici 1) z -
          2 * z * derivWithin legendreP (Ici 1) z - (1 / 4) * legendreP z = 0 ∧
        HasDerivWithinAt (fun y => (y ^ 2 - 1) * derivWithin legendreP (Ici 1) y)
          (-(1 / 4) * legendreP z) (Ici 1) z := by
  refine ⟨?_, fun z hz => ⟨?_, ?_⟩⟩
  · refine ((analyticOnNhd_legendrePExt.contDiffOn (uniqueDiffOn_Ioi _)).mono
      fun y hy => one_le_mem_Ioi hy).congr fun y hy => legendreP_eq_ext hy
  · rw [derivWithin_derivWithin_legendreP hz, derivWithin_legendreP hz, legendreP_eq_ext hz]
    exact lgOde_eq_zero hz
  · have hm := one_le_mem_Ioi hz
    have hd1 := (analyticOnNhd_legendrePExt.deriv z hm).differentiableAt.hasDerivAt
    have hprod := (((hasDerivAt_pow 2 z).sub_const 1).mul hd1).hasDerivWithinAt (s := Ici 1)
    refine (hprod.congr (fun y hy => by rw [derivWithin_legendreP hy]; rfl)
      (by rw [derivWithin_legendreP hz]; rfl)).congr_deriv ?_
    have h0 := lgOde_eq_zero hz
    rw [lgOde] at h0
    rw [legendreP_eq_ext hz]
    simp only [Nat.cast_ofNat]
    linear_combination -h0

end CriticalCollapse.Legendre
