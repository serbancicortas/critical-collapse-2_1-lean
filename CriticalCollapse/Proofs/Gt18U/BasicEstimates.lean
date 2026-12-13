module

public import CriticalCollapse.Proofs.Gt18U.EquationParameter

@[expose] public section

namespace CriticalCollapse.Gt18U

open Set DoubleNull Gt18p Gt18Fix.Analysis

/-- Graph node GT-18p (GENERAL-THEORY L.1233): normalized radius bound
with the explicit constant 1/c, common to the entire bounded family. -/
theorem normalized_radius_explicit {Λ d K c m : ℝ} (_hd : 0 < d) (hc : 0 < c)
    {Ω₁ Ω₂ r₁ r₂ φ₁ φ₂ : ℝ × ℝ → ℝ}
    (B : ControlledComparison Λ d K c m Ω₁ Ω₂ r₁ r₂ φ₁ φ₂) :
    ∀ a ∈ Icc 0 d, ∀ s ∈ Icc 0 a, ∀ p ∈ pastTriangle s a,
      |delta r₁ r₂ p| / r₁ p ≤ c⁻¹ * radiusDerivativeMax (CentreExt.centreTriangle 0 d) r₁ r₂ s a := by
  let H := B.comparison
  let D := CentreExt.centreTriangle 0 d
  have hlower := B.radius_lower
  have hr₁ : ContDiffOn ℝ 2 r₁ D := H.left.2.2.2.1.of_le (by norm_num)
  have hr₂ : ContDiffOn ℝ 2 r₂ D := H.right.2.2.2.1.of_le (by norm_num)
  have hrv := (contDiffOn_partialV (n := 1) (hr₁.sub hr₂) H.left.2.1).continuousOn
  intro a ha s hs p hp
  let M := radiusDerivativeMax D r₁ r₂ s a
  obtain ⟨hMn, hMb⟩ := componentMax_bounds ha hs hrv
  change 0 ≤ M at hMn
  have hpD : p ∈ D := ⟨hp.1, hp.2.2.1, hp.2.2.2.trans ha.2⟩
  have hdiag : (p.1, p.1) ∈ D := ⟨hp.1, le_rfl, hp.2.2.1.trans hpD.2.2⟩
  have hz : delta r₁ r₂ (p.1, p.1) = 0 := by
    simp [delta, H.regular_left.radiusZero p.1 hdiag, H.regular_right.radiusZero p.1 hdiag]
  have hrec := gt18p_diagonal_reconstruction H.left.2.1 (hr₁.of_le (by norm_num))
    (hr₂.of_le (by norm_num)) hpD
  rw [hz, zero_add] at hrec
  have hn := intervalIntegral.norm_integral_le_of_norm_le_const
    (a := p.1) (b := p.2) (C := M)
    (f := fun x => partialV D (delta r₁ r₂) (p.1, x)) (by
      intro x hx
      rw [uIoc_of_le hp.2.2.1] at hx
      exact hMb (p.1, x) ⟨hp.1, hp.2.1, hx.1.le, hx.2.trans hp.2.2.2⟩)
  have hrad : |delta r₁ r₂ p| ≤ M * (p.2 - p.1) := by
    rw [hrec]
    simpa only [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hp.2.2.1)] using hn
  by_cases he : p.1 = p.2
  · have ep : p = (p.1, p.1) := by ext <;> simp [he]
    rw [ep, hz]
    simp only [abs_zero, zero_div]
    exact mul_nonneg (inv_nonneg.mpr hc.le) hMn
  · have hrpos := H.radius_left_positive p hpD (lt_of_le_of_ne hp.2.2.1 he)
    apply (div_le_iff₀ hrpos).2
    have hi := mul_le_mul_of_nonneg_left (hlower p hpD) (div_nonneg hMn hc.le)
    have heq : (M / c) * (c * (p.2 - p.1)) = M * (p.2 - p.1) := by field_simp
    rw [heq] at hi
    calc
      _ ≤ M * (p.2 - p.1) := hrad
      _ ≤ (M / c) * r₁ p := hi
      _ = _ := by ring


/-- Graph node GT-18p (GENERAL-THEORY L.1238): the explicit centre log-lapse
coefficient is 8K/m, using Ω=4(∂ᵥr)² and m≤Ω. -/
theorem centre_lapse_explicit {Λ d K c m : ℝ} (hm : 0 < m)
    {Ω₁ Ω₂ r₁ r₂ φ₁ φ₂ : ℝ × ℝ → ℝ}
    (B : ControlledComparison Λ d K c m Ω₁ Ω₂ r₁ r₂ φ₁ φ₂) :
    ∀ t ∈ Icc 0 d,
      |Real.log (Ω₁ (t, t)) - Real.log (Ω₂ (t, t))| ≤
        (8 * K / m) * |partialV (CentreExt.centreTriangle 0 d) (delta r₁ r₂) (t, t)| := by
  let D := CentreExt.centreTriangle 0 d
  let H := B.comparison
  intro t ht
  have hp : (t, t) ∈ D := ⟨ht.1, le_rfl, ht.2⟩
  have hlog := log_difference_bound hm (B.lapse_lower_left (t, t) hp)
    (B.lapse_lower_right (t, t) hp)
  have h1 := (BPIds2.gt04_centre_firstOrder H.regular_left hp).2.2.1
  have h2 := (BPIds2.gt04_centre_firstOrder H.regular_right hp).2.2.1
  have hdv : partialV D (delta r₁ r₂) (t, t) =
      partialV D r₁ (t, t) - partialV D r₂ (t, t) :=
    partialV_sub (H.left.2.1 _ hp)
      (H.regular_left.radiusRegular.differentiableOn (by norm_num) _ hp)
      (H.regular_right.radiusRegular.differentiableOn (by norm_num) _ hp)
  have hs : |partialV D r₁ (t, t) + partialV D r₂ (t, t)| ≤ 2 * K :=
    (abs_add_le _ _).trans (by linarith only [B.radius_left.dv _ hp, B.radius_right.dv _ hp])
  have he : Ω₁ (t, t) - Ω₂ (t, t) =
      4 * (partialV D r₁ (t, t) - partialV D r₂ (t, t)) *
        (partialV D r₁ (t, t) + partialV D r₂ (t, t)) := by rw [h1, h2]; ring
  have hb : |Ω₁ (t, t) - Ω₂ (t, t)| ≤ 8 * K * |partialV D (delta r₁ r₂) (t, t)| := by
    rw [he, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
    have hi := mul_le_mul_of_nonneg_left hs
      (mul_nonneg (by norm_num : (0 : ℝ) ≤ 4)
        (abs_nonneg (partialV D r₁ (t, t) - partialV D r₂ (t, t))))
    rw [hdv]
    nlinarith only [hi]
  exact hlog.trans ((mul_le_mul_of_nonneg_left hb (inv_nonneg.mpr hm.le)).trans_eq (by ring))

/-- GENERAL-THEORY L.1239: explicit coefficient for the lapse difference source. -/
noncomputable def lapseSourceConstant (K m : ℝ) : ℝ := 2 * K + parameterConstant K m * K + 1

/-- Graph node GT-18p (GENERAL-THEORY L.1239): the lapse forcing coefficient
is an explicit function of K and the derived lapse lower bound m. -/
theorem lapse_source_explicit {Λ d K c m : ℝ} (hd : 0 < d) (hK : 0 ≤ K) (hm : 0 < m)
    {Ω₁ Ω₂ r₁ r₂ φ₁ φ₂ : ℝ × ℝ → ℝ}
    (B : ControlledComparison Λ d K c m Ω₁ Ω₂ r₁ r₂ φ₁ φ₂) :
    ∀ p ∈ CentreExt.centreTriangle 0 d,
      |lapseSource (CentreExt.centreTriangle 0 d) Λ Ω₁ Ω₂ φ₁ φ₂ p| ≤
        lapseSourceConstant K m *
          (|partialU (CentreExt.centreTriangle 0 d) (delta φ₁ φ₂) p| +
            |partialV (CentreExt.centreTriangle 0 d) (delta φ₁ φ₂) p| +
            |Real.log (Ω₁ p) - Real.log (Ω₂ p)|) := by
  let D := CentreExt.centreTriangle 0 d
  let H := B.comparison
  intro p hp
  have hΩ := lapse_difference_bound (H.left.2.2.2.2.2.1 p hp)
    (H.right.2.2.2.2.2.1 p hp)
    ((le_abs_self _).trans (B.lapse_left.value p hp))
    ((le_abs_self _).trans (B.lapse_right.value p hp))
  have hΛ := equation_parameter_bound hd hK hm B
  have hP : 0 ≤ parameterConstant K m := (abs_nonneg _).trans hΛ
  have hC1 : K ≤ lapseSourceConstant K m := by
    unfold lapseSourceConstant; nlinarith only [hK, mul_nonneg hP hK]
  have hC2 : |Λ / 2| * K ≤ lapseSourceConstant K m := by
    have hi := mul_le_mul_of_nonneg_right hΛ hK
    unfold lapseSourceConstant; linarith only [hi, hK]
  have htri : |lapseSource D Λ Ω₁ Ω₂ φ₁ φ₂ p| ≤
      |partialU D (delta φ₁ φ₂) p| * |partialV D φ₁ p| +
      |partialU D φ₂ p| * |partialV D (delta φ₁ φ₂) p| +
      |Λ / 2| * |delta Ω₁ Ω₂ p| := by
    unfold lapseSource
    exact (abs_add_le _ _).trans (add_le_add (abs_sub _ _) le_rfl) |>.trans_eq
      (by simp only [abs_mul, abs_neg])
  calc
    _ ≤ _ := htri
    _ ≤ |partialU D (delta φ₁ φ₂) p| * K + K * |partialV D (delta φ₁ φ₂) p| +
        |Λ / 2| * (K * |Real.log (Ω₁ p) - Real.log (Ω₂ p)|) := by
      gcongr
      exact B.scalar_left.dv p hp
      exact B.scalar_right.du p hp
      exact hΩ
    _ ≤ _ := by
      have h1 := mul_le_mul_of_nonneg_right hC1 (abs_nonneg (partialU D (delta φ₁ φ₂) p))
      have h2 := mul_le_mul_of_nonneg_right hC1 (abs_nonneg (partialV D (delta φ₁ φ₂) p))
      have h3 := mul_le_mul_of_nonneg_right hC2 (abs_nonneg (Real.log (Ω₁ p) - Real.log (Ω₂ p)))
      nlinarith only [h1, h2, h3]

end CriticalCollapse.Gt18U
