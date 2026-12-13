module

public import CriticalCollapse.Proofs.Gt18U.Controlled

@[expose] public section

namespace CriticalCollapse.Gt18U

open Set DoubleNull Gt18p

/-- GENERAL-THEORY L.1239, W2 log-lapse equation: a bound for the equation
parameter deduced from the source C² bounds and the derived lapse lower bound. -/
noncomputable def parameterConstant (K m : ℝ) : ℝ :=
  (K / m + K ^ 2 / m ^ 2 + K ^ 2) / m

/-- Graph node GT-18p (GENERAL-THEORY L.1239): the mixed within-domain
logarithmic derivative expressed in the within-domain C² jet of the lapse. -/
theorem mixed_log_identity {D : Set (ℝ × ℝ)} {Ω : ℝ × ℝ → ℝ}
    (hD : UniqueDiffOn ℝ D) (hΩ : ContDiffOn ℝ 2 Ω D)
    (hpos : ∀ p ∈ D, 0 < Ω p) {p : ℝ × ℝ} (hp : p ∈ D) :
    partialU D (partialV D (fun q => Real.log (Ω q))) p =
      -(Ω p ^ 2)⁻¹ * partialU D Ω p * partialV D Ω p +
        (Ω p)⁻¹ * partialU D (partialV D Ω) p := by
  have hd := hΩ.differentiableOn (by norm_num)
  have hv := (contDiffOn_partialV (n := 1) hΩ hD).differentiableOn (by norm_num)
  have he : EqOn (partialV D (fun q => Real.log (Ω q)))
      (fun q => (Ω q)⁻¹ * partialV D Ω q) D :=
    fun q hq => GT03.partialV_log (hD q hq) (hd q hq) (hpos q hq).ne'
  have hi : partialU D (fun q => (Ω q)⁻¹) p = -(Ω p ^ 2)⁻¹ * partialU D Ω p := by
    have hh := (hasDerivAt_inv (hpos p hp).ne').comp_hasFDerivWithinAt p (hd p hp).hasFDerivWithinAt
    have ee := congrArg (fun L : (ℝ × ℝ) →L[ℝ] ℝ => L (1, 0)) (hh.fderivWithin (hD p hp))
    simpa [partialU, Function.comp_def] using ee
  rw [partialU_congr he hp, partialU_mul (f := fun q => (Ω q)⁻¹) (g := partialV D Ω) (hD p hp)
    ((hd p hp).inv (hpos p hp).ne') (hv p hp), hi]

/-- Graph node GT-18p (GENERAL-THEORY L.1239): the equation parameter is
bounded by an explicit function of K,m; thus the final constants need not depend
on a separately fixed cosmological parameter. -/
theorem equation_parameter_bound {Λ d K c m : ℝ}
    (hd : 0 < d) (hK : 0 ≤ K) (hm : 0 < m)
    {Ω₁ Ω₂ r₁ r₂ φ₁ φ₂ : ℝ × ℝ → ℝ}
    (B : ControlledComparison Λ d K c m Ω₁ Ω₂ r₁ r₂ φ₁ φ₂) :
    |Λ / 2| ≤ parameterConstant K m := by
  let D := CentreExt.centreTriangle 0 d
  let p : ℝ × ℝ := (0, 0)
  let H := B.comparison
  have hp : p ∈ D := ⟨le_rfl, le_rfl, hd.le⟩
  have hΩ := H.left.2.2.2.2.2.1
  have hl := B.lapse_lower_left p hp
  have hι : (Ω₁ p)⁻¹ ≤ m⁻¹ := (inv_le_inv₀ (hΩ p hp) hm).2 hl
  have hι2 : (Ω₁ p ^ 2)⁻¹ ≤ (m ^ 2)⁻¹ := by
    rw [← inv_pow, ← inv_pow]
    exact pow_le_pow_left₀ (inv_nonneg.mpr (hΩ p hp).le) hι 2
  have hlog : |partialU D (partialV D (fun q => Real.log (Ω₁ q))) p| ≤
      K / m + K ^ 2 / m ^ 2 := by
    rw [mixed_log_identity H.left.2.1 H.left.2.2.1 hΩ hp]
    calc
      _ ≤ |-(Ω₁ p ^ 2)⁻¹ * partialU D Ω₁ p * partialV D Ω₁ p| +
          |(Ω₁ p)⁻¹ * partialU D (partialV D Ω₁) p| := abs_add_le _ _
      _ ≤ (m ^ 2)⁻¹ * K * K + m⁻¹ * K := by
        simp only [abs_mul, abs_neg, abs_of_nonneg (inv_nonneg.mpr (sq_nonneg (Ω₁ p))),
          abs_of_nonneg (inv_nonneg.mpr (hΩ p hp).le)]
        gcongr
        exact B.lapse_left.du p hp
        exact B.lapse_left.dv p hp
        exact B.lapse_left.duv p hp
      _ = _ := by ring
  have hφ : |partialU D φ₁ p * partialV D φ₁ p| ≤ K ^ 2 := by
    rw [abs_mul]
    simpa only [pow_two] using mul_le_mul (B.scalar_left.du p hp)
      (B.scalar_left.dv p hp) (abs_nonneg _) hK
  have hw := (H.left.2.2.2.2.2.2 p hp).2.2.1
  have he : (Λ / 2) * Ω₁ p =
      partialU D (partialV D (fun q => Real.log (Ω₁ q))) p +
        partialU D φ₁ p * partialV D φ₁ p := by linarith only [hw]
  have hb : |Λ / 2| * m ≤ K / m + K ^ 2 / m ^ 2 + K ^ 2 := by
    calc
      _ ≤ |Λ / 2| * Ω₁ p := mul_le_mul_of_nonneg_left hl (abs_nonneg _)
      _ = |(Λ / 2) * Ω₁ p| := by rw [abs_mul, abs_of_pos (hΩ p hp)]
      _ ≤ _ := by rw [he]; exact (abs_add_le _ _).trans (add_le_add hlog hφ)
  exact (le_div_iff₀ hm).2 hb

end CriticalCollapse.Gt18U
