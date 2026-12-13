module

public import CriticalCollapse.Proofs.CondP_region_i_epsilon_proposition.FrozenCarriers
public import CriticalCollapse.Proofs.Calc.PartialCalc
public import CriticalCollapse.Proofs.DoubleNull.Calculus

@[expose] public section

namespace CriticalCollapse.Cond

open Set DoubleNull

/-- The double-null radius equation in the frozen Bondi derivative convention. -/
theorem frozenBondiDr1GammaBar
    {D : Set (ℝ × ℝ)} {Λ : ℝ} {Ω2 r φ : ℝ × ℝ → ℝ}
    (hsol : IsDoubleNullSolution 3 Λ D Ω2 r φ) (hcl : D ⊆ closure (interior D))
    {p : ℝ × ℝ} (hp : p ∈ D) :
    bondiDr1 D r (lapseGammaBar D r) p = -Λ * r p * lapseGamma D Ω2 r p := by
  have hDiff := hsol.2.1
  have hr : ContDiffOn ℝ 2 r D := hsol.2.2.2.1.of_le (by norm_num)
  have hU := (contDiffOn_partialU (n := 1) hr hDiff).differentiableOn (by norm_num) p hp
  have hWave := (hsol.2.2.2.2.2.2 p hp).2.1
  unfold bondiDr1 lapseGammaBar lapseGamma
  rw [partialV_mul (hDiff p hp) (differentiableWithinAt_const (-2 : ℝ)) hU,
    Calc.partialV_partialU_comm hDiff hcl hr hp]
  have hConst : partialV D (fun _ => (-2 : ℝ)) p = 0 := by simp [partialV]
  have hRadiusWave : (-2 : ℝ) * partialU D (partialV D r) p = -(Λ * Ω2 p * r p) := by
    linarith only [hWave]
  rw [hConst, zero_mul, zero_add, hRadiusWave]
  ring

/-- One further radial derivative differentiates both the radius and the
lapse. The factor of radius persists on the derivative of the lapse. -/
theorem frozenBondiDr2GammaBar
    {D : Set (ℝ × ℝ)} {Λ : ℝ} {Ω2 r φ : ℝ × ℝ → ℝ}
    (hsol : IsDoubleNullSolution 3 Λ D Ω2 r φ) (hcl : D ⊆ closure (interior D))
    (hSlope : ∀ p ∈ D, 0 < partialV D r p) {p : ℝ × ℝ} (hp : p ∈ D) :
    bondiDr2 D r (lapseGammaBar D r) p =
      -Λ * (lapseGamma D Ω2 r p + r p * bondiDr1 D r (lapseGamma D Ω2 r) p) := by
  have hDiff := hsol.2.1
  have hr : ContDiffOn ℝ 2 r D := hsol.2.2.2.1.of_le (by norm_num)
  have hΩ : DifferentiableWithinAt ℝ Ω2 D p :=
    hsol.2.2.1.differentiableOn (by norm_num) p hp
  have hrp := hr.differentiableOn (by norm_num) p hp
  have hVr := (contDiffOn_partialV (n := 1) hr hDiff).differentiableOn (by norm_num) p hp
  have hV := (hSlope p hp).ne'
  have hγ : DifferentiableWithinAt ℝ (lapseGamma D Ω2 r) D p := by
    rw [show lapseGamma D Ω2 r = Ω2 * (partialV D r)⁻¹ from
      funext fun q => div_eq_mul_inv (Ω2 q) (partialV D r q)]
    exact hΩ.mul (hVr.inv hV)
  have hEq : EqOn (bondiDr1 D r (lapseGammaBar D r))
      (fun q => (-Λ * r q) * lapseGamma D Ω2 r q) D :=
    fun q hq => frozenBondiDr1GammaBar hsol hcl hq
  change partialV D (bondiDr1 D r (lapseGammaBar D r)) p / partialV D r p = _
  rw [partialV_congr hEq hp,
    partialV_mul (hDiff p hp) (hrp.const_mul (-Λ)) hγ,
    partialV_mul (hDiff p hp) (differentiableWithinAt_const (-Λ)) hrp]
  have hConst : partialV D (fun _ => -Λ) p = 0 := by simp [partialV]
  rw [hConst, zero_mul, zero_add]
  unfold bondiDr1
  field_simp [hV]
  ring

/-- The third radial derivative differentiates the product `r γ` twice. -/
theorem frozenBondiDr3GammaBar
    {D : Set (ℝ × ℝ)} {Λ : ℝ} {Ω2 r φ : ℝ × ℝ → ℝ}
    (hsol : IsDoubleNullSolution 3 Λ D Ω2 r φ) (hcl : D ⊆ closure (interior D))
    (hSlope : ∀ p ∈ D, 0 < partialV D r p) {p : ℝ × ℝ} (hp : p ∈ D) :
    bondiDr3 D r (lapseGammaBar D r) p =
      -Λ * (2 * bondiDr1 D r (lapseGamma D Ω2 r) p +
        r p * bondiDr2 D r (lapseGamma D Ω2 r) p) := by
  let γ := lapseGamma D Ω2 r
  let γ₁ := bondiDr1 D r γ
  have hD := hsol.2.1
  have hV (q : ℝ × ℝ) (hq : q ∈ D) := (hSlope q hq).ne'
  have hr : ContDiffOn ℝ 3 r D := hsol.2.2.2.1.of_le (by norm_num)
  have hrV : ContDiffOn ℝ 2 (partialV D r) D := contDiffOn_partialV hr hD
  have hγ : ContDiffOn ℝ 2 γ D :=
    (hsol.2.2.1.of_le (by norm_num)).div hrV hV
  have hγ₁ : ContDiffOn ℝ 1 γ₁ D :=
    (contDiffOn_partialV (n := 1) hγ hD).div (hrV.of_le (by norm_num)) hV
  have dγ := hγ.differentiableOn (by norm_num) p hp
  have dγ₁ := hγ₁.differentiableOn (by norm_num) p hp
  have dr := hr.differentiableOn (by norm_num) p hp
  have hEq : EqOn (bondiDr2 D r (lapseGammaBar D r))
      (fun q => -Λ * (γ q + r q * γ₁ q)) D :=
    fun q hq => frozenBondiDr2GammaBar hsol hcl hSlope hq
  have hConst : partialV D (fun _ => -Λ) p = 0 := by simp [partialV]
  change partialV D (bondiDr2 D r (lapseGammaBar D r)) p / partialV D r p =
    -Λ * (2 * γ₁ p + r p * (partialV D γ₁ p / partialV D r p))
  rw [partialV_congr hEq hp,
    partialV_mul (g := fun q => γ q + r q * γ₁ q)
      (hD p hp) (differentiableWithinAt_const (-Λ)) (dγ.add (dr.mul dγ₁)),
    hConst, zero_mul, zero_add,
    partialV_add (g := fun q => r q * γ₁ q) (hD p hp) dγ (dr.mul dγ₁),
    partialV_mul (hD p hp) dr dγ₁]
  dsimp only [γ₁, bondiDr1]
  field_simp [hV p hp]
  ring

/-- Gamma's first two radial estimates imply the radius-weighted
conjugate lapse estimates in the frozen derivative convention. -/
theorem frozenBondiGammaBar_radius_weights
    {D : Set (ℝ × ℝ)} {Λ C w : ℝ} {Ω2 r φ : ℝ × ℝ → ℝ}
    (hsol : IsDoubleNullSolution 3 Λ D Ω2 r φ) (hcl : D ⊆ closure (interior D))
    (hSlope : ∀ p ∈ D, 0 < partialV D r p) {p : ℝ × ℝ} (hp : p ∈ D)
    (hr : 0 ≤ r p) (hv : 0 < |p.2|)
    (hγ : |lapseGamma D Ω2 r p| ≤ C * w)
    (hγ₁ : |bondiDr1 D r (lapseGamma D Ω2 r) p| ≤ C * w / |p.2|)
    (hγ₂ : |bondiDr2 D r (lapseGamma D Ω2 r) p| ≤ C * w / |p.2|^2) :
    |bondiDr1 D r (lapseGammaBar D r) p| ≤ |Λ| * C * (r p * w) ∧
    |bondiDr2 D r (lapseGammaBar D r) p| ≤ |Λ| * C * w * (1 + r p / |p.2|) ∧
    |bondiDr3 D r (lapseGammaBar D r) p| ≤ |Λ| * C * w * (2 + r p / |p.2|) / |p.2| := by
  let γ := lapseGamma D Ω2 r
  let v := |p.2|
  refine ⟨?_, ?_, ?_⟩
  · rw [frozenBondiDr1GammaBar hsol hcl hp, abs_mul, abs_mul, abs_neg, abs_of_nonneg hr]
    calc
      _ ≤ (|Λ| * r p) * (C * w) :=
        mul_le_mul_of_nonneg_left hγ (mul_nonneg (abs_nonneg _) hr)
      _ = _ := by ring
  · rw [frozenBondiDr2GammaBar hsol hcl hSlope hp, abs_mul, abs_neg]
    calc
      _ ≤ |Λ| * (|γ p| + |r p * bondiDr1 D r γ p|) :=
        mul_le_mul_of_nonneg_left (abs_add_le _ _) (abs_nonneg _)
      _ ≤ |Λ| * (C * w + r p * (C * w / v)) := by
        rw [abs_mul, abs_of_nonneg hr]
        exact mul_le_mul_of_nonneg_left
          (add_le_add hγ (mul_le_mul_of_nonneg_left hγ₁ hr)) (abs_nonneg _)
      _ = _ := by change _ = |Λ| * C * w * (1 + r p / v); ring
  · rw [frozenBondiDr3GammaBar hsol hcl hSlope hp, abs_mul, abs_neg]
    calc
      _ ≤ |Λ| * (|2 * bondiDr1 D r γ p| + |r p * bondiDr2 D r γ p|) :=
        mul_le_mul_of_nonneg_left (abs_add_le _ _) (abs_nonneg _)
      _ ≤ |Λ| * (2 * (C * w / v) + r p * (C * w / v^2)) := by
        rw [abs_mul, abs_mul, abs_of_nonneg hr, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        exact mul_le_mul_of_nonneg_left
          (add_le_add (mul_le_mul_of_nonneg_left hγ₁ (by norm_num))
            (mul_le_mul_of_nonneg_left hγ₂ hr)) (abs_nonneg _)
      _ = _ := by
        have hv' : v ≠ 0 := hv.ne'
        change _ = |Λ| * C * w * (2 + r p / v) / v
        field_simp

/-- The frozen order-two bound on the conjugate lapse would also bound
the radius times the first Bondi derivative of gamma at the same scale. -/
theorem frozenGammaDerivativeBound_of_BondiDr2GammaBar
    {D : Set (ℝ × ℝ)} {Λ A B : ℝ} {Ω2 r φ : ℝ × ℝ → ℝ}
    (hΛ : Λ ≠ 0) (hsol : IsDoubleNullSolution 3 Λ D Ω2 r φ)
    (hcl : D ⊆ closure (interior D)) (hSlope : ∀ p ∈ D, 0 < partialV D r p)
    {p : ℝ × ℝ} (hp : p ∈ D)
    (hGamma : |lapseGamma D Ω2 r p| ≤ A)
    (hBar : |bondiDr2 D r (lapseGammaBar D r) p| ≤ B) :
    |r p * bondiDr1 D r (lapseGamma D Ω2 r) p| ≤ A + B / |Λ| := by
  let γ := lapseGamma D Ω2 r
  let x := r p * bondiDr1 D r γ p
  change |x| ≤ A + B / |Λ|
  rw [frozenBondiDr2GammaBar hsol hcl hSlope hp, abs_mul, abs_neg] at hBar
  have hSum : |γ p + x| ≤ B / |Λ| :=
    (le_div_iff₀ (abs_pos.mpr hΛ)).2 (by simpa [γ, x, mul_comm] using hBar)
  calc
    |x| = |γ p + x - γ p| := by rw [add_sub_cancel_left]
    _ ≤ |γ p + x| + |γ p| := abs_sub _ _
    _ ≤ A + B / |Λ| := by linarith

end CriticalCollapse.Cond
