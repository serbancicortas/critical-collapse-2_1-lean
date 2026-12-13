module

public import CriticalCollapse.Proofs.DoubleNull.Diffeo
public import CriticalCollapse.Proofs.GammaCe.GammaFormula
public import CriticalCollapse.Proofs.Gt36.BondiFields

@[expose] public section

namespace CriticalCollapse.Cond

open Set DoubleNull

set_option autoImplicit false

/-- The matched top radius and scalar traces propagate the lapse formula from the
given label to the full terminal cone. Derivatives at the endpoints remain
within the respective closed cone intervals. -/
theorem COV_NEGFAM_terminal_lapse_from_label
    {Λ t ε lower upper top label : ℝ} {D₀ D : Set (ℝ × ℝ)}
    {Ω₀ r₀ φ₀ Ω r φ : ℝ × ℝ → ℝ} {K Ki J : ℝ → ℝ}
    (hWidth : lower < upper)
    (hLabel : label ∈ Icc lower upper)
    (hBg : IsDoubleNullSolution 3 Λ D₀ Ω₀ r₀ φ₀)
    (hDev : IsDoubleNullSolution 3 Λ D Ω r φ)
    (hBgLine : ∀ V ∈ Icc lower upper, (t, V) ∈ D₀)
    (hDevLine : ∀ v ∈ Icc t top, (t, v) ∈ D)
    (hChart : IsIncrDiffeoOn 4 K Ki (Icc lower upper) (Icc t top))
    (hJ : ∀ V ∈ Icc lower upper, HasDerivAt K (J V) V ∧ 0 < J V)
    (hSlope : ∀ V ∈ Icc lower upper, 0 < partialV D₀ r₀ (t, V))
    (hRadius : ∀ V ∈ Icc lower upper, r (t, K V) = r₀ (t, V))
    (hScalar : ∀ V ∈ Icc lower upper, φ (t, K V) = (1 - ε) * φ₀ (t, V))
    (hLapseLabel : Ω (t, K label) * J label =
      (2 : ℝ)^(ε * (2 - ε)) * (Gt36.bondiGamma D₀ Ω₀ r₀ (t, label))^((1 - ε)^2) *
        partialV D₀ r₀ (t, label)) :
    ∀ V ∈ Icc lower upper,
      Ω (t, K V) * J V =
        (2 : ℝ)^(ε * (2 - ε)) * (Gt36.bondiGamma D₀ Ω₀ r₀ (t, V))^((1 - ε)^2) *
          partialV D₀ r₀ (t, V) := by
  let L := Icc lower upper
  let s := fun V => partialV D₀ r₀ (t, V)
  let σ := fun v => partialV D r (t, v)
  let γ := fun V => Gt36.bondiGamma D₀ Ω₀ r₀ (t, V)
  let γ' := fun V => Gt36.bondiGamma D Ω r (t, K V)
  have hUnique := uniqueDiffOn_Icc hWidth
  have hK := hChart.mapsTo
  have hRadiusDeriv (V : ℝ) (hV : V ∈ L) : σ (K V) * J V = s V := by
    have hBgAt := GammaCe.trace_hasDerivWithinAt hBgLine
      (hBg.2.2.2.1.differentiableOn (by norm_num) _ (hBgLine V hV))
    have hDevAt := GammaCe.trace_hasDerivWithinAt hDevLine
      (hDev.2.2.2.1.differentiableOn (by norm_num) _ (hDevLine _ (hK hV)))
    have hComp := hDevAt.comp V (hJ V hV).1.hasDerivWithinAt hK
    exact (hUnique V hV).eq_deriv _
      (hComp.congr (fun x hx => (hRadius x hx).symm) (hRadius V hV).symm) hBgAt
  have hScalarDeriv (V : ℝ) (hV : V ∈ L) :
      partialV D φ (t, K V) * J V = (1 - ε) * partialV D₀ φ₀ (t, V) := by
    have hBgAt := GammaCe.trace_hasDerivWithinAt hBgLine
      (hBg.2.2.2.2.1.differentiableOn (by norm_num) _ (hBgLine V hV))
    have hDevAt := GammaCe.trace_hasDerivWithinAt hDevLine
      (hDev.2.2.2.2.1.differentiableOn (by norm_num) _ (hDevLine _ (hK hV)))
    have hComp := hDevAt.comp V (hJ V hV).1.hasDerivWithinAt hK
    exact (hUnique V hV).eq_deriv _
      (hComp.congr (fun x hx => (hScalar x hx).symm) (hScalar V hV).symm)
      (hBgAt.const_mul (1 - ε))
  have hSigma (V : ℝ) (hV : V ∈ L) : 0 < σ (K V) := by
    exact (mul_pos_iff_of_pos_right (hJ V hV).2).mp
      (hRadiusDeriv V hV ▸ hSlope V hV)
  have hLogBg (V : ℝ) (hV : V ∈ L) := GammaCe.solution_logGamma_derivative hBg hBgLine hSlope hV
  have hLogDev (V : ℝ) (hV : V ∈ L) :
      HasDerivWithinAt (fun x => Real.log (γ' x))
        ((1 - ε)^2 * (r₀ (t, V) * (partialV D₀ φ₀ (t, V))^2 / s V)) L V := by
    have hSlopeIm (v : ℝ) (hv : v ∈ Icc t top) : 0 < σ v :=
      hChart.rightInvOn hv ▸ hSigma (Ki v) (hChart.mapsTo_inv hv)
    have hDeriv := GammaCe.solution_logGamma_derivative hDev hDevLine hSlopeIm (hK hV)
    apply (hDeriv.comp V (hJ V hV).1.hasDerivWithinAt hK).congr_deriv
    change (r (t, K V) * partialV D φ (t, K V)^2 / σ (K V)) * J V =
      (1 - ε)^2 * (r₀ (t, V) * partialV D₀ φ₀ (t, V)^2 / s V)
    rw [hRadius V hV, ← hRadiusDeriv V hV]
    calc
      _ = r₀ (t, V) * (partialV D φ (t, K V) * J V)^2 / (σ (K V) * J V) := by
        field_simp [(hJ V hV).2.ne', (hSigma V hV).ne']
      _ = _ := by rw [hScalarDeriv V hV, mul_pow]; ring
  let F := fun V => Real.log (γ' V)
  let G := fun V => (1 - ε)^2 * Real.log (γ V) + ε * (2 - ε) * Real.log 2
  have hPos (V : ℝ) (hV : V ∈ L) : 0 < γ V ∧ 0 < γ' V :=
    ⟨div_pos (hBg.2.2.2.2.2.1 _ (hBgLine V hV)) (hSlope V hV),
      div_pos (hDev.2.2.2.2.2.1 _ (hDevLine _ (hK hV))) (hSigma V hV)⟩
  have hScaled (V : ℝ) (hV : V ∈ L) :
      Ω (t, K V) * J V = γ' V * s V := by
    change _ = Ω (t, K V) / σ (K V) * s V
    rw [← hRadiusDeriv V hV, ← mul_assoc, div_mul_cancel₀ _ (hSigma V hV).ne']
  have hAnchor : F label = G label := by
    have hγ : γ' label = (2 : ℝ)^(ε * (2 - ε)) * (γ label)^((1 - ε)^2) := by
      apply (mul_right_cancel₀ (hSlope label hLabel).ne')
      exact (hScaled label hLabel).symm.trans hLapseLabel
    dsimp only [F, G]
    rw [hγ, Real.log_mul (Real.rpow_pos_of_pos (by norm_num) _).ne'
      (Real.rpow_pos_of_pos (hPos label hLabel).1 _).ne',
      Real.log_rpow (by norm_num : (0 : ℝ) < 2), Real.log_rpow (hPos label hLabel).1, add_comm]
  have hG (V : ℝ) (hV : V ∈ L) :=
    ((hLogBg V hV).const_mul ((1 - ε)^2)).add_const (ε * (2 - ε) * Real.log 2)
  have hLogEq := (convex_Icc lower upper).eqOn_of_fderivWithin_eq
    (fun V hV => (hLogDev V hV).differentiableWithinAt)
    (fun V hV => (hG V hV).differentiableWithinAt) hUnique
    (fun V hV => ((hLogDev V hV).hasFDerivWithinAt.fderivWithin (hUnique V hV)).trans
      ((hG V hV).hasFDerivWithinAt.fderivWithin (hUnique V hV)).symm) hLabel hAnchor
  intro V hV
  have hValue := congrArg Real.exp (hLogEq hV)
  change Real.exp (Real.log (γ' V)) = Real.exp (G V) at hValue
  rw [Real.exp_log (hPos V hV).2] at hValue
  rw [hScaled V hV, hValue]
  dsimp only [G]
  rw [Real.exp_add, mul_comm ((1 - ε)^2) (Real.log (γ V)), mul_comm (ε * (2 - ε)) (Real.log 2),
    ← Real.rpow_def_of_pos (hPos V hV).1, ← Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2),
    mul_comm ((γ V)^((1 - ε)^2))]

/-- The matched top radius and scalar traces propagate the lapse formula from the
exterior seam to the full terminal cone. Derivatives at the endpoints remain
within the respective closed cone intervals. -/
theorem COV_NEGFAM_terminal_lapse_from_seam
    {Λ t ε lower upper top : ℝ} {D₀ D : Set (ℝ × ℝ)}
    {Ω₀ r₀ φ₀ Ω r φ : ℝ × ℝ → ℝ} {K Ki J : ℝ → ℝ}
    (hWidth : lower < upper)
    (hZero : (0 : ℝ) ∈ Icc lower upper)
    (hBg : IsDoubleNullSolution 3 Λ D₀ Ω₀ r₀ φ₀)
    (hDev : IsDoubleNullSolution 3 Λ D Ω r φ)
    (hBgLine : ∀ V ∈ Icc lower upper, (t, V) ∈ D₀)
    (hDevLine : ∀ v ∈ Icc t top, (t, v) ∈ D)
    (hChart : IsIncrDiffeoOn 4 K Ki (Icc lower upper) (Icc t top))
    (hJ : ∀ V ∈ Icc lower upper, HasDerivAt K (J V) V ∧ 0 < J V)
    (hSlope : ∀ V ∈ Icc lower upper, 0 < partialV D₀ r₀ (t, V))
    (hRadius : ∀ V ∈ Icc lower upper, r (t, K V) = r₀ (t, V))
    (hScalar : ∀ V ∈ Icc lower upper, φ (t, K V) = (1 - ε) * φ₀ (t, V))
    (hLapseZero : Ω (t, K 0) * J 0 =
      (2 : ℝ)^(ε * (2 - ε)) * (Gt36.bondiGamma D₀ Ω₀ r₀ (t, 0))^((1 - ε)^2) *
        partialV D₀ r₀ (t, 0)) :
    ∀ V ∈ Icc lower upper,
      Ω (t, K V) * J V =
        (2 : ℝ)^(ε * (2 - ε)) * (Gt36.bondiGamma D₀ Ω₀ r₀ (t, V))^((1 - ε)^2) *
          partialV D₀ r₀ (t, V) :=
  COV_NEGFAM_terminal_lapse_from_label hWidth hZero hBg hDev hBgLine hDevLine hChart hJ
    hSlope hRadius hScalar hLapseZero

end CriticalCollapse.Cond
