module

public import CriticalCollapse.Proofs.P52gData3.RadiusData

@[expose] public section

namespace CriticalCollapse.P52gData

open Set

/-- Graph node P52G-DATAR (C-4, source L.1976; P52-GAPS L.157): the
uniform ODE estimate propagates H5 and H7 to the whole outgoing edge.
Here `δ = 2-alpha`, and the standing exponent inequality is `δ ≤ w`. -/
theorem RadiusEdge.first_asymptotics {k : ℕ} (hk : 1 ≤ k) {ε w C_H κ δ T : ℝ}
    {d : EdgeCoefficients k ε w C_H} (e : RadiusEdge d T)
    (hT : 0 < T) (hT1 : T ≤ 1) (hε : 0 < ε) (hε1 : ε ≤ 1)
    (hw : 0 ≤ w) (hCH : 0 ≤ C_H) (hκ : 0 < κ) (hδ : 0 ≤ δ) (hδw : δ ≤ w)
    (hsmallq : C_H * ε ^ w ≤ 1 / 4)
    (hsmall : (((k + 1) * C_H) + ((k + 1) * C_H) ^ 2) * ε ^ w ≤ 1 / 2)
    (hH5 : |e.radius 0 - ε / 2| ≤ C_H * ε ^ (w + 1))
    (hH7 : |derivWithin e.radius (Icc 0 T) 0 - (κ / 2) * ε ^ (w + 1)| ≤
      C_H * ε ^ (w + 1) * ε ^ δ) :
    ∀ V ∈ Icc 0 T,
      |e.radius V - ε / 2| ≤ (C_H + radiusBoundConstant k C_H κ) * ε ^ (w + 1) ∧
      |derivWithin e.radius (Icc 0 T) V - (κ / 2) * ε ^ (w + 1)| ≤
        (C_H + radiusIncrementConstant k C_H κ) * ε ^ (w + 1) * ε ^ δ := by
  have hD : 0 ≤ radiusBoundConstant k C_H κ := by
    unfold radiusBoundConstant
    positivity
  have hF : 0 ≤ radiusIncrementConstant k C_H κ := by
    unfold radiusIncrementConstant
    positivity
  have hh := e.first_bounds hk hT hT1 hε hε1 hw hCH hκ hδ hsmallq hsmall hH5 hH7
  intro V hV
  obtain ⟨_, hq, hp⟩ := hh V hV
  have hV1 := hV.2.trans hT1
  constructor
  · have hq' := mul_le_mul_of_nonneg_left hV1
      (mul_nonneg hD (Real.rpow_nonneg hε.le (w + 1)))
    have htri := abs_sub_le (e.radius V) (e.radius 0) (ε / 2)
    nlinarith
  · have hpower : ε ^ (2 * w + 1) ≤ ε ^ (w + 1) * ε ^ δ := by
      rw [← Real.rpow_add hε]
      exact Real.rpow_le_rpow_of_exponent_ge hε hε1 (by linarith)
    have hi : radiusIncrementConstant k C_H κ * ε ^ (2 * w + 1) * V ≤
        radiusIncrementConstant k C_H κ * (ε ^ (w + 1) * ε ^ δ) := by
      calc
        _ ≤ radiusIncrementConstant k C_H κ * ε ^ (2 * w + 1) * 1 := by gcongr
        _ ≤ _ := by simp only [mul_one]; gcongr
    have htri := abs_sub_le (derivWithin e.radius (Icc 0 T) V)
      (derivWithin e.radius (Icc 0 T) 0) ((κ / 2) * ε ^ (w + 1))
    nlinarith

/-- Graph node P52G-DATAR (uniform ODE bound and C-4): there are
constants and a positive epsilon threshold, chosen before all edge data and
intervals, giving the radius bound, uniform outgoing bound, increments and
both C-4 errors. No absorption assumption remains in this theorem. -/
theorem p52gDatar_lowOrder (k : ℕ) (hk : 1 ≤ k) {w C_H κ δ : ℝ}
    (hw : 0 < w) (hCH : 0 ≤ C_H) (hκ : 0 < κ) (hδ : 0 ≤ δ) (hδw : δ ≤ w) :
    ∃ C U : ℝ, 0 < C ∧ 0 < U ∧ U ≤ 1 ∧
      ∀ ε : ℝ, 0 < ε → ε ≤ U → ∀ T : ℝ, 0 < T → T ≤ 1 →
        ∀ d : EdgeCoefficients k ε w C_H, ∀ e : RadiusEdge d T,
        |e.radius 0 - ε / 2| ≤ C_H * ε ^ (w + 1) →
        |derivWithin e.radius (Icc 0 T) 0 - (κ / 2) * ε ^ (w + 1)| ≤
          C_H * ε ^ (w + 1) * ε ^ δ →
        ∀ V ∈ Icc 0 T,
          e.radius V ≤ 2 * ε ∧
          |derivWithin e.radius (Icc 0 T) V| ≤ C * ε ^ (w + 1) ∧
          |e.radius V - e.radius 0| ≤ C * ε ^ (w + 1) * V ∧
          |derivWithin e.radius (Icc 0 T) V - derivWithin e.radius (Icc 0 T) 0| ≤
            C * ε ^ (2 * w + 1) * V ∧
          |e.radius V - ε / 2| ≤ C * ε ^ (w + 1) ∧
          |derivWithin e.radius (Icc 0 T) V - (κ / 2) * ε ^ (w + 1)| ≤
            C * ε ^ (w + 1) * ε ^ δ := by
  let D := radiusBoundConstant k C_H κ
  let F := radiusIncrementConstant k C_H κ
  have hD : 0 ≤ D := by dsimp [D, radiusBoundConstant]; positivity
  have hF : 0 ≤ F := by dsimp [F, radiusIncrementConstant]; positivity
  let C := 1 + C_H + D + F
  have hC : 0 < C := by dsimp [C]; positivity
  obtain ⟨Uq, hUq, hUq1, hqsmall⟩ := datar_smallness hw (by norm_num : (0 : ℝ) < 1 / 4) C_H
  obtain ⟨Us, hUs, _, hssmall⟩ := datar_smallness hw (by norm_num : (0 : ℝ) < 1 / 2)
    (((k + 1) * C_H) + ((k + 1) * C_H) ^ 2)
  obtain ⟨Ud, hUd, _, hdsmall⟩ := datar_smallness hw (by norm_num : (0 : ℝ) < 1) D
  refine ⟨C, min Uq (min Us Ud), hC, lt_min hUq (lt_min hUs hUd),
    (min_le_left _ _).trans hUq1, ?_⟩
  intro ε hε hεU T hT hT1 d e hH5 hH7 V hV
  have hεUq := hεU.trans (min_le_left _ _)
  have hεUs := hεU.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hεUd := hεU.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hε1 := hεUq.trans hUq1
  have hsQ := hqsmall ε hε hεUq
  have hs := hssmall ε hε hεUs
  have hsD := hdsmall ε hε hεUd
  obtain ⟨hp, hqi, hpi⟩ := e.first_bounds hk hT hT1 hε hε1 hw.le hCH hκ hδ hsQ hs hH5 hH7 V hV
  obtain ⟨hqa, hpa⟩ := e.first_asymptotics hk hT hT1 hε hε1 hw.le hCH hκ hδ hδw
    hsQ hs hH5 hH7 V hV
  have hscale := Real.rpow_nonneg hε.le (w + 1)
  have hV1 := hV.2.trans hT1
  have hq0 := (datar_initial_radius_bounds hε hsQ hH5).2
  have hrad : e.radius V ≤ 2 * ε := by
    have hh := (le_abs_self (e.radius V - e.radius 0)).trans hqi
    have hinc : D * ε ^ (w + 1) * V ≤ ε := by
      have hv := mul_le_mul_of_nonneg_left hV1 (mul_nonneg hD hscale)
      have hd := mul_le_mul_of_nonneg_right hsD hε.le
      calc
        _ ≤ D * ε ^ (w + 1) := by nlinarith
        _ = D * ε ^ w * ε := by rw [Real.rpow_add hε w 1, Real.rpow_one]; ring
        _ ≤ ε := by nlinarith
    linarith
  have hDC : D ≤ C := by dsimp [C]; linarith
  have hFC : F ≤ C := by dsimp [C]; linarith
  have hqC : C_H + D ≤ C := by dsimp [C]; linarith
  have hpC : C_H + F ≤ C := by dsimp [C]; linarith
  refine ⟨hrad, hp.trans ?_, hqi.trans ?_, hpi.trans ?_, hqa.trans ?_, hpa.trans ?_⟩
  · exact mul_le_mul_of_nonneg_right hDC hscale
  · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hDC hscale) hV.1
  · exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hFC (Real.rpow_nonneg hε.le _)) hV.1
  · exact mul_le_mul_of_nonneg_right hqC hscale
  · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hpC hscale)
      (Real.rpow_nonneg hε.le _)

end CriticalCollapse.P52gData
