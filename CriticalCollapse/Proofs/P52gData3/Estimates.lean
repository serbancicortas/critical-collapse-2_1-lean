module

public import CriticalCollapse.Proofs.P52gData3.RadiusPropagation
public import CriticalCollapse.Proofs.P52gData3.DataConclusion

@[expose] public section

namespace CriticalCollapse.P52gData

open Set

/-- Graph node P52G-DATAR (P52-GAPS L.156–157 and C-4): assemble
all quantitative conclusions from the actual radius ODE. The corner premise
is exactly the radius part of the landed jet-matching predecessor, and is
discharged for frozen background solutions in the final node export. -/
theorem p52gDatar_of_corner (k : ℕ) (hk : 1 ≤ k) {w C_H κ δ : ℝ}
    (hw : 0 < w) (hCH : 0 ≤ C_H) (hκ : 0 < κ) (hδ : 0 ≤ δ) (hδw : δ ≤ w) :
    ∃ C U : ℝ, 0 < C ∧ 0 < U ∧ U ≤ 1 ∧
      ∀ ε : ℝ, 0 < ε → ε ≤ U → ∀ T : ℝ, 0 < T → T ≤ 1 →
        ∀ d : EdgeCoefficients k ε w C_H, ∀ e : RadiusEdge d T,
        |e.radius 0 - ε / 2| ≤ C_H * ε ^ (w + 1) →
        |derivWithin e.radius (Icc 0 T) 0 - (κ / 2) * ε ^ (w + 1)| ≤
          C_H * ε ^ (w + 1) * ε ^ δ →
        ∀ backgroundJet : ℕ → ℝ,
        (∀ j ≤ k + 1, iteratedDerivWithin j e.radius (Icc 0 T) 0 = backgroundJet j) →
        DatarEstimates e κ δ C backgroundJet := by
  obtain ⟨C₀, U₀, hC₀, hU₀, hU₀1, hlow⟩ := p52gDatar_lowOrder k hk hw hCH hκ hδ hδw
  let L : ℝ := (k + 1) * C_H
  let M := radiusAllConstant k L C₀
  have hL : 0 ≤ L := by dsimp [L]; positivity
  have hM : 0 < M := (radiusAllConstant_bounds hL hC₀.le).1
  have hrel : 0 ≤ 2 / κ * C₀ := by positivity
  let C := 1 + C₀ + M + L + (2 / κ * C₀)
  have hC : 0 < C := by dsimp [C]; positivity
  have hC₀C : C₀ ≤ C := by dsimp [C]; linarith
  have hMC : M ≤ C := by dsimp [C]; linarith
  have hLC : L ≤ C := by dsimp [C]; linarith
  have hrelC : 2 / κ * C₀ ≤ C := by dsimp [C]; linarith
  obtain ⟨U₁, hU₁, _, hsmall⟩ := datar_smallness hw (by norm_num : (0 : ℝ) < 1 / 2) C
  refine ⟨C, min U₀ U₁, hC, lt_min hU₀ hU₁, (min_le_left _ _).trans hU₀1, ?_⟩
  intro ε hε hεU T hT hT1 d e hH5 hH7 backgroundJet hjets
  have hεU₀ := hεU.trans (min_le_left _ _)
  have hε1 := hεU₀.trans hU₀1
  have hs := hsmall ε hε (hεU.trans (min_le_right _ _))
  have hs₀ : C₀ * ε ^ w ≤ 1 / 2 :=
    (mul_le_mul_of_nonneg_right hC₀C (Real.rpow_nonneg hε.le w)).trans hs
  have hlo := hlow ε hε hεU₀ T hT hT1 d e hH5 hH7
  have hscale := Real.rpow_nonneg hε.le (w + 1)
  have habs : ∀ V ∈ Icc 0 T, |e.radius V| ≤ 2 * ε := by
    intro V hV
    have hqa := (hlo V hV).2.2.2.2.1
    have htriangle := abs_sub_abs_le_abs_sub (e.radius V) (ε / 2)
    have hsε := mul_le_mul_of_nonneg_right hs₀ hε.le
    have hp : ε ^ (w + 1) = ε ^ w * ε := by
      rw [Real.rpow_add hε, Real.rpow_one]
    rw [hp] at hqa
    rw [abs_of_pos (by positivity : 0 < ε / 2)] at htriangle
    nlinarith
  have hder := e.derivative_bounds hT hT1 hε hε1 hw.le hCH hC₀.le habs
    (fun V hV => (hlo V hV).2.1)
  have hinc := e.derivative_increments hk hT hder
  have hj0 : e.radius 0 = backgroundJet 0 := by simpa using hjets 0 (by omega)
  refine ⟨hs, ?_, ?_, ?_, ?_, ?_, hjets, ?_, ?_, ?_, ?_⟩
  · apply radiusDerivativeSup_le e hT
    intro V hV
    exact ((hlo V hV).2.1).trans (mul_le_mul_of_nonneg_right hC₀C hscale)
  · exact fun V hV => (hlo V hV).1
  · intro V hV
    exact ((hlo V hV).2.1).trans (mul_le_mul_of_nonneg_right hC₀C hscale)
  · intro V hV
    rw [← hj0]
    exact ((hlo V hV).2.2.1).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC₀C hscale) hV.1)
  · intro j hj V hV
    exact (hder V hV j hj).trans
      (mul_le_mul_of_nonneg_right hMC (Real.rpow_nonneg hε.le _))
  · intro i hi V hV
    rw [← hjets (i + 1) (by omega)]
    exact (hinc i hi V hV).trans
      (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hMC (Real.rpow_nonneg hε.le _)) hV.1)
  · intro i hi V hV
    exact (d.lapse_increments_within hT hT1 hε hε1 hw.le hCH (by omega) hV).trans
      (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hLC (Real.rpow_nonneg hε.le _)) hV.1)
  · intro V hV
    exact ((hlo V hV).2.2.2.2.1).trans (mul_le_mul_of_nonneg_right hC₀C hscale)
  · intro V hV
    obtain ⟨error, herr, heq⟩ := datar_relative_error hκ hε ((hlo V hV).2.2.2.2.2)
    exact ⟨error, herr.trans (mul_le_mul_of_nonneg_right hrelC (Real.rpow_nonneg hε.le δ)), heq⟩

end CriticalCollapse.P52gData
