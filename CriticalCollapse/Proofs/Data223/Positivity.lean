module

public import CriticalCollapse.Proofs.P52gData3.RadiusAsymptotics
public import CriticalCollapse.Proofs.P52gData3.Parameters

@[expose] public section
namespace CriticalCollapse.Data223
open Set P52gData

/-- Graph node P:data-on-v-0-ext (L1958–1966): the radius-only
P52G-DATAR estimate gives positive radius on the entire outgoing data edge.
The threshold precedes epsilon, the interval, and all data. -/
theorem outgoing_radius_positive (k : ℕ) (hk : 1 ≤ k)
    {w κ δ C_H : ℝ} (hw : 0 < w) (hCH : 0 ≤ C_H) (hκ : 0 < κ)
    (hδ : 0 ≤ δ) (hδw : δ ≤ w) :
    ∃ U : ℝ, 0 < U ∧ U ≤ 1 ∧
      ∀ ε : ℝ, 0 < ε → ε ≤ U → ∀ T : ℝ, 0 < T → T ≤ 1 →
      ∀ d : EdgeCoefficients k ε w C_H, ∀ e : RadiusEdge d T,
      |e.radius 0 - ε / 2| ≤ C_H * ε ^ (w + 1) →
      |derivWithin e.radius (Icc 0 T) 0 - (κ / 2) * ε ^ (w + 1)| ≤
        C_H * ε ^ (w + 1) * ε ^ δ →
      ∀ V ∈ Icc 0 T, ε / 4 ≤ e.radius V := by
  obtain ⟨C, U, _, hU, hU1, hest⟩ :=
    p52gDatar_lowOrder k hk hw hCH hκ hδ hδw
  obtain ⟨W, hW, _, hsmall⟩ := datar_smallness hw (by norm_num : (0 : ℝ) < 1/4) C
  refine ⟨min U W, lt_min hU hW, (min_le_left _ _).trans hU1, ?_⟩
  intro ε hε hεU T hT hT1 d e h5 h7 V hV
  have hb := (hest ε hε (hεU.trans (min_le_left _ _)) T hT hT1 d e h5 h7 V hV).2.2.2.2.1
  have hs := hsmall ε hε (hεU.trans (min_le_right _ _))
  have he : C * ε ^ (w + 1) ≤ ε / 4 := by
    rw [Real.rpow_add hε, Real.rpow_one]
    nlinarith [mul_le_mul_of_nonneg_right hs hε.le]
  linarith [(abs_le.mp hb).1]

/-- Graph node P:data-on-v-0-ext (Prop 5.1 H5, L1840): the
background H5 error yields a positive radius on the full ingoing edge.
The threshold depends only on its source exponent and hypothesis constant. -/
theorem background_radius_positive {w C_H : ℝ} (hw : 0 < w) :
    ∃ U : ℝ, 0 < U ∧ U ≤ 1 ∧
      ∀ u : ℝ, u < 0 → -u ≤ U → ∀ q : ℝ,
      |q + u/2| ≤ C_H * (-u) ^ (w+1) → (-u)/4 ≤ q := by
  obtain ⟨U, hU, hU1, hsmall⟩ :=
    datar_smallness hw (by norm_num : (0 : ℝ) < 1/4) C_H
  refine ⟨U, hU, hU1, ?_⟩
  intro u hu huU q hq
  have hneg : 0 < -u := neg_pos.mpr hu
  have hs := hsmall (-u) hneg huU
  have he : C_H * (-u) ^ (w+1) ≤ (-u)/4 := by
    rw [Real.rpow_add hneg, Real.rpow_one]
    nlinarith [mul_le_mul_of_nonneg_right hs hneg.le]
  linarith [(abs_le.mp hq).1]

end CriticalCollapse.Data223
