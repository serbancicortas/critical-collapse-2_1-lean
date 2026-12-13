module

public import CriticalCollapse.Proofs.P52gData4.Main

@[expose] public section

namespace CriticalCollapse.SmallB151

open Set CriticalCollapse.P52gData

/-- Smallness helper: for `p > 0`, `b > 0` there is `U > 0` with `K ε^p ≤ b` for `0 < ε ≤ U`. -/
theorem exists_small_rpow {p : ℝ} (hp : 0 < p) (K : ℝ) {b : ℝ} (hb : 0 < b) :
    ∃ U : ℝ, 0 < U ∧ ∀ ε : ℝ, 0 < ε → ε ≤ U → K * ε ^ p ≤ b := by
  have hK : 0 < |K| + 1 := by positivity
  refine ⟨(b / (|K| + 1)) ^ (1 / p), by positivity, fun ε hε hεU => ?_⟩
  have h1 : ε ^ p ≤ ((b / (|K| + 1)) ^ (1 / p)) ^ p := Real.rpow_le_rpow hε.le hεU hp.le
  rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hp.ne', Real.rpow_one] at h1
  have h2 : 0 ≤ ε ^ p := by positivity
  calc K * ε ^ p ≤ |K| * ε ^ p := by gcongr; exact le_abs_self K
    _ ≤ |K| * (b / (|K| + 1)) := by gcongr
    _ ≤ b := by
      rw [mul_div_assoc', div_le_iff₀ hK]
      nlinarith [abs_nonneg K]

/-- Graph node P:auxiliary-solutions-vanishing-on-v-0#radius-data-bootstrap
(`main-2026-12-04.tex u = -ε`,
for the solution `r_aux(-ε,·)` of the radius ODE (`e : RadiusEdge`, data `r(-ε,0)`,
`∂_V r(-ε,0)` obeying `(r on C0-)`), for all small `ε` and all `V ∈ [0,T]`
(`T ≤ 1`, which contains `[0,V_1] ⊂ [0,V_0]`; the bootstrap hypothesis `0 < ∂_V r < ε²` is
not needed and is not assumed):
`r_aux < ε`, `|∂_V² r_aux| < 2 ε^{c²+3}`, the improved bootstrap
`0 < ∂_V r_aux < ε²/2`, and the sharp estimates (auxiliary r estimates on u=-ε):
`r_aux = ε/2 + O(ε^{c²+2})`, `∂_V r_aux = (κ/2) ε^{c²+2} (1 + O(ε^{2-α}))`. -/
theorem auxiliarySolutions_radiusDataBootstrap (n k : ℕ) (hn : 4 ≤ n) (hk : 2 ≤ k)
    {Λ C_H : ℝ} (hΛ : Λ < 0) (hCH : 1 ≤ C_H) :
    let w := Elem.b0c n ^ 2 + 1
    let κ := datarKappa n Λ
    let δ := 2 - Elem.b0alpha n
    ∃ C U : ℝ, 0 < C ∧ 0 < U ∧ U ≤ 1 ∧
      ∀ ε : ℝ, 0 < ε → ε ≤ U → ∀ T : ℝ, 0 < T → T ≤ 1 →
        ∀ d : EdgeCoefficients k ε w C_H, ∀ e : RadiusEdge d T,
        |e.radius 0 - ε / 2| ≤ C_H * ε ^ (w + 1) →
        |derivWithin e.radius (Icc 0 T) 0 - (κ / 2) * ε ^ (w + 1)| ≤
          C_H * ε ^ (w + 1) * ε ^ δ →
        ∀ S : ℝ, 0 < S → ∀ (I : Set ℝ) (Ω2 r φ : ℝ × ℝ → ℝ),
        IsDoubleNullSolution k Λ (I ×ˢ Icc (-S) 0) Ω2 r φ → -ε ∈ I →
        (∀ j ≤ k, d.logLapse j =
          iteratedDerivWithin j (fun V => Real.log (Ω2 (-ε,V))) (Icc (-S) 0) 0) →
        (∀ j ≤ k, d.scalar j = iteratedDerivWithin j (fun V => φ (-ε,V)) (Icc (-S) 0) 0) →
        e.radius 0 = r (-ε,0) →
        derivWithin e.radius (Icc 0 T) 0 =
          derivWithin (fun V => r (-ε,V)) (Icc (-S) 0) 0 →
        (∀ V ∈ Icc 0 T, e.radius V < ε) ∧
        (∀ V ∈ Icc 0 T, |iteratedDerivWithin 2 e.radius (Icc 0 T) V| <
          2 * ε ^ (Elem.b0c n ^ 2 + 3)) ∧
        (∀ V ∈ Icc 0 T, 0 < derivWithin e.radius (Icc 0 T) V ∧
          derivWithin e.radius (Icc 0 T) V < ε ^ 2 / 2) ∧
        (∀ V ∈ Icc 0 T, |e.radius V - ε / 2| ≤ C * ε ^ (w + 1)) ∧
        (∀ V ∈ Icc 0 T, ∃ error : ℝ, |error| ≤ C * ε ^ δ ∧
          derivWithin e.radius (Icc 0 T) V = (κ / 2) * ε ^ (w + 1) * (1 + error)) := by
  dsimp only
  have hmain := CriticalCollapse.P52gData4.p52gDatar n k hn hk hΛ hCH
  dsimp only at hmain
  obtain ⟨C, U, hC, hU, hU1, hest⟩ := hmain
  have hc2 : 0 < Elem.b0c n ^ 2 := by
    have := Elem.b0Par_c_pos n hn
    positivity
  have hκ : 0 < datarKappa n Λ := datarKappa_pos hn hΛ
  have hδ := (Elem.b0Par_two_sub_alpha n hn).2
  set c2 := Elem.b0c n ^ 2 with hc2def
  set δ := 2 - Elem.b0alpha n with hδdef
  obtain ⟨U1, hU1p, hU1h⟩ := exists_small_rpow (p := c2 + 1) (by linarith) C (b := 1 / 4) (by norm_num)
  obtain ⟨U2, hU2p, hU2h⟩ := exists_small_rpow (p := c2) hc2 C (b := 1) (by norm_num)
  obtain ⟨U3, hU3p, hU3h⟩ := exists_small_rpow (p := δ) hδ.1 C (b := 1 / 2) (by norm_num)
  obtain ⟨U4, hU4p, hU4h⟩ := exists_small_rpow (p := c2) hc2 (3 / 2 * datarKappa n Λ) (b := 1 / 2)
    (by norm_num)
  refine ⟨C, min U (min U1 (min U2 (min U3 U4))), hC, by positivity,
    (min_le_left _ _).trans hU1, ?_⟩
  intro ε hε hεU T hT hT1 d e hH5 hH7 S hS I Ω2 r φ hsol hu hlog hscalar hq0 hq1
  have hεU' : ε ≤ U := hεU.trans (min_le_left _ _)
  have hεU1 : ε ≤ U1 := hεU.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hεU2 : ε ≤ U2 :=
    hεU.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hεU3 : ε ≤ U3 := hεU.trans ((min_le_right _ _).trans ((min_le_right _ _).trans
    ((min_le_right _ _).trans (min_le_left _ _))))
  have hεU4 : ε ≤ U4 := hεU.trans ((min_le_right _ _).trans ((min_le_right _ _).trans
    ((min_le_right _ _).trans (min_le_right _ _))))
  have h := hest ε hε hεU' T hT hT1 d e hH5 hH7 S hS I Ω2 r φ hsol hu hlog hscalar hq0 hq1
  obtain ⟨-, -, -, -, -, hder, -, -, -, hr4, hout⟩ := h
  have a1 := hU1h ε hε hεU1
  have a2 := hU2h ε hε hεU2
  have a3 := hU3h ε hε hεU3
  have a4 := hU4h ε hε hεU4
  have hεw : ε ^ (c2 + 1 + 1) = ε * ε ^ (c2 + 1) := by
    rw [Real.rpow_add hε, Real.rpow_one, mul_comm]
  refine ⟨?_, ?_, ?_, hr4, hout⟩
  · intro V hV
    have h1 := hr4 V hV
    have h2 : C * ε ^ (c2 + 1 + 1) ≤ ε / 4 := by
      rw [hεw]
      nlinarith [mul_pos hε hε]
    have := (abs_le.mp h1).2
    linarith
  · intro V hV
    have h1 := hder 2 (by omega) V hV
    have e1 : ε ^ (2 * (c2 + 1) + 1) = ε ^ (c2 + 3) * ε ^ c2 := by
      rw [← Real.rpow_add hε]; congr 1; ring
    have hpos : 0 < ε ^ (c2 + 3) := by positivity
    have hp2 : 0 ≤ ε ^ c2 := by positivity
    have : C * ε ^ (2 * (c2 + 1) + 1) < 2 * ε ^ (c2 + 3) := by
      rw [e1]
      have hCe : C * ε ^ c2 ≤ 1 := a2
      calc C * (ε ^ (c2 + 3) * ε ^ c2) = ε ^ (c2 + 3) * (C * ε ^ c2) := by ring
        _ ≤ ε ^ (c2 + 3) * 1 := by gcongr
        _ < 2 * ε ^ (c2 + 3) := by linarith
    have h1' : |iteratedDerivWithin 2 e.radius (Icc 0 T) V| ≤ C * ε ^ (2 * (c2 + 1) + 1) := by
      simpa using h1
    linarith
  · intro V hV
    obtain ⟨err, herr, hd⟩ := hout V hV
    have herr' : |err| ≤ 1 / 2 := herr.trans a3
    have hpos : 0 < ε ^ (c2 + 1 + 1) := by positivity
    have herr2 := abs_le.mp herr'
    rw [hd]
    have hk0 : 0 < datarKappa n Λ / 2 * ε ^ (c2 + 1 + 1) := by positivity
    refine ⟨by nlinarith, ?_⟩
    have hε2 : ε ^ (c2 + 1 + 1) = ε ^ 2 * ε ^ c2 := by
      rw [show (c2 + 1 + 1) = 2 + c2 by ring, Real.rpow_add hε]
      norm_num
    have hq : 3 / 2 * datarKappa n Λ * ε ^ c2 ≤ 1 / 2 := a4
    have hε2p : 0 < ε ^ 2 := by positivity
    have hcp : 0 ≤ ε ^ c2 := by positivity
    calc datarKappa n Λ / 2 * ε ^ (c2 + 1 + 1) * (1 + err)
        ≤ datarKappa n Λ / 2 * ε ^ (c2 + 1 + 1) * (3 / 2) := by
          gcongr; linarith
      _ = ε ^ 2 * (3 / 4 * datarKappa n Λ * ε ^ c2) := by rw [hε2]; ring
      _ ≤ ε ^ 2 * (1 / 4) := by gcongr; linarith
      _ < ε ^ 2 / 2 := by linarith

end CriticalCollapse.SmallB151
