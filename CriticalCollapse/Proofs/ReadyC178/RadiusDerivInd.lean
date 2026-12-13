module

public import Mathlib
public import CriticalCollapse.Proofs.P52gData4.Main

@[expose] public section

namespace CriticalCollapse.ReadyC178

open Set CriticalCollapse.P52gData

/-- Graph node `P:auxiliary-solutions-vanishing-on-v-0#radius-data-derivative-induction`
(`main-2026-12-04.tex` L1977, L1981; P52-GAPS Lemma DATA-R, L155-158): on `u = -ε`, for the
solution `r_aux(-ε,·)` of the radius ODE (`e : RadiusEdge`, data matching the background
at `V = 0`, `(r on C0-)` as the two `H5`, `H7` data bounds), for all small `ε`, every
`0 ≤ i ≤ k+1` and `V ∈ [0,T]`:
`|∂_V^i r_aux|(-ε,V) ≤ C ε^{i(c²+1)+1}`, with `C, U` depending only on `(n,|Λ|,k,C_H)`.
The bootstrap bounds of the predecessor are not assumed (DATA-R gives them directly). -/
theorem radiusDataDerivativeInduction_root (n k : ℕ) (hn : 4 ≤ n) (hk : 2 ≤ k)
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
        ∀ i ≤ k + 1, ∀ V ∈ Icc 0 T,
          |iteratedDerivWithin i e.radius (Icc 0 T) V| ≤ C * ε ^ ((i : ℝ) * w + 1) := by
  dsimp only
  obtain ⟨C, U, hC, hU, hU1, hest⟩ := CriticalCollapse.P52gData4.p52gDatar n k hn hk hΛ hCH
  refine ⟨C, U, hC, hU, hU1, ?_⟩
  intro ε hε hεU T hT hT1 d e hH5 hH7 S hS I Ω2 r φ hsol hu hlog hscalar hq0 hq1
  have h := hest ε hε hεU T hT hT1 d e hH5 hH7 S hS I Ω2 r φ hsol hu hlog hscalar hq0 hq1
  exact fun i hi V hV => h.2.2.2.2.2.1 i hi V hV

end CriticalCollapse.ReadyC178
