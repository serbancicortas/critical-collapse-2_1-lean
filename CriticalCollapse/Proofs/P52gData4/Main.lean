module

public import CriticalCollapse.Proofs.P52gData3.Main

@[expose] public section

namespace CriticalCollapse.P52gData4

open Set CriticalCollapse.P52gData

/-- Graph node P52G-DATAR (DATA-R (i)–(iv), P52-GAPS L.155–158, source
L.1971–1978, C-4 at L.1976): the amended data estimates for the radius ODE on
`u = -ε`, with the conclusion stated as explicit clauses in order: absorption
`C ε^w ≤ 1/2`; the supremum `P ≤ C ε^(w+1)`; radius `≤ 2ε`; pointwise outgoing
bound; radius increment; derivative bounds for orders `≤ k+1`; corner jet
agreement; derivative increments; lapse Taylor increments; and the two C-4
asymptotics (radius `= ε/2 + O(ε^(w+1))`, outgoing derivative
`= (κ/2) ε^(w+1) (1 + O(ε^δ))`). Constants `C, U` precede all data and depend
only on `(n, |Λ|, k, C_H)`. -/
theorem p52gDatar (n k : ℕ) (hn : 4 ≤ n) (hk : 2 ≤ k)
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
        C * ε ^ w ≤ 1 / 2 ∧
        radiusDerivativeSup e ≤ C * ε ^ (w + 1) ∧
        (∀ V ∈ Icc 0 T, e.radius V ≤ 2 * ε) ∧
        (∀ V ∈ Icc 0 T, |derivWithin e.radius (Icc 0 T) V| ≤ C * ε ^ (w + 1)) ∧
        (∀ V ∈ Icc 0 T,
          |e.radius V - iteratedDerivWithin 0 (fun V => r (-ε,V)) (Icc (-S) 0) 0| ≤
            C * ε ^ (w + 1) * V) ∧
        (∀ j ≤ k + 1, ∀ V ∈ Icc 0 T,
          |iteratedDerivWithin j e.radius (Icc 0 T) V| ≤ C * ε ^ (j * w + 1)) ∧
        (∀ j ≤ k + 1, iteratedDerivWithin j e.radius (Icc 0 T) 0 =
          iteratedDerivWithin j (fun V => r (-ε,V)) (Icc (-S) 0) 0) ∧
        (∀ i ≤ k - 1, ∀ V ∈ Icc 0 T,
          |iteratedDerivWithin (i + 1) e.radius (Icc 0 T) V -
              iteratedDerivWithin (i + 1) (fun V => r (-ε,V)) (Icc (-S) 0) 0| ≤
            C * ε ^ ((i + 2) * w + 1) * V) ∧
        (∀ i ≤ k - 1, ∀ V ∈ Icc 0 T,
          |iteratedDerivWithin i (Ode.taylorPoly k d.logLapse) (Icc 0 T) V -
              d.logLapse i| ≤ C * ε ^ ((i + 1) * w) * V) ∧
        (∀ V ∈ Icc 0 T, |e.radius V - ε / 2| ≤ C * ε ^ (w + 1)) ∧
        (∀ V ∈ Icc 0 T, ∃ error : ℝ, |error| ≤ C * ε ^ δ ∧
          derivWithin e.radius (Icc 0 T) V = (κ / 2) * ε ^ (w + 1) * (1 + error)) := by
  dsimp only
  obtain ⟨C, U, hC, hU, hU1, hest⟩ := CriticalCollapse.P52gData.p52gDatar n k hn hk hΛ hCH
  refine ⟨C, U, hC, hU, hU1, ?_⟩
  intro ε hε hεU T hT hT1 d e hH5 hH7 S hS I Ω2 r φ hsol hu hlog hscalar hq0 hq1
  have h := hest ε hε hεU T hT hT1 d e hH5 hH7 S hS I Ω2 r φ hsol hu hlog hscalar hq0 hq1
  exact ⟨h.absorption, h.supremum, h.radius, h.outgoing, h.radiusIncrement, h.derivatives,
    h.corner, h.derivativeIncrements, h.lapseIncrements, h.radiusC4, h.outgoingC4⟩

end CriticalCollapse.P52gData4
