module

public import CriticalCollapse.Proofs.P52gData3.Estimates
public import CriticalCollapse.Proofs.P52gData3.RadiusCorner
public import CriticalCollapse.Proofs.P52gData3.Parameters

@[expose] public section

namespace CriticalCollapse.P52gData

open Set

/-- Graph node P52G-DATAR (source L.1958–1964): the landed global linear
ODE theorem supplies the minimal radius-edge carrier, with exactly its
prescribed two initial values and within-domain regularity. -/
theorem radiusEdge_exists {k : ℕ} {ε w C_H T : ℝ}
    (d : EdgeCoefficients k ε w C_H) (hT : 0 < T) (q₀ p₀ : ℝ) :
    ∃ e : RadiusEdge d T, e.radius 0 = q₀ ∧ derivWithin e.radius (Icc 0 T) 0 = p₀ := by
  obtain ⟨q, _, hregular, hq0, hp0, hode, _⟩ :=
    Ode.dataOnV0Ext_radiusOde k d.logLapse d.scalar hT q₀ p₀
  exact ⟨⟨q, hregular, hode⟩, hq0, hp0⟩

/-- Graph node P52G-DATAR (DATA-R (i)–(iv), source L.1971–1978,
P52-GAPS L.156–157): all amended radius data estimates, corner jet agreement,
lapse and radius increments, absorption, and both C-4 asymptotics. Constants
and the epsilon threshold precede all data and depend only on
`(n, |Lambda|, k, C_H)`. The only background assumptions are its frozen
classical solution, its H3/H12 Taylor coefficients, and the initial H5/H7
bounds; no global differentiability or bootstrap bound is assumed. -/
theorem p52gDatar_onDomain (n k : ℕ) (hn : 4 ≤ n) (hk : 2 ≤ k)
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
        ∀ (I J : Set ℝ) (Ω2 r φ : ℝ × ℝ → ℝ),
        IsDoubleNullSolution k Λ (I ×ˢ J) Ω2 r φ →
        UniqueDiffOn ℝ J → -ε ∈ I → (0 : ℝ) ∈ J →
        (∀ j ≤ k, d.logLapse j =
          iteratedDerivWithin j (fun V => Real.log (Ω2 (-ε,V))) J 0) →
        (∀ j ≤ k, d.scalar j = iteratedDerivWithin j (fun V => φ (-ε,V)) J 0) →
        e.radius 0 = r (-ε,0) →
        derivWithin e.radius (Icc 0 T) 0 = derivWithin (fun V => r (-ε,V)) J 0 →
        DatarEstimates e κ δ C (fun j => iteratedDerivWithin j (fun V => r (-ε,V)) J 0) := by
  dsimp only
  have hp := datar_parameter_range hn
  obtain ⟨C, U, hC, hU, hU1, hest⟩ := p52gDatar_of_corner k (by omega)
    hp.1 (by linarith : 0 ≤ C_H) (datarKappa_pos hn hΛ) hp.2.1.le hp.2.2.le
  refine ⟨C, U, hC, hU, hU1, ?_⟩
  intro ε hε hεU T hT hT1 d e hH5 hH7 I J Ω2 r φ hsol hJ hu h0 hlog hscalar hq0 hq1
  exact hest ε hε hεU T hT hT1 d e hH5 hH7 _
    (e.corner_jets hsol hJ hu h0 hT hlog hscalar hq0 hq1)

/-- Graph node P52G-DATAR (P52-GAPS L.156–157, C-4 at source
L.1976): the full amended export on a closed one-sided background slice.
The source background lies in V<=0; its local width S is arbitrary and is
quantified after C and U. Unique differentiability of this interval is
proved, so there is no additional derivative-domain premise. -/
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
        DatarEstimates e κ δ C
          (fun j => iteratedDerivWithin j (fun V => r (-ε,V)) (Icc (-S) 0) 0) := by
  dsimp only
  obtain ⟨C, U, hC, hU, hU1, hest⟩ := p52gDatar_onDomain n k hn hk hΛ hCH
  refine ⟨C, U, hC, hU, hU1, ?_⟩
  intro ε hε hεU T hT hT1 d e hH5 hH7 S hS I Ω2 r φ hsol hu hlog hscalar hq0 hq1
  exact hest ε hε hεU T hT hT1 d e hH5 hH7 I (Icc (-S) 0) Ω2 r φ hsol
    (uniqueDiffOn_Icc (by linarith)) hu ⟨by linarith, le_rfl⟩ hlog hscalar hq0 hq1

end CriticalCollapse.P52gData
