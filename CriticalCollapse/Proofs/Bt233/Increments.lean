module

public import CriticalCollapse.Proofs.Bt233.Development
public import CriticalCollapse.Proofs.Bt233.Edges
public import CriticalCollapse.Proofs.P52gData3.Main

@[expose] public section
namespace CriticalCollapse.Bt233
open Set

/-- Graph node P:main-proposition-auxiliary-exterior-region#bootstrap-setup
(P15, source L2056–2058): the outgoing radius and log-lapse increments
have one additional power w=c^2+1. The constants precede the cone,
epsilon, the outgoing length and the fields. The radius regularity, ODE
and initial values are exactly the D51 characteristic data. -/
theorem bootstrap_initialIncrements (n k : ℕ) (hn : 4 ≤ n) (hk : 2 ≤ k)
    (κ C_H : ℝ) (hκ : 0 < κ) (hCH : 1 ≤ C_H) :
    let w := Elem.b0c n ^ 2 + 1
    ∃ C U : ℝ, 0 < C ∧ 0 < U ∧ U ≤ 1 ∧
      ∀ uIn ε : ℝ, 0 < ε → ε < -uIn → ε ≤ U →
      ∀ T : ℝ, 0 < T → T ≤ 1 → ∀ S : ℝ, 0 < S →
      ∀ (Λ : ℝ) (Ω2 r φ : ℝ × ℝ → ℝ),
      IsDoubleNullSolution k Λ (Icc uIn (-ε) ×ˢ Icc (-S) 0) Ω2 r φ →
      |r (-ε,0) - ε/2| ≤ C_H * ε ^ (w+1) →
      |Data223.backgroundJet S ε r 1 - (κ/2) * ε ^ (w+1)| ≤
        C_H * ε ^ (w+1) * ε ^ (2-Elem.b0alpha n) →
      (∀ j : ℕ, 1 ≤ j → j ≤ k →
        |Data223.backgroundJet S ε (fun p => Real.log (Ω2 p)) j| ≤
          C_H * ε ^ ((j : ℝ)*w)) →
      (∀ j : ℕ, 1 ≤ j → j ≤ k →
        |Data223.backgroundJet S ε φ j| ≤ C_H * ε ^ ((j : ℝ)*w)) →
      ∀ y : ℝ → ℝ, ContDiffOn ℝ (k+1 : ℕ) y (Icc 0 T) →
      y 0 = r (-ε,0) →
      derivWithin y (Icc 0 T) 0 = Data223.backgroundJet S ε r 1 →
      (∀ V ∈ Icc 0 T,
        derivWithin (derivWithin y (Icc 0 T)) (Icc 0 T) V =
          deriv (Ode.taylorPoly k (Data223.backgroundJet S ε (fun p => Real.log (Ω2 p)))) V *
            derivWithin y (Icc 0 T) V -
          (deriv (Ode.taylorPoly k (Data223.backgroundJet S ε φ)) V)^2 * y V) →
      ∀ m : Data223.AuxiliaryDevelopment k Λ uIn ε T S Ω2 r φ y,
      ∀ i ≤ k-1, ∀ V ∈ Icc 0 T,
        |((partialV m.domain)^[i+1] m.radius) (-ε,V) -
          ((partialV (Icc uIn (-ε) ×ˢ Icc (-S) 0))^[i+1] r) (-ε,0)| ≤
            C * ε ^ (((i : ℝ)+2)*w+1) * V ∧
        |((partialV m.domain)^[i] (fun p => Real.log (m.lapse p))) (-ε,V) -
          ((partialV (Icc uIn (-ε) ×ˢ Icc (-S) 0))^[i]
            (fun p => Real.log (Ω2 p))) (-ε,0)| ≤
            C * ε ^ (((i : ℝ)+1)*w) * V := by
  dsimp only
  have hp := P52gData.datar_parameter_range hn
  obtain ⟨C,U,hC,hU,hU1,hest⟩ := P52gData.p52gDatar_of_corner k (by omega)
    hp.1 (by linarith : 0 ≤ C_H) hκ hp.2.1.le hp.2.2.le
  refine ⟨C,U,hC,hU,hU1,?_⟩
  intro uIn ε hε hεin hεU T hT hT1 S hS Λ Ω2 r φ hs h5 h7 hω hφ y hy hy0 hy1 heq m i hi V hV
  let d : P52gData.EdgeCoefficients k ε (Elem.b0c n ^ 2+1) C_H :=
    ⟨Data223.backgroundJet S ε (fun p => Real.log (Ω2 p)),
      Data223.backgroundJet S ε φ,hω,hφ⟩
  let e : P52gData.RadiusEdge d T := ⟨y,hy,heq⟩
  have hab : uIn < -ε := by linarith
  have hb : -ε ∈ Icc uIn (-ε) := ⟨hab.le,le_rfl⟩
  have hjets := e.corner_jets hs (uniqueDiffOn_Icc (by linarith)) hb
    (show (0 : ℝ) ∈ Icc (-S) 0 from ⟨by linarith,le_rfl⟩) hT
    (fun _ _ => rfl) (fun _ _ => rfl) hy0
    (by simpa only [e,Data223.backgroundJet,iteratedDerivWithin_one] using hy1)
  have hest' := hest ε hε hεU T hT hT1 d e (by simpa only [e,hy0] using h5)
    (by simpa only [e,hy1] using h7) _ hjets
  obtain ⟨_,htrace⟩ := development_traces hs hS hy0 m
  have hleft : ∀ t ∈ Icc 0 T, (-ε,t) ∈ m.domain :=
    fun t ht => m.contains (Or.inl ⟨rfl,ht⟩)
  have hlog : ContDiffOn ℝ k (fun p => Real.log (m.lapse p)) m.domain :=
    m.solution.2.2.1.log (fun p hp => (m.solution.2.2.2.2.2.1 p hp).ne')
  have hlogB : ContDiffOn ℝ k (fun p => Real.log (Ω2 p))
      (Icc uIn (-ε) ×ˢ Icc (-S) 0) :=
    hs.2.2.1.log (fun p hp => (hs.2.2.2.2.2.1 p hp).ne')
  constructor
  · rw [iterate_partialV_trace (uniqueDiffOn_Icc hT) m.solution.2.1 hleft (i+1)
      (m.solution.2.2.2.1.of_le (by exact_mod_cast (show i+1 ≤ k+1 by omega))) V hV]
    rw [iteratedDerivWithin_congr (fun t ht => (htrace t ht).2.2) hV]
    rw [← Data223.backgroundJet_eq_partialV hab hS hs.2.1 hs.2.2.2.1
      (show i+1 ≤ k+1 by omega)]
    exact hest'.derivativeIncrements i hi V hV
  · rw [iterate_partialV_trace (uniqueDiffOn_Icc hT) m.solution.2.1 hleft i
      (hlog.of_le (by exact_mod_cast (show i ≤ k by omega))) V hV]
    rw [iteratedDerivWithin_congr (fun t ht => (htrace t ht).2.1) hV]
    rw [← Data223.backgroundJet_eq_partialV hab hS hs.2.1 hlogB
      (show i ≤ k by omega)]
    exact hest'.lapseIncrements i hi V hV

end CriticalCollapse.Bt233
