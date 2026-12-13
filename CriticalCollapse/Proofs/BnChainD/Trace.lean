module

public import CriticalCollapse.Proofs.Bnc293.Trace

@[expose] public section

set_option autoImplicit false

namespace CriticalCollapse.BnChainD

open Set Filter Topology

/-- Graph node BNC-05#trace, source trace argument for all three
fields: continuity of the prescribed
parameter data, the route's C¹ segment bound and its continuous
extension identify the complete closed top-edge trace. The index
0,1,2 denotes Omega²,r,phi. This reuses the proved scalar argument;
the continuity assumptions here are analytic inputs, not an asserted
full BNC-02 predecessor export. -/
theorem bnc05_trace_from_parameter_data {uIn u₀ X C ε₀ : ℝ}
    (hu : uIn < u₀) (hX : u₀ < X)
    {ε : ℕ → ℝ} (hε : Tendsto ε atTop (𝓝 ε₀))
    {u : ℝ → ℝ} (hucont : ContinuousAt u ε₀) (hu₀ : u ε₀ = u₀)
    {data : ℝ → ℝ → Fin 3 → ℝ}
    (hdata : ∀ ξ ∈ Ioo u₀ X, ∀ j, ContinuousAt (fun e => data e ξ j) ε₀)
    {f f' : ℕ → ℝ → ℝ → Fin 3 → ℝ} {Q : ℝ → ℝ → Fin 3 → ℝ}
    (hQu : ∀ ξ ∈ Ioo u₀ X, ∀ j,
      ContinuousOn (fun t => Q t ξ j) (Icc uIn u₀))
    (hQedge : ∀ j, ContinuousOn (fun ξ => Q u₀ ξ j) (Icc u₀ X))
    (hDedge : ∀ j, ContinuousOn (fun ξ => data ε₀ ξ j) (Icc u₀ X))
    (hconv : ∀ ξ ∈ Ioo u₀ X, ∀ t ∈ Ico uIn u₀, ∀ j,
      Tendsto (fun k => f k t ξ j) atTop (𝓝 (Q t ξ j)))
    (hsegments : ∀ ξ ∈ Ioo u₀ X, ∀ t ∈ Ico uIn u₀, ∀ j, ∀ᶠ k in atTop,
      ContinuousOn (fun s => f k s ξ j) (Icc t (u (ε k))) ∧
      (∀ s ∈ Icc t (u (ε k)), HasDerivWithinAt
        (fun s => f k s ξ j) (f' k s ξ j) (Icc t (u (ε k))) s) ∧
      (∀ s ∈ Icc t (u (ε k)), |f' k s ξ j| ≤ C) ∧
        f k (u (ε k)) ξ j = data (ε k) ξ j) :
    (∀ j, ∀ ξ ∈ Ioo u₀ X, ∀ t ∈ Ico uIn u₀, ∀ᶠ k in atTop,
      |f k t ξ j-data (ε k) ξ j| ≤ C*|u (ε k)-t|) ∧
    (∀ j, ∀ ξ ∈ Icc u₀ X, Q u₀ ξ j = data ε₀ ξ j) := by
  have hup : Tendsto (fun k => u (ε k)) atTop (𝓝 u₀) := by
    simpa only [hu₀, Function.comp_def] using hucont.tendsto.comp hε
  have hscalar (j : Fin 3) := Bnc293.bnc05Trace_of_inputs hu hX
    ⟨hup,fun ξ hξ => (hdata ξ hξ j).tendsto.comp hε⟩
    (fun ξ hξ => hQu ξ hξ j) (hQedge j) (hDedge j)
    (fun ξ hξ t ht => hconv ξ hξ t ht j)
    (fun ξ hξ t ht => hsegments ξ hξ t ht j)
  exact ⟨fun j => (hscalar j).1,fun j => (hscalar j).2⟩

end CriticalCollapse.BnChainD
