module

public import CriticalCollapse.Proofs.Ext.LinearODE

@[expose] public section

/-!
# Transport uniqueness for the auxiliary vanishing jets

The paper obtains the one-sided V-jets on V = 0 by differentiating its three wave equations,
then applies uniqueness for the resulting triangular linear ODE in u (source:
 §1.3, proof notes; arXiv v1 L.2030–2032). This file proves the ODE uniqueness
step for a finite jet vector. The derivation of the jet equations from the PDE remains a separate
step of graph node P:auxiliary-solutions-vanishing-on-v-0#jets-at-u-eps-and-transport.
-/

namespace CriticalCollapse
namespace Bnc04

open Set

/-- Graph node P:auxiliary-solutions-vanishing-on-v-0#jets-at-u-eps-and-transport
(`main-2026-12-04.tex` L.1981; §1.3): if two finite vectors of one-sided
jets satisfy the same continuous linear transport system along `[u_in,-epsilon]` and have equal
initial values at `u=-epsilon`, then all their components agree along `V=0`. This is the ODE
uniqueness step, conditional on deriving the transport equations for the jets. -/
theorem auxiliaryVanishingJets_transportAgreement
    {N : ℕ} {uIn uEps : ℝ} {A : ℝ → (Fin N → ℝ) →L[ℝ] (Fin N → ℝ)}
    {b : ℝ → (Fin N → ℝ)} {jAux jBg : ℝ → Fin N → ℝ}
    (hInterval : uIn ≤ uEps)
    (hA : ContinuousOn A (Icc uIn uEps))
    (hAux : ∀ u ∈ Icc uIn uEps,
      HasDerivWithinAt jAux (A u (jAux u) + b u) (Icc uIn uEps) u)
    (hBg : ∀ u ∈ Icc uIn uEps,
      HasDerivWithinAt jBg (A u (jBg u) + b u) (Icc uIn uEps) u)
    (hInitial : jAux uEps = jBg uEps) :
    EqOn jAux jBg (Icc uIn uEps) := by
  have hEps : uEps ∈ Icc uIn uEps := ⟨hInterval, le_rfl⟩
  exact Ext.linearODE_unique hA hEps hAux hBg hInitial

end Bnc04
end CriticalCollapse
