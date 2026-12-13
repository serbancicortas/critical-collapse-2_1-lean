module

public import CriticalCollapse.Proofs.Upg277.H4MixSlice

@[expose] public section
namespace CriticalCollapse.H4Glue
open Set B0.Hyp51

/-- Graph node H4-MIX (H4-CHECK L81–85, L280): the six-term identity,
with the top mixed derivative taken within the u interval. The same
statement applies to either null coordinate system. The source C3
solution supplies the wave equation; no fourth scalar regularity is used. -/
theorem h4Mix {Q : Rectangle} {Λ : ℝ} {Ω r φ : ℝ × ℝ → ℝ}
    (hsol : IsDoubleNullSolution 3 Λ Q.domain Ω r φ)
    (hr : ∀ q ∈ Q.domain, 0 < r q) {p : ℝ × ℝ} (hp : p ∈ Q.domain) :
    derivWithin (fun u => v Q 3 φ (u,p.2)) Q.I p.1 =
      -(2*r p)⁻¹*(5*v Q 1 r p*v Q 2 (partialU Q.domain φ) p+
        4*v Q 2 r p*v Q 1 (partialU Q.domain φ) p+
        partialU Q.domain r p*v Q 3 φ p+
        2*v Q 1 (partialU Q.domain r) p*v Q 2 φ p+
        v Q 2 (partialU Q.domain r) p*v Q 1 φ p+
        v Q 3 r p*partialU Q.domain φ p) := by
  exact (Upg277.h4Mix_slice_of_solution hsol hr hp).derivWithin
    (Calc.uniqueDiffOn_of_ordConnected Q.ordI Q.nontrivialI p.1 hp.1)

end CriticalCollapse.H4Glue
