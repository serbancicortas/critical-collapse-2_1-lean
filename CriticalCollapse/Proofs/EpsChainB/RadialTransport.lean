module

public import CriticalCollapse.Proofs.BdBondi.Identities
public import CriticalCollapse.Proofs.Cont180.DnAlgebra2
public import CriticalCollapse.Proofs.EpsChainB.GammaIdentity

@[expose] public section
namespace CriticalCollapse.EpsChainB
open Set DoubleNull BdBondi Gt36

/-- Graph node P:region-ii-epsilon-part-1-proposition#bondi-dr2-phi-transport,
RR-O2 §8.2: the exact commutator of the incoming derivative and the
Bondi radial pullback, with the original closed-domain derivatives. -/
theorem radial_partialU_commutator
    {D : Set (ℝ × ℝ)} {r f : ℝ × ℝ → ℝ}
    (hD : UniqueDiffOn ℝ D) (hclosure : D ⊆ closure (interior D))
    (hr : ContDiffOn ℝ 2 r D) (hf : ContDiffOn ℝ 2 f D)
    {p : ℝ × ℝ} (hp : p ∈ D) (hv : partialV D r p ≠ 0) :
    partialU D (radial D r f) p = radial D r (partialU D f) p-
      (partialU D (partialV D r) p/partialV D r p)*radial D r f p := by
  unfold radial
  rw [Cont180.partialU_div' (hD p hp) hv
    (differentiableWithinAt_partialV hf hD hp)
    (differentiableWithinAt_partialV hr hD hp),
    Calc.partialV_partialU_comm hD hclosure hf hp]
  field_simp

/-- Graph node P:region-ii-epsilon-part-1-proposition#bondi-dr2-phi-transport,
RR-O2 §8.2: the first radial scalar transport equation follows from the
primitive scalar and radius equations; its coefficient is derived. -/
theorem bondiFirst_transport
    {D : Set (ℝ × ℝ)} {Λ : ℝ} {Ω r φ : ℝ × ℝ → ℝ}
    (hsol : IsDoubleNullSolution 2 Λ D Ω r φ)
    {p : ℝ × ℝ} (hp : p ∈ D) (hr : r p ≠ 0) (hv : partialV D r p ≠ 0) :
    partialU D (radial D r φ) p =
      -(partialU D r p/(2*r p)+(Λ/2)*bondiGamma D Ω r p*r p)*radial D r φ p-
        partialU D φ p/(2*r p) := by
  have hD := hsol.2.1
  have hr2 : ContDiffOn ℝ 2 r D := hsol.2.2.2.1.of_le (by norm_num)
  have hφ2 : ContDiffOn ℝ 2 φ D := hsol.2.2.2.2.1
  have hφeq := (hsol.2.2.2.2.2.2 p hp).1
  have hreq := (hsol.2.2.2.2.2.2 p hp).2.1
  unfold radial bondiGamma
  rw [Cont180.partialU_div' (hD p hp) hv
    (differentiableWithinAt_partialV hφ2 hD hp)
    (differentiableWithinAt_partialV hr2 hD hp)]
  field_simp [hr,hv]
  linear_combination partialV D r p*hφeq-
    r p*partialV D φ p*hreq

end CriticalCollapse.EpsChainB
