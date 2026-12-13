module

public import CriticalCollapse.Proofs.Bnc04b.RadiusJets

@[expose] public section
namespace CriticalCollapse.ExtOwnerD
open Set

/-- Graph node P52P-JET, determination clause: two classical developments with the same ingoing trace and
outgoing corner jets have the same full ingoing jet families. The two
transverse intervals may lie on opposite sides of the characteristic.
No Taylor restriction on the outgoing data is imposed. -/
theorem p52pJet_determined {k : ℕ} {Λ : ℝ}
    (N : Bnc04b.AuxiliaryJetInterface k Λ)
    (hinitφ : ∀ j ≤ k, ((partialV (Icc N.a N.b ×ˢ N.J))^[j] N.left.φ) (N.b,N.x0) =
      ((partialV (Icc N.a N.b ×ˢ N.K))^[j] N.right.φ) (N.b,N.x0))
    (hinitω : ∀ j ≤ k, ((partialV (Icc N.a N.b ×ˢ N.J))^[j]
      (fun p => Real.log (N.left.Ω2 p))) (N.b,N.x0) =
      ((partialV (Icc N.a N.b ×ˢ N.K))^[j] (fun p => Real.log (N.right.Ω2 p))) (N.b,N.x0))
    (hinitR : partialV (Icc N.a N.b ×ˢ N.J) N.left.r (N.b,N.x0) =
      partialV (Icc N.a N.b ×ˢ N.K) N.right.r (N.b,N.x0)) :
    ∀ u ∈ Icc N.a N.b,
      (∀ j ≤ k+1, ((partialV (Icc N.a N.b ×ˢ N.J))^[j] N.left.r) (u,N.x0) =
        ((partialV (Icc N.a N.b ×ˢ N.K))^[j] N.right.r) (u,N.x0)) ∧
      (∀ j ≤ k, ((partialV (Icc N.a N.b ×ˢ N.J))^[j]
        (fun p => Real.log (N.left.Ω2 p))) (u,N.x0) =
        ((partialV (Icc N.a N.b ×ˢ N.K))^[j] (fun p => Real.log (N.right.Ω2 p))) (u,N.x0)) ∧
      (∀ j ≤ k, ((partialV (Icc N.a N.b ×ˢ N.J))^[j] N.left.φ) (u,N.x0) =
        ((partialV (Icc N.a N.b ×ˢ N.K))^[j] N.right.φ) (u,N.x0)) := by
  exact Bnc04b.auxiliaryVanishingJets_transport_of_initial N hinitφ hinitω hinitR

end CriticalCollapse.ExtOwnerD
