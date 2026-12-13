module

public import CriticalCollapse.Proofs.LocexRi184.RiaJet
public import CriticalCollapse.Proofs.LocexRi184.DifferenceWithin
public import CriticalCollapse.Proofs.LocexRi184.SolutionCentre

@[expose] public section

namespace CriticalCollapse.LocexRi184

open Set DoubleNull

/-- Graph node RIA-JET (RI-GAPS-A L82–88, L105–145): complete source conclusion,
in order (i), (ii), (iii), (iv), followed by the vanishing difference jets for the
Garfinkle triple with the same centre datum. The last clause applies on the source
Region I domain in D₀. The separate regularity implications are the source's C²,
C³ and logarithmic C¹ cases; they are not assumptions of unproved predecessors. -/
theorem riaJet (C : J0c.RegularCentre)
    (hpos : ∀ p ∈ C.D, 0 < C.lapse p)
    (hone : ∀ s ∈ Icc C.a C.b, C.lapse (s,s) = 1)
    (hRay : ∀ p ∈ C.D,
      partialV C.D (fun q => (C.lapse q)⁻¹ * partialV C.D C.radius q) p =
        -((C.lapse p)⁻¹ * C.radius p * partialV C.D C.scalar p ^ 2))
    {s : ℝ} (hs : s ∈ Icc C.a C.b) :
    let g₁ := derivWithin C.trace (Icc C.a C.b) s
    let g₂ := derivWithin (derivWithin C.trace (Icc C.a C.b)) (Icc C.a C.b) s
    let g₃ := derivWithin (derivWithin (derivWithin C.trace (Icc C.a C.b))
      (Icc C.a C.b)) (Icc C.a C.b) s
    partialU C.D C.scalar (s,s) = g₁ / 2 ∧
    partialV C.D C.scalar (s,s) = g₁ / 2 ∧
    partialU C.D (partialV C.D C.scalar) (s,s) = g₂ / 8 ∧
    partialU C.D (partialU C.D C.scalar) (s,s) = 3 * g₂ / 8 ∧
    partialV C.D (partialV C.D C.scalar) (s,s) = 3 * g₂ / 8 ∧
    (ContDiffOn ℝ 3 C.radius C.D → ContDiffOn ℝ 3 C.scalar C.D →
      partialRho C.D (partialRho C.D (partialRho C.D C.scalar)) (s,s) = 0 ∧
      partialT C.D (partialT C.D (partialT C.D C.scalar)) (s,s) = g₃ ∧
      partialT C.D (partialT C.D (partialRho C.D C.scalar)) (s,s) = 0 ∧
      partialT C.D (partialRho C.D (partialRho C.D C.scalar)) (s,s) = g₃ / 2) ∧
    partialU C.D C.radius (s,s) = -1 / 2 ∧
    partialU C.D (partialV C.D C.radius) (s,s) = 0 ∧
    partialU C.D (partialU C.D C.radius) (s,s) = 0 ∧
    partialV C.D (partialV C.D C.radius) (s,s) = 0 ∧
    (ContDiffOn ℝ 3 C.radius C.D → ContDiffOn ℝ 1 C.lapse C.D →
      partialRho C.D (partialRho C.D (partialRho C.D C.radius)) (s,s) = -2 * C.Λ) ∧
    (ContDiffOn ℝ 1 (fun q => Real.log (C.lapse q)) C.D →
      Real.log (C.lapse (s,s)) = 0 ∧
      partialU C.D (fun q => Real.log (C.lapse q)) (s,s) = 0 ∧
      partialV C.D (fun q => Real.log (C.lapse q)) (s,s) = 0) ∧
    (∀ c : ℝ, C.D ⊆ garfinkleDomain →
      (∀ t ∈ Icc C.a C.b, C.scalar (t,t) = -c * Real.log (-t)) →
      (∀ i j : ℕ, i+j ≤ 2 →
        (partialU C.D)^[i] ((partialV C.D)^[j] (fun q => C.radius q - garfinkleR q)) (s,s) = 0) ∧
      (∀ i j : ℕ, i+j ≤ 2 →
        (partialU C.D)^[i] ((partialV C.D)^[j] (fun q => C.scalar q - garfinklePhi c q)) (s,s) = 0) ∧
      (ContDiffOn ℝ 3 C.radius C.D → ContDiffOn ℝ 3 C.scalar C.D →
        ∀ i j : ℕ, i+j = 3 →
          (partialU C.D)^[i] ((partialV C.D)^[j] (fun q => C.scalar q - garfinklePhi c q)) (s,s) = 0) ∧
      (ContDiffOn ℝ 1 (fun q => Real.log (C.lapse q)) C.D →
        Real.log (C.lapse (s,s)) - Real.log (garfinkleOmega2 c (s,s)) = 0 ∧
        partialU C.D (fun q => Real.log (C.lapse q) - Real.log (garfinkleOmega2 c q)) (s,s) = 0 ∧
        partialV C.D (fun q => Real.log (C.lapse q) - Real.log (garfinkleOmega2 c q)) (s,s) = 0)) := by
  obtain ⟨pu, pv, puv, puu, pvv, p3, ru, ruv, ruu, rvv, r3, lapse⟩ :=
    riaJet_centreJets C hpos hone hRay hs
  exact ⟨pu, pv, puv, puu, pvv, p3, ru, ruv, ruu, rvv, r3, lapse,
    fun c hsub hg => riaJet_garfinkleDifferenceWithin C c hsub hg hpos hone hRay hs⟩

end CriticalCollapse.LocexRi184
