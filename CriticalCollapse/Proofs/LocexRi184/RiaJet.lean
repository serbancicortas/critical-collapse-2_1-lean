module

public import CriticalCollapse.Proofs.LocexRi184.ThirdScalar
public import CriticalCollapse.Proofs.LocexRi184.ThirdRadius
public import CriticalCollapse.Proofs.LocexRi184.CompareThird

@[expose] public section

namespace CriticalCollapse.LocexRi184

open Set DoubleNull

/-- Graph node RIA-JET (RI-GAPS-A L82–88, L105–145): all centre jets, in the
source order, for arbitrary real Lambda. The C² conclusions are unconditional; each
higher-regularity clause retains exactly its own C³/C¹ hypothesis. In particular the
second-order clause does not require C³ scalar regularity. All derivatives are within
the source domain or the closed centre interval. No constant is involved. -/
theorem riaJet_centreJets (C : J0c.RegularCentre)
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
      partialV C.D (fun q => Real.log (C.lapse q)) (s,s) = 0) := by
  obtain ⟨pu, pv, puv, puu, pvv, ru, ruv, ruu, rvv⟩ := riaJet_secondOrder C hs
  exact ⟨pu, pv, puv, puu, pvv,
    fun hr hφ => riaJet_scalarThirdRhoT C hr hφ hs,
    ru, ruv, ruu, rvv,
    fun hr hQ => (riaJet_radiusThird C hr hQ hone hs).1,
    fun hlog => riaJet_lapseLogC1 C hlog hpos hone hRay hs⟩

/-- Graph node RIA-JET (RI-GAPS-A L139–145; arXiv v1 L.1180): the vanishing
difference jets against the frozen Garfinkle triple with the same centre datum.
The order-two conclusion uses C² alone; third scalar jets and first lapse jets carry
their source regularity conditions explicitly. Distinct within-domain derivatives
are retained for the solution and for the Garfinkle triple on D₀. -/
theorem riaJet_garfinkleDifference (C : J0c.RegularCentre) (c : ℝ)
    (hpos : ∀ p ∈ C.D, 0 < C.lapse p)
    (hg : ∀ s ∈ Icc C.a C.b, C.scalar (s,s) = -c * Real.log (-s))
    (hone : ∀ s ∈ Icc C.a C.b, C.lapse (s,s) = 1)
    (hRay : ∀ p ∈ C.D,
      partialV C.D (fun q => (C.lapse q)⁻¹ * partialV C.D C.radius q) p =
        -((C.lapse p)⁻¹ * C.radius p * partialV C.D C.scalar p ^ 2))
    {s : ℝ} (hs : s ∈ Icc C.a C.b) :
    C.radius (s,s) - garfinkleR (s,s) = 0 ∧
    partialU C.D C.radius (s,s) - partialU garfinkleDomain garfinkleR (s,s) = 0 ∧
    partialV C.D C.radius (s,s) - partialV garfinkleDomain garfinkleR (s,s) = 0 ∧
    partialU C.D (partialU C.D C.radius) (s,s) - partialU garfinkleDomain (partialU garfinkleDomain garfinkleR) (s,s) = 0 ∧
    partialU C.D (partialV C.D C.radius) (s,s) - partialU garfinkleDomain (partialV garfinkleDomain garfinkleR) (s,s) = 0 ∧
    partialV C.D (partialV C.D C.radius) (s,s) - partialV garfinkleDomain (partialV garfinkleDomain garfinkleR) (s,s) = 0 ∧
    C.scalar (s,s) - garfinklePhi c (s,s) = 0 ∧
    partialU C.D C.scalar (s,s) - partialU garfinkleDomain (garfinklePhi c) (s,s) = 0 ∧
    partialV C.D C.scalar (s,s) - partialV garfinkleDomain (garfinklePhi c) (s,s) = 0 ∧
    partialU C.D (partialU C.D C.scalar) (s,s) - partialU garfinkleDomain (partialU garfinkleDomain (garfinklePhi c)) (s,s) = 0 ∧
    partialU C.D (partialV C.D C.scalar) (s,s) - partialU garfinkleDomain (partialV garfinkleDomain (garfinklePhi c)) (s,s) = 0 ∧
    partialV C.D (partialV C.D C.scalar) (s,s) - partialV garfinkleDomain (partialV garfinkleDomain (garfinklePhi c)) (s,s) = 0 ∧
    (ContDiffOn ℝ 3 C.radius C.D → ContDiffOn ℝ 3 C.scalar C.D →
      partialU C.D (partialU C.D (partialU C.D C.scalar)) (s,s) -
        partialU garfinkleDomain (partialU garfinkleDomain (partialU garfinkleDomain (garfinklePhi c))) (s,s) = 0 ∧
      partialU C.D (partialU C.D (partialV C.D C.scalar)) (s,s) -
        partialU garfinkleDomain (partialU garfinkleDomain (partialV garfinkleDomain (garfinklePhi c))) (s,s) = 0 ∧
      partialU C.D (partialV C.D (partialV C.D C.scalar)) (s,s) -
        partialU garfinkleDomain (partialV garfinkleDomain (partialV garfinkleDomain (garfinklePhi c))) (s,s) = 0 ∧
      partialV C.D (partialV C.D (partialV C.D C.scalar)) (s,s) -
        partialV garfinkleDomain (partialV garfinkleDomain (partialV garfinkleDomain (garfinklePhi c))) (s,s) = 0) ∧
    (ContDiffOn ℝ 1 (fun q => Real.log (C.lapse q)) C.D →
      Real.log (C.lapse (s,s)) - Real.log (garfinkleOmega2 c (s,s)) = 0 ∧
      partialU C.D (fun q => Real.log (C.lapse q)) (s,s) -
        partialU garfinkleDomain (fun q => Real.log (garfinkleOmega2 c q)) (s,s) = 0 ∧
      partialV C.D (fun q => Real.log (C.lapse q)) (s,s) -
        partialV garfinkleDomain (fun q => Real.log (garfinkleOmega2 c q)) (s,s) = 0) := by
  obtain ⟨r0, ru, rv, ruu, ruv, rvv, p0, pu, pv, puu, puv, pvv⟩ :=
    riaJet_garfinkleDifferenceSecond C c hg hs
  exact ⟨r0, ru, rv, ruu, ruv, rvv, p0, pu, pv, puu, puv, pvv,
    fun hr hφ => riaJet_garfinkleDifferenceThird C c hg hr hφ hs,
    fun hlog => riaJet_garfinkleDifferenceLapse C c
      (hlog.exp.congr (fun p hp => (Real.exp_log (hpos p hp)).symm)) hone hRay hs⟩

end CriticalCollapse.LocexRi184
