module

public import CriticalCollapse.Proofs.GarfProv.Unique

@[expose] public section

namespace CriticalCollapse.SmallB151

open CriticalCollapse.GarfProv

/-- Graph node GARFUNIQ-PROOF ( statement, L.78-208 proof): for every
real `c`, every classical `C²` solution of the double-null system with `Λ = 0` on
`D₀ = {u ≤ v < 0}` (derivatives within `D₀`) with centre data `φ_Γ = -c log(-u)` equals the
explicit Garfinkle triple on `D₀`, including `Γ`. Exactly the landed
`GarfProv.garfinkleUnique_proof`. -/
theorem garfUniqProof (c : ℝ) (Ω2 r φ : ℝ × ℝ → ℝ)
    (hsol : IsDoubleNullSolution 2 0 garfinkleDomain Ω2 r φ)
    (hcen : HasCenterData garfinkleDomain (phiCenterLog c) Ω2 r φ) :
    Set.EqOn Ω2 (garfinkleOmega2 c) garfinkleDomain ∧ Set.EqOn r garfinkleR garfinkleDomain ∧
      Set.EqOn φ (garfinklePhi c) garfinkleDomain :=
  garfinkleUnique_proof c Ω2 r φ hsol hcen

end CriticalCollapse.SmallB151
