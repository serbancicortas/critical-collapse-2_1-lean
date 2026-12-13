module

public import CriticalCollapse.Model.IsDoubleNullSolution
public import CriticalCollapse.Section2.HasCenterData
public import CriticalCollapse.Section3.PhiCenterLog
public import CriticalCollapse.Section3.GarfinklePhi
public import CriticalCollapse.Section3.GarfinkleOmega2
public import CriticalCollapse.Proofs.GarfProv.Solves

/-!
# Provider for `CriticalCollapse.garfinkleSolves`

Implementation module registered in the frozen-anchor manifest. Sealed under
: it restates the frozen statement verbatim and proves it by the audited
landed proof `CriticalCollapse.GarfProv.garfinkleSolves_proof`. It must not import the
frozen anchor `CriticalCollapse.Section3.GarfinkleSolves`.
-/

public section

namespace CriticalCollapse.Internal

theorem garfinkleSolves (c : ℝ) :
    (∀ k : ℕ, 2 ≤ k → IsDoubleNullSolution k 0 garfinkleDomain (garfinkleOmega2 c) garfinkleR
      (garfinklePhi c)) ∧
    HasCenterData garfinkleDomain (phiCenterLog c) (garfinkleOmega2 c) garfinkleR
      (garfinklePhi c) :=
  CriticalCollapse.GarfProv.garfinkleSolves_proof c

end CriticalCollapse.Internal

end
