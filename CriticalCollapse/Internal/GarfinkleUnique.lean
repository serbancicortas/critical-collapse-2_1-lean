module

public import CriticalCollapse.Model.IsDoubleNullSolution
public import CriticalCollapse.Section2.HasCenterData
public import CriticalCollapse.Section3.PhiCenterLog
public import CriticalCollapse.Section3.GarfinklePhi
public import CriticalCollapse.Section3.GarfinkleOmega2
public import CriticalCollapse.Proofs.GarfProv.Unique

/-!
# Provider for `CriticalCollapse.garfinkleUnique`

Implementation module registered in the frozen-anchor manifest. Sealed under
: it restates the frozen statement verbatim and proves it by the audited
landed proof `CriticalCollapse.GarfProv.garfinkleUnique_proof`. It must not import the
frozen anchor `CriticalCollapse.Section3.GarfinkleUnique`.
-/

public section

namespace CriticalCollapse.Internal

theorem garfinkleUnique (c : ℝ) (Ω2 r φ : ℝ × ℝ → ℝ)
    (hsol : IsDoubleNullSolution 2 0 garfinkleDomain Ω2 r φ)
    (hcen : HasCenterData garfinkleDomain (phiCenterLog c) Ω2 r φ) :
    Set.EqOn Ω2 (garfinkleOmega2 c) garfinkleDomain ∧ Set.EqOn r garfinkleR garfinkleDomain ∧
      Set.EqOn φ (garfinklePhi c) garfinkleDomain :=
  CriticalCollapse.GarfProv.garfinkleUnique_proof c Ω2 r φ hsol hcen

end CriticalCollapse.Internal

end
