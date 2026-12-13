-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import CriticalCollapse.Model.IsDoubleNullSolution
public import CriticalCollapse.Section2.HasCenterData
public import CriticalCollapse.Section3.PhiCenterLog
public import CriticalCollapse.Section3.GarfinklePhi
public import CriticalCollapse.Section3.GarfinkleOmega2
import CriticalCollapse.Internal.GarfinkleUnique

@[expose] public section

namespace CriticalCollapse

/-- **Proposition 3.2 (b)** (Garfinkle approximation, uniqueness part; paper L.1022–1024, with
Remark 3.1, L.1030–1032, for general `c`). For every real `c`, every classical C² solution
(Def. 2.3, k=2) on `D₀ = {u ≤ v < 0}` of the double-null system with `Λ = 0`, in a
centre-normalized gauge with
initial data at the centre given by `φ_Γ(u) = -c log(-u)`, is the Garfinkle triple
`(Ω²_Gar, r_Gar, φ_Gar)` on `D₀`. -/
theorem garfinkleUnique (c : ℝ) (Ω2 r φ : ℝ × ℝ → ℝ)
    (hsol : IsDoubleNullSolution 2 0 garfinkleDomain Ω2 r φ)
    (hcen : HasCenterData garfinkleDomain (phiCenterLog c) Ω2 r φ) :
    Set.EqOn Ω2 (garfinkleOmega2 c) garfinkleDomain ∧ Set.EqOn r garfinkleR garfinkleDomain ∧
      Set.EqOn φ (garfinklePhi c) garfinkleDomain :=
-- FROZEN_ANCHOR_PROOF_BEGIN
  by exact CriticalCollapse.Internal.garfinkleUnique c Ω2 r φ hsol hcen
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end CriticalCollapse
-- FROZEN_ANCHOR_SUFFIX_END
