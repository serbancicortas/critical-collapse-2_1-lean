-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import CriticalCollapse.Model.IsDoubleNullSolution
public import CriticalCollapse.Section2.HasCenterData
public import CriticalCollapse.Section3.PhiCenterLog
public import CriticalCollapse.Section3.GarfinklePhi
public import CriticalCollapse.Section3.GarfinkleOmega2
import CriticalCollapse.Internal.GarfinkleSolves

@[expose] public section

namespace CriticalCollapse

/-- **Proposition 3.2 (a)** (Garfinkle approximation, existence part; paper L.1022–1024, with
Remark 3.1, L.1030–1032, for general `c`). For every real `c`, the triple `(Ω²_Gar, r_Gar, φ_Gar)`
given on `D₀ = {u ≤ v < 0}` by `r0 formula`, `phi0 formula` and `gamma0 formula` is a smooth
solution of the double-null system with `Λ = 0` (paper L.981–985), in a centre-normalized gauge,
with initial data at the centre `Γ = {(u, u) : u < 0}` given by `φ_Γ(u) = -c log(-u)`. -/
theorem garfinkleSolves (c : ℝ) :
    (∀ k : ℕ, 2 ≤ k → IsDoubleNullSolution k 0 garfinkleDomain (garfinkleOmega2 c) garfinkleR
      (garfinklePhi c)) ∧
    HasCenterData garfinkleDomain (phiCenterLog c) (garfinkleOmega2 c) garfinkleR
      (garfinklePhi c) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
  by exact CriticalCollapse.Internal.garfinkleSolves c
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end CriticalCollapse
-- FROZEN_ANCHOR_SUFFIX_END
