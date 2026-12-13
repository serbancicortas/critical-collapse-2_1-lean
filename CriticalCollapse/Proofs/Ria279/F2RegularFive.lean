module

public import CriticalCollapse.Proofs.Ria279.F2ForcingIdentityFive

@[expose] public section
namespace CriticalCollapse.Ria279
open Set DoubleNull GarfExact Rij276

/-- Graph node RIB-F2, local forcing regularity (RI-GAPS-B L220–225):
away from Gamma the actual source forcing is C2 within the domain,
using only C3 radius and the smooth explicit background. -/
theorem ribF2_forcing_regular {D : Set (ℝ × ℝ)} {Λ c : ℝ}
    {Ω r φ : ℝ × ℝ → ℝ} (hs : IsDoubleNullSolution 2 Λ D Ω r φ)
    (hD0 : D ⊆ D0) {p : ℝ × ℝ} (hp : p ∈ D) (hR : radius p ≠ 0) :
    ContDiffWithinAt ℝ 2 (scalarForcing D r c) D p := by
  have reg := ribF2_coefficient_regular hs.2.1 hs.2.2.2.1 hp hR
  have hg3 : ContDiffOn ℝ 3 (phi c) D0 := (garfExact_smooth c).2.of_le (by norm_num)
  have hGD := (garfExact_solution c 2 le_rfl).2.1
  have hU2 := (contDiffOn_partialU (n := 2) hg3 hGD).mono hD0
  have hV2 := (contDiffOn_partialV (n := 2) hg3 hGD).mono hD0
  have hh := (reg.2.mul (hU2 p hp)).sub (reg.1.mul (hV2 p hp))
  apply hh.congr_of_mem _ hp
  intro q _hq
  dsimp only [Pi.sub_def,Pi.mul_def,scalarForcing,scalarP,scalarQ]
  ring

end CriticalCollapse.Ria279
