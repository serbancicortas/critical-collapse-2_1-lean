module

public import CriticalCollapse.Proofs.Skel.EXT_BOOT
public import CriticalCollapse.Proofs.Skel.P_exterior_region_epsilon_proposition_difference_bootstrap_ext
public import CriticalCollapse.Proofs.Skel.P_region_ii_epsilon_part_2_proposition_bondi_differences_c0_minus
import CriticalCollapse.Proofs.NcAsym.Core
import CriticalCollapse.Proofs.P66ExtA.FinitePrescribedPriority
import CriticalCollapse.Proofs.P66ExtA.StandingOutgoingCone

public section

namespace CriticalCollapse.Cond

set_option autoImplicit false

set_option linter.unusedVariables false in
/-- The audited `EXT_BOOT` estimates hold on the common rectangle. The target
uses the same rectangle solution and C₀⁻ trace bounds. -/
theorem P_exterior_region_epsilon_proposition_difference_bootstrap_ext_of_skel
    (h_EXT_BOOT : Skel.EXT_BOOT)
    (h_P_region_ii_epsilon_part_2_proposition_bondi_differences_c0_minus :
      Skel.P_region_ii_epsilon_part_2_proposition_bondi_differences_c0_minus) :
    Skel.P_exterior_region_epsilon_proposition_difference_bootstrap_ext := by
  intro n hn Λ hΛ c q α β κ η hη CE hCE CS hCS CD hCD Cω hCω Cη hCη C_cut hC_cut A κJ κ₁
  obtain ⟨U_X, hUX, hUX₁, C, hC, estimate⟩ :=
    h_EXT_BOOT n hn Λ hΛ η hη CS hCS CD hCD Cη hCη
  refine ⟨U_X, hUX, hUX₁, C, hC, ?_⟩
  intro uIn₀ huIn₀ V₀ hV₀ Ω r φ DB D sizeRows hPhysical hCenter hBackground hSize
    VSharp VFlat r₀ rIn hrIn uIn huIn hrFlat ε hε b old γ χ VEnd V I K Q XL
    hub hb hcut hwidth hwidthV₀ hwidthEnd hEnd hsub hVzero hVmap hJac
    D₂ Ω₂ r₂ φ₂ h₂ h₂edge XB dev
  exact estimate CE hCE Cω hCω C_cut hC_cut uIn₀ huIn₀ V₀ hV₀ Ω r φ
    hPhysical hCenter hBackground hSize rIn hrIn uIn huIn hrFlat ε hε
    hub hb hcut hwidth hwidthV₀ hwidthEnd hEnd hsub hVzero hVmap hJac
    D₂ Ω₂ r₂ φ₂ h₂ h₂edge dev

end CriticalCollapse.Cond

#print axioms CriticalCollapse.Cond.P_exterior_region_epsilon_proposition_difference_bootstrap_ext_of_skel
