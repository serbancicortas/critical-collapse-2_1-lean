module

public import CriticalCollapse.Proofs.Skel.EXT_C1
public import CriticalCollapse.Proofs.Skel.P_exterior_region_epsilon_proposition_difference_bootstrap_ext
public import CriticalCollapse.Proofs.Skel.P_exterior_region_epsilon_proposition_c1_differences_exterior
import CriticalCollapse.Proofs.P66ExtA.StandingOutgoingCone

@[expose] public section

namespace CriticalCollapse.Cond

set_option linter.unusedVariables false in
/-- EXTE-CLOSE §3.6. The target already takes the pointwise bootstrap bounds
as premises. Specialize the uniform `EXT_C1` estimate to the given cone
coefficient and development. -/
theorem P_exterior_region_epsilon_proposition_c1_differences_exterior_of_skel
    (h_EXT_C1 : Skel.EXT_C1)
    (h_P_exterior_region_epsilon_proposition_difference_bootstrap_ext :
      Skel.P_exterior_region_epsilon_proposition_difference_bootstrap_ext) :
    Skel.P_exterior_region_epsilon_proposition_c1_differences_exterior := by
  dsimp only [Skel.P_exterior_region_epsilon_proposition_c1_differences_exterior]
  intro n hn Λ hΛ η hη CE hCE CS hCS CD hCD CBoot hCBoot
  obtain ⟨C, hC, hRectangle⟩ := h_EXT_C1 n hn Λ hΛ η hη CS hCS CD hCD CBoot hCBoot
  refine ⟨C, hC, ?_⟩
  intro U_X hUX uIn₀ huIn₀ V₀ hV₀ Ω r φ hDB hD rIn hrIn uIn huIn hr ε hε
    huIn_lt hb hVSharp hQ hVzero D₂ Ω₂ r₂ φ₂ hD₂ hTrace dev
  exact hRectangle CE hCE U_X hUX uIn₀ huIn₀ V₀ hV₀ Ω r φ hDB hD
    rIn hrIn uIn huIn hr ε hε huIn_lt hb hVSharp hQ hVzero D₂ Ω₂ r₂ φ₂ hD₂ hTrace dev

end CriticalCollapse.Cond
