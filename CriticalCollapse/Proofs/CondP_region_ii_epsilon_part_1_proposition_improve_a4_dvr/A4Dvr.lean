module

public import CriticalCollapse.Proofs.Skel.O2_M2
public import CriticalCollapse.Proofs.Skel.P_region_ii_epsilon_part_1_proposition_improve_a3_gamma
public import CriticalCollapse.Proofs.Skel.P_region_ii_epsilon_part_1_proposition_improve_a4_dvr
public import CriticalCollapse.Proofs.Skel.RR_64_C2w
import CriticalCollapse.Proofs.CompRem183.Root
import CriticalCollapse.Proofs.NCData.DifferenceOperators
import CriticalCollapse.Proofs.RiiOwnerA.A4Gamma

@[expose] public section

namespace CriticalCollapse.Cond

set_option autoImplicit false

set_option linter.unusedVariables false in
/-- For the same prescribed first-strip development, the matched-chart bounds from
`O2_M2` give both A4 estimates with the same constant throughout the bootstrap domain.
The A3 and weak rerun parameters are retained for the fixed predecessor interface. -/
theorem P_region_ii_epsilon_part_1_proposition_improve_a4_dvr_of_skel
    (h_O2_M2 : Skel.O2_M2)
    (h_P_region_ii_epsilon_part_1_proposition_improve_a3_gamma :
      Skel.P_region_ii_epsilon_part_1_proposition_improve_a3_gamma)
    (h_RR_64_C2w : Skel.RR_64_C2w) :
    Skel.P_region_ii_epsilon_part_1_proposition_improve_a4_dvr := by
  intro n hn Λ hΛ B hB c α κ
  obtain ⟨η₀, hη₀, hηcap, hAtEta⟩ := h_O2_M2 n hn Λ hΛ B hB
  refine ⟨η₀, hη₀, hηcap, ?_⟩
  intro η hη CJ hCJ
  obtain ⟨C, hC, hAtBootstrap⟩ := hAtEta η hη CJ hCJ
  refine ⟨C, hC, ?_⟩
  intro M3 M4 hM3 hM4
  obtain ⟨U, hU, E, hE, hAtPoint⟩ := hAtBootstrap M3 M4 hM3 hM4
  refine ⟨U, hU, E, hE, ?_⟩
  intro uIn huIn V0 hV0 Ωb rb φb hsol hcenter ε hε d S D Ω r φ I
    De Ωe re φe hStrip hRegionI hsole hcenterEps hterminal T hT hcurve
    γ γe dv dve ell X Y vc uc J Je g ge q qe Q Qe F Fe
    hboot htrace hJ hF k ke L w we x xe hchart hlog p hp
  obtain ⟨_, _, _, hlogBound, _, _, hdifferenceBound⟩ :=
    hAtPoint uIn huIn V0 hV0 Ωb rb φb hsol hcenter ε hε De Ωe re φe hStrip hRegionI
      hsole hcenterEps hterminal T hT hcurve hboot htrace hJ hF hchart hlog p hp
  exact ⟨hlogBound, hdifferenceBound⟩

end CriticalCollapse.Cond
