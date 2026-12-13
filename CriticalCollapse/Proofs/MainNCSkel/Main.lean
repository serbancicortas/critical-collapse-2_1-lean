module

public import CriticalCollapse.Proofs.CondP_main_noncollapsing_proposition.Main
public import CriticalCollapse.Proofs.Skel.P_main_noncollapsing_proposition

@[expose] public section

namespace CriticalCollapse.Cond

set_option autoImplicit false

/-- Graph node `P:main-noncollapsing-proposition` (Proposition 6.2, L.2398–2400):
the corrected skeleton follows from the regional and Proposition 6.2 inputs. -/
theorem mainNoncollapsingProposition_skel_of_inputs
    (hExterior : Skel.P_exterior_region_epsilon_proposition)
    (hConvergence : Skel.P_main_noncollapsing_proposition_convergence_on_c_in)
    (hExistence : Skel.P_main_noncollapsing_proposition_existence_single_solution)
    (hFamily : Skel.P_main_noncollapsing_proposition_in_particular_family)
    (hRegionI : Skel.P_region_i_epsilon_proposition)
    (hRegionII1 : Skel.P_region_ii_epsilon_part_1_proposition)
    (hRegionII2 : Skel.P_region_ii_epsilon_part_2_proposition) :
    Skel.P_main_noncollapsing_proposition :=
  P_main_noncollapsing_proposition_of_skel hExterior hConvergence hExistence hFamily hRegionI hRegionII1 hRegionII2

end CriticalCollapse.Cond
