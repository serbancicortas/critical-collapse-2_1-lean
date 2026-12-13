module

public import CriticalCollapse.Proofs.Skel.BN_21
public import CriticalCollapse.Proofs.Skel.BN_DEF
public import CriticalCollapse.Proofs.Skel.BN_16
public import CriticalCollapse.Proofs.Skel.P_main_noncollapsing_proposition_convergence_on_c_in
public import CriticalCollapse.Proofs.Skel.BN_14
public import CriticalCollapse.Proofs.Skel.BNC_07
public import CriticalCollapse.Proofs.Skel.BN_15
public import CriticalCollapse.Proofs.Skel.BN_11
public import CriticalCollapse.Proofs.Skel.BND_THMp
public import CriticalCollapse.Proofs.Skel.BN_12
public import CriticalCollapse.Proofs.Skel.BN_13
public import CriticalCollapse.Proofs.Skel.BN_THM
public import CriticalCollapse.Proofs.Skel.BN_19
public import CriticalCollapse.Proofs.Skel.BN_19_route_stab
public import CriticalCollapse.Proofs.Skel.P_region_ii_epsilon_part_2_proposition

import CriticalCollapse.Proofs.CondBN_21.Main
import CriticalCollapse.Proofs.CondBN_DEF.Main
import CriticalCollapse.Proofs.CondBN_16.Main
import CriticalCollapse.Proofs.CondP_main_noncollapsing_proposition_convergence_on_c_in.Main
import CriticalCollapse.Proofs.CondBN_14.Main
import CriticalCollapse.Proofs.CondBNC_07.Main
import CriticalCollapse.Proofs.CondBN_15.Main
import CriticalCollapse.Proofs.CondBN_11.Main
import CriticalCollapse.Proofs.CondBND_THMp.Main
import CriticalCollapse.Proofs.CondBN_12.Main
import CriticalCollapse.Proofs.CondBN_13.Main
import CriticalCollapse.Proofs.CondBN_THM.Main
import CriticalCollapse.Proofs.CondBN_19.Main
import CriticalCollapse.Proofs.CondBN_19_route_stab.Main
import CriticalCollapse.Proofs.FrontierSEG6.Main
import CriticalCollapse.Proofs.FrontierSEG7.Main
import CriticalCollapse.Proofs.FrontierSEG10.Main
import CriticalCollapse.Proofs.RrChainA.ApproximateStripSource
import CriticalCollapse.Proofs.RrChainC.Coordinate
import CriticalCollapse.Proofs.RrChainC.DispersionOnSuppliedDevelopment
import CriticalCollapse.Proofs.RrChainD.PrescribedFiniteEstimates

@[expose] public section

namespace CriticalCollapse.FrontierSEG11

/-- Graph node P:region-ii-epsilon-part-2-proposition (L.2636–2765).
Proposition 6.5 on the prescribed maximal mixed development. -/
theorem regionIIEpsilonPart2Proposition :
    CriticalCollapse.Skel.P_region_ii_epsilon_part_2_proposition :=
  FrontierSEG7.regionIIEpsilonPart2Proposition

/-- Graph node BN-21 (BRANCH-NEGATIVE L512–555). The forward centre
interval and its part reached from the nonnegative outgoing data. -/
theorem bn21 : CriticalCollapse.Skel.BN_21 :=
  Cond.BN_21_of_skel FrontierSEG10.bn10 FrontierSEG6.rDoubleNullDifferenceOnC0

/-- Graph node BN-DEF (BRANCH-NEGATIVE L328–340). The positive family cutoff
and the negative branch data on the common radial interval. -/
theorem bnDef : CriticalCollapse.Skel.BN_DEF :=
  Cond.BN_DEF_of_skel FrontierSEG10.bn10

/-- Graph node BN-16 (BRANCH-NEGATIVE L399–408). The scalar data differ from
the zero member by order epsilon through two radial derivatives. -/
theorem bn16 : CriticalCollapse.Skel.BN_16 :=
  Cond.BN_16_of_skel FrontierSEG10.bn05e FrontierSEG10.bn10

/-- Graph node P:main-noncollapsing-proposition#convergence-on-c-in
(main-2026-12-04 L2399). The incoming-cone data converge in classical C²
on the common radial interval. -/
theorem mainNoncollapsingProposition_convergenceOnCIn :
    CriticalCollapse.Skel.P_main_noncollapsing_proposition_convergence_on_c_in :=
  Cond.P_main_noncollapsing_proposition_convergence_on_c_in_of_skel
    FrontierSEG10.bn05e FrontierSEG10.bn10

/-- Graph node BN-14 (BRANCH-NEGATIVE L387–390). Every member through
parameter zero is classical C³ on the common closed radial interval. -/
theorem bn14 : CriticalCollapse.Skel.BN_14 :=
  Cond.BN_14_of_skel FrontierSEG10.bn10

/-- Graph node BNC-07 (BN-CONTINUITY L145–153). The traces on the common
cone segment, inverse radius charts, and scalar data converge in classical C². -/
theorem bnc07 : CriticalCollapse.Skel.BNC_07 :=
  Cond.BNC_07_of_skel FrontierSEG10.bn10

/-- Graph node BN-15 (BRANCH-NEGATIVE L392–397). The classical C³
bounds on the common radial interval are uniform over the family. -/
theorem bn15 : CriticalCollapse.Skel.BN_15 :=
  Cond.BN_15_of_skel FrontierSEG6.bn05d FrontierSEG10.bn05e FrontierSEG10.bn10 bn14

/-- Graph node BN-11 (BRANCH-NEGATIVE L344–355). The backward and forward
pieces in a common model gauge carry the prescribed incoming data. -/
theorem bn11 : CriticalCollapse.Skel.BN_11 :=
  Cond.BN_11_of_skel FrontierSEG10.bn10

/-- Graph node BND-THMp ( C-5). The induced data are
continuous in classical C² at every interior epsilon. -/
theorem bndThmp : CriticalCollapse.Skel.BND_THMp :=
  Cond.BND_THMp_of_skel FrontierSEG10.bn05e FrontierSEG10.bn10

/-- Graph node BN-12 (BRANCH-NEGATIVE L359). The glued model-gauge solution
restricts to a classical C³ development on the prescribed triangle. -/
theorem bn12 : CriticalCollapse.Skel.BN_12 :=
  Cond.BN_12_of_skel FrontierSEG10.bn10 bn11 bn21 bnDef

/-- Graph node BN-13 (BRANCH-NEGATIVE L377–381). Each negative member has
a maximal classical C³ development, and every such development has the triangle as its domain. -/
theorem bn13 : CriticalCollapse.Skel.BN_13 :=
  Cond.BN_13_of_skel bn12

/-- Graph node BN-THM (BRANCH-NEGATIVE L14–20). On each background cone the
negative family has maximal classical C³ developments with the prescribed domain. -/
theorem bnThm : CriticalCollapse.Skel.BN_THM :=
  Cond.BN_THM_of_skel FrontierSEG10.bn10 bn13 bnDef

/-- Graph node BN-19 (BRANCH-NEGATIVE L476–477). The negative family is
continuous at each interior parameter in classical C² on the shared interval. -/
theorem bn19 : CriticalCollapse.Skel.BN_19 :=
  Cond.BN_19_of_skel bnDef bnc07

/-- Graph node BN-19/route-stab (BNC-D-BOUNDS L263–291). The stability
theorem gives continuity on the negative family parameter interval. -/
theorem bn19RouteStab : CriticalCollapse.Skel.BN_19_route_stab :=
  Cond.BN_19_route_stab_of_skel FrontierSEG10.bn05e FrontierSEG10.bn10 bndThmp

end CriticalCollapse.FrontierSEG11
