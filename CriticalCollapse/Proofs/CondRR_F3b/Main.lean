module

public import CriticalCollapse.Proofs.Skel.BD_NPHI
public import CriticalCollapse.Proofs.Skel.RR_F3b

public section

namespace CriticalCollapse.Cond

/-- The audited RR-F3b interface is the BD-NPHI bound under pairing P₅. -/
theorem RR_F3b_of_skel (h_BD_NPHI : Skel.BD_NPHI) : Skel.RR_F3b :=
  h_BD_NPHI

end CriticalCollapse.Cond
