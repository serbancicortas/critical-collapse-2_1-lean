module

public import CriticalCollapse.Proofs.Hyp51.Order45

@[expose] public section
set_option autoImplicit false
namespace CriticalCollapse.H4Glue
open Set B0.Hyp51

/-- H4-CHECK L227 and BRANCH-ZERO L1846: the actual exterior
coordinate rectangle [uin,0) × [0,V0]. This is the source domain,
with its nondegeneracy proved from the standing source signs. -/
def h4ExteriorRectangle (uin V0 : ℝ) (huin : uin < 0) (hV0 : 0 < V0) : Rectangle where
  I := Ico uin 0
  J := Icc 0 V0
  ordI := ordConnected_Ico
  ordJ := ordConnected_Icc
  nontrivialI := ⟨uin,⟨le_rfl,huin⟩,uin/2,⟨by linarith,by linarith⟩,by linarith⟩
  nontrivialJ := ⟨0,⟨le_rfl,hV0.le⟩,V0,⟨hV0.le,le_rfl⟩,hV0.ne⟩

end CriticalCollapse.H4Glue
