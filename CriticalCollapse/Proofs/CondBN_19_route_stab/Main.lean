module

public import CriticalCollapse.Proofs.Skel.BN_05e
public import CriticalCollapse.Proofs.Skel.BN_10
public import CriticalCollapse.Proofs.Skel.BND_THMp
public import CriticalCollapse.Proofs.Skel.BN_19_route_stab

@[expose] public section

namespace CriticalCollapse.Cond

open Set Filter Topology

set_option autoImplicit false

set_option linter.unusedVariables false in
/-- Restrict BND-THMp to the smaller family interval. The target already
assumes the strict radius margin in the family data. -/
theorem BN_19_route_stab_of_skel (h_BN_05e : Skel.BN_05e) (h_BN_10 : Skel.BN_10)
    (h_BND_THMp : Skel.BND_THMp) : Skel.BN_19_route_stab := by
  unfold Skel.BN_19_route_stab
  intro n hn Λ hΛ CE hCE uIn huIn V₀ hV₀ V₆ hV₆ Ωbg rbg φbg c κ κ₁ VSharp rIn Dbg
    hrIn hBg hBgSlope K Ω r φ T cut X D ε₁ hε₁ hFamily εFam hεFam ε₀ hε₀ d
  have hε₀₁ : ε₀ ∈ Ioo 0 ε₁ := ⟨hε₀.1, hε₀.2.trans_le hεFam.2⟩
  have hStability := h_BND_THMp n hn Λ hΛ CE hCE uIn huIn V₀ hV₀ V₆ hV₆ Ωbg rbg φbg
    hrIn hBg hBgSlope K Ω r φ ε₁ hε₁ hFamily ε₀ hε₀₁
  exact hStability.mono_left (nhdsWithin_mono ε₀ (Ioo_subset_Ioo_right hεFam.2))

end CriticalCollapse.Cond
