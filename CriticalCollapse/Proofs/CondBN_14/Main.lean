module

public import CriticalCollapse.Proofs.Skel.BN_10
public import CriticalCollapse.Proofs.Skel.BN_14
import CriticalCollapse.Proofs.B0ChainC.BackgroundSource
import CriticalCollapse.Proofs.BnChainB.StandingBackwardRadius
import CriticalCollapse.Proofs.FrontierW81.Seam

@[expose] public section

namespace CriticalCollapse.Cond

open Set

set_option autoImplicit false

set_option linter.unusedVariables false in
/-- BRANCH-NEGATIVE §3.9: each negative member is a composition on the common
closed radius interval, and the zero member is the background datum.
The BN-14 interface already supplies the inverse-chart facts from BN-10. -/
theorem BN_14_of_skel (h_BN_10 : Skel.BN_10) : Skel.BN_14 := by
  unfold Skel.BN_14
  intro n hn Λ hΛ CE hCE κ₁ uIn huIn V₀ hV₀ V₆ hV₆ Ωb rb φb
    VSharp rIn I φ₀ hrIn hφ₀ εFam hεFam K r φ T X R J ξ hTrace hInverse
    family lam hlam
  by_cases hneg : lam < 0
  · have hε : -lam ∈ Ioo 0 εFam :=
      ⟨neg_pos.mpr hneg, neg_lt.mp hlam.1⟩
    obtain ⟨hend, hchart, hmaps, _⟩ := hInverse (-lam) hε
    have hsubset : I ⊆ Icc 0 (R (-lam) (X (-lam))) :=
      fun _ hρ => ⟨hρ.1, hρ.2.trans hend.le⟩
    have hchartOnI : ContDiffOn ℝ 3 (ξ (-lam)) I :=
      (hchart.mono hsubset).of_le (by norm_num)
    have hmember : family lam = fun ρ => φ (-lam) (uIn, ξ (-lam) ρ) := by
      funext ρ
      simp only [family, BnChainC.negativeFamily, ite_eq_left hneg]
    rw [hmember]
    exact (hTrace (-lam) hε).1.comp hchartOnI hmaps
  · have hzero : lam = 0 := le_antisymm hlam.2 (le_of_not_gt hneg)
    have hmember : family 0 = φ₀ := by
      funext ρ
      simp only [family, BnChainC.negativeFamily, ite_eq_right (lt_irrefl (0 : ℝ))]
    rwa [hzero, hmember]

end CriticalCollapse.Cond
