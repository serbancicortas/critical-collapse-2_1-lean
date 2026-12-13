module

public import CriticalCollapse.Proofs.Skel.BN_05d
public import CriticalCollapse.Proofs.Skel.BN_05e
public import CriticalCollapse.Proofs.Skel.BN_10
public import CriticalCollapse.Proofs.Skel.BN_14
public import CriticalCollapse.Proofs.Skel.BN_15
import CriticalCollapse.Proofs.YClass.Basic

@[expose] public section

namespace CriticalCollapse.Cond

open Set Filter Topology

set_option autoImplicit false

set_option linter.unusedVariables false in
/-- BRANCH-NEGATIVE §3.9. The fixed BN-15 interface supplies the radius margin,
the two uniform estimates, and the regularity of every member. -/
theorem BN_15_of_skel (h_BN_05d : Skel.BN_05d) (h_BN_05e : Skel.BN_05e)
    (h_BN_10 : Skel.BN_10) (h_BN_14 : Skel.BN_14) : Skel.BN_15 := by
  unfold Skel.BN_15
  intro n hn Λ hΛ CE hCE uIn huIn V₀ hV₀ V₆ hV₆ Ωbg rbg φbg
    κ κ₁ VSharp rIn I φ₀ hrIn εFam hεFam K r φ T X Jε d ξ family
    hMargin hDeriv hComparison hRegular
  obtain ⟨B, hB, hDeriv⟩ := hDeriv
  obtain ⟨C, hC, hComparison⟩ := hComparison
  have hMembers := BnChainC.bnDef_members (fun ε v => φ ε (uIn, v)) ξ φ₀
  have hZero : family 0 = φ₀ := hMembers.1
  have hBackground : ContDiffOn ℝ 3 φ₀ I := by
    rw [← hZero]
    exact hRegular 0 ⟨neg_lt_zero.mpr hεFam, le_rfl⟩
  let M₀ := YClass.ckNorm 3 rIn φ₀
  have hM₀ : M₀ ≤ M₀ + C * εFam := le_add_of_nonneg_right (mul_nonneg hC.le hεFam.le)
  refine ⟨max B (M₀ + C * εFam), ?_⟩
  intro lam hlam
  rcases lt_or_eq_of_le hlam.2 with hneg | rfl
  · have hε : -lam ∈ Ioo 0 εFam := ⟨neg_pos.mpr hneg, neg_lt.mp hlam.1⟩
    have hMember : family lam = d (-lam) := hMembers.2 lam hneg
    have hEnd := hMargin (-lam) hε
    have hSubset : I ⊆ Jε (-lam) := fun _ hρ => ⟨hρ.1, hρ.2.trans hEnd.le⟩
    refine YClass.ckNorm_le (hB.le.trans (le_max_left _ _)) ?_
    intro j hj ρ hρ
    rcases j with _ | j
    · simp only [iteratedDerivWithin_zero, hMember]
      have hValue : |φ₀ ρ| ≤ M₀ := by
        simpa only [iteratedDerivWithin_zero] using
          YClass.abs_le_ckNorm hBackground (j := 0) (Nat.zero_le _) hρ
      calc
        |d (-lam) ρ| ≤ |d (-lam) ρ - φ₀ ρ| + |φ₀ ρ| := by
          simpa only [sub_add_cancel] using abs_add_le (d (-lam) ρ - φ₀ ρ) (φ₀ ρ)
        _ ≤ C * (-lam) + M₀ := add_le_add (hComparison (-lam) hε ρ (hSubset hρ)) hValue
        _ ≤ C * εFam + M₀ := add_le_add_left (mul_le_mul_of_nonneg_left hε.2.le hC.le) M₀
        _ = M₀ + C * εFam := add_comm _ _
        _ ≤ max B (M₀ + C * εFam) := le_max_right _ _
    · -- The intervals agree locally below rIn. Continuity extends the bound to rIn.
      have hOnIco : ∀ x ∈ Ico 0 rIn,
          |iteratedDerivWithin (j + 1) (family lam) I x| ≤ B := by
        intro x hx
        have hLocal : I =ᶠ[𝓝 x] Jε (-lam) := by
          filter_upwards [Iio_mem_nhds hx.2] with y hy
          exact propext ⟨fun h => hSubset h, fun h => ⟨h.1, hy.le⟩⟩
        rw [hMember, iteratedDerivWithin_eq_iteratedFDerivWithin,
          iteratedFDerivWithin_congr_set hLocal, ← iteratedDerivWithin_eq_iteratedFDerivWithin]
        exact hDeriv (-lam) hε (j + 1) ⟨Nat.succ_le_succ (Nat.zero_le j), hj⟩ x
          (hSubset ⟨hx.1, hx.2.le⟩)
      have hClosure : closure (Ico 0 rIn) = I := closure_Ico hrIn.ne
      have hContinuous : ContinuousOn (fun x =>
          |iteratedDerivWithin (j + 1) (family lam) I x|) I :=
        ((hRegular lam hlam).continuousOn_iteratedDerivWithin
          (by exact_mod_cast hj) (uniqueDiffOn_Icc hrIn)).abs
      have hClosedRadius : ρ ∈ closure (Ico 0 rIn) := by
        rw [hClosure]
        exact hρ
      have hBound := le_on_closure hOnIco (by rwa [hClosure])
        continuousOn_const hClosedRadius
      exact hBound.trans (le_max_left _ _)
  · rw [hZero]
    exact hM₀.trans (le_max_right _ _)

end CriticalCollapse.Cond
