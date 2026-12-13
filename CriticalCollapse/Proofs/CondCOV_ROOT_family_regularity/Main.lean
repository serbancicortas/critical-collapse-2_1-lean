module

public import CriticalCollapse.Proofs.Skel.BN_16
public import CriticalCollapse.Proofs.Skel.BN_19
public import CriticalCollapse.Proofs.Skel.BN_REG
public import CriticalCollapse.Proofs.Skel.COV_EPS
public import CriticalCollapse.Proofs.Skel.COV_ROOT_family_regularity
public import CriticalCollapse.Proofs.B0Univ.Wiring
public import CriticalCollapse.Proofs.FrontierBP.Regularity
public import CriticalCollapse.Proofs.YClass.Basic

@[expose] public section

namespace CriticalCollapse.Cond

open Set Filter Topology

set_option autoImplicit false

set_option linter.unusedVariables false in
/-- COVERING §3. The target skeleton supplies the nonpositive half, including
its zero member. Join it to the positive family with that same datum. -/
theorem COV_ROOT_family_regularity_of_skel
    (h_BN_16 : Skel.BN_16) (h_BN_19 : Skel.BN_19)
    (h_BN_REG : Skel.BN_REG) (h_COV_EPS : Skel.COV_EPS) :
    Skel.COV_ROOT_family_regularity := by
  intro eps rIn rhoStar negativeDatum phiZero heps hrho hcut phiMinus hnegative
  obtain ⟨hSmooth, ⟨M, hBound⟩, hContinuous⟩ := hnegative
  have hSame : ∀ lam ∈ Ioc (-eps) 0,
      CovRootB.family negativeDatum phiZero rhoStar lam = phiMinus lam := by
    intro lam hlam
    funext ρ
    rcases lt_or_eq_of_le hlam.2 with hlt | rfl
    · simp [CovRootB.family, phiMinus, hlt]
    · simp [CovRootB.family, BpTheta2.family, phiMinus]
  have hZero : ContDiffOn ℝ 3 phiZero (Icc 0 rIn) := by
    simpa [phiMinus] using hSmooth 0 ⟨neg_lt_zero.mpr heps, le_rfl⟩
  refine CovRootB.covRoot_familyRegularity_fromNegative_of_inputs
    negativeDatum phiZero heps hrho hcut hZero ⟨?_, ⟨M, ?_⟩, ?_⟩
  · intro lam hlam
    rw [hSame lam hlam]
    exact hSmooth lam hlam
  · intro lam hlam k hk ρ hρ
    rw [hSame lam hlam]
    exact (YClass.abs_le_ckNorm (hSmooth lam hlam) hk hρ).trans (hBound lam hlam)
  · intro k hk lam₀ hlam₀
    apply Metric.tendstoUniformlyOn_iff.mpr
    intro δ hδ
    filter_upwards [(tendsto_order.mp (hContinuous lam₀ hlam₀)).2 δ hδ,
      self_mem_nhdsWithin] with lam hNorm hlam
    intro ρ hρ
    have hSmoothAt (l : ℝ) (hl : l ∈ Ioc (-eps) 0) :
        ContDiffOn ℝ 2 (phiMinus l) (Icc 0 rIn) :=
      (hSmooth l hl).of_le (by norm_num)
    have hJet := YClass.abs_le_ckNorm
      ((hSmoothAt lam hlam).sub (hSmoothAt lam₀ hlam₀)) hk hρ
    change |iteratedDerivWithin k (phiMinus lam - phiMinus lam₀) (Icc 0 rIn) ρ| ≤
      YClass.ckNorm 2 rIn (phiMinus lam - phiMinus lam₀) at hJet
    rw [iteratedDerivWithin_sub (n := k) hρ (uniqueDiffOn_Icc (hrho.trans hcut))
      (((hSmoothAt lam hlam).of_le (by exact_mod_cast hk)) ρ hρ)
      (((hSmoothAt lam₀ hlam₀).of_le (by exact_mod_cast hk)) ρ hρ)] at hJet
    rw [hSame lam hlam, hSame lam₀ hlam₀, Real.dist_eq, abs_sub_comm]
    exact hJet.trans_lt hNorm

end CriticalCollapse.Cond
