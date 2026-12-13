module

public import CriticalCollapse.Proofs.BnChainB.RadialInterval
public import CriticalCollapse.Proofs.DoubleNull.Diffeo
public import CriticalCollapse.Proofs.BnChainA.CoordinatePolygon
public import CriticalCollapse.Proofs.BnChainB.ChartDomain
public import CriticalCollapse.Proofs.Geom.BPast

@[expose] public section
namespace CriticalCollapse.BnChainB
open Set Function DoubleNull

/-- Graph nodes BN-10 and BN-04 (BRANCH-NEGATIVE L.148–152 and
L.316–321). An outgoing chart with the covering lower derivative bound
reaches the retained width by its old-coordinate midpoint. Restricting
the inverse to the old half-width gives the same cutoff. -/
theorem bn10_half_width_inverse {T Ti : ℝ → ℝ} {V₀ κ₁ W : ℝ}
    (hV₀ : 0 < V₀) (hW : 0 < W) (hWidth : W ≤ κ₁ * V₀ / 2)
    (hT : IsIncrDiffeoOn 4 T Ti (Icc 0 V₀) (Icc 0 (T V₀))) (hzero : T 0 = 0)
    (hLower : ∀ V ∈ Icc 0 V₀, κ₁ ≤ derivWithin T (Icc 0 V₀) V) :
    Ti W ∈ Ioc 0 (V₀ / 2) ∧ T (Ti W) = W ∧
      invFunOn T (Icc 0 (V₀ / 2)) W = Ti W := by
  have hmid : V₀ / 2 ∈ Icc (0 : ℝ) V₀ := ⟨by positivity, by linarith⟩
  have hTmid : W ≤ T (V₀ / 2) := by
    have hGap := bn10_background_gap hV₀ (hT.contDiffOn.of_le (by norm_num)) hLower
      ⟨le_rfl,hV₀.le⟩ hmid hmid.1
    rw [hzero,sub_zero,sub_zero] at hGap
    linarith
  have hRange : W ∈ Icc 0 (T V₀) :=
    ⟨hW.le,hTmid.trans (hT.strictMonoOn.monotoneOn hmid ⟨hV₀.le,le_rfl⟩ hmid.2)⟩
  have hPreimage := hT.mapsTo_inv hRange
  have hEval := hT.rightInvOn hRange
  have hPreimageMid : Ti W ≤ V₀ / 2 := by
    by_contra! hTooLarge
    have hCross := hT.strictMonoOn hmid hPreimage hTooLarge
    rw [hEval] at hCross
    exact (not_lt_of_ge hTmid) hCross
  have hPreimagePos : 0 < Ti W := by
    by_contra! hNonpos
    rw [le_antisymm hNonpos hPreimage.1,hzero] at hEval
    exact hW.ne' hEval.symm
  have hSub : Icc (0 : ℝ) (V₀ / 2) ⊆ Icc 0 V₀ := Icc_subset_Icc_right hmid.2
  have hInv := (hT.strictMonoOn.injOn.mono hSub).leftInvOn_invFunOn
    (show Ti W ∈ Icc (0 : ℝ) (V₀ / 2) from ⟨hPreimagePos.le,hPreimageMid⟩)
  refine ⟨⟨hPreimagePos,hPreimageMid⟩,hEval,?_⟩
  rwa [hEval] at hInv

open BnChainA Geom

/-- Graph nodes BN-05 and BNCD-R (BRANCH-NEGATIVE L.160–167 and
BNCD-CLOSE §3.2). At the inverse cutoff, the BNC-01 coordinate maps the
retained paper domain to the common polygon. The old-coordinate solution
is the pullback of the same fields, with the exact centre and top labels. -/
theorem bn05_retained_paper_solution {n : ℕ} (hn : 1 ≤ n)
    {Λ uIn uE vStar Vcut : ℝ} (hu : uIn < uE) (huE : uE ≤ vStar)
    (hvStar : vStar < 0) (hcut : 0 ≤ Vcut)
    {Ω r φ : ℝ × ℝ → ℝ}
    (hSol : IsDoubleNullSolution 3 Λ
      (kM uIn uE (bnc01CommonCoordinate n vStar Vcut)) Ω r φ) :
    let H := bnc01CommonCoordinate n vStar
    let I := Icc uIn uE
    let J := Icc (B0.b0VGamma n uIn) Vcut
    let P := {p : ℝ × ℝ | uIn ≤ p.1 ∧ p.1 ≤ uE ∧
      B0.b0VGamma n p.1 ≤ p.2 ∧ p.2 ≤ Vcut}
    let D := kM uIn uE (H Vcut)
    paperChartDomain I J H D = P ∧
    (∀ u ∈ I, H (B0.b0VGamma n u) = u) ∧
    H Vcut = Vcut + bnc01Kappa n vStar ∧
    IsDoubleNullSolution 3 Λ P (paperChartLapse J H Ω)
      (paperChartField H r) (paperChartField H φ) := by
  intro H I J P D
  have hneg : B0.b0VGamma n uIn < 0 := B0.b0Vchart_neg ((hu.trans_le huE).trans hvStar)
  have hI : I.Nontrivial := ⟨uIn,⟨le_rfl,hu.le⟩,uE,⟨hu.le,le_rfl⟩,hu.ne⟩
  have hCen : ∀ u ∈ I, H (B0.b0VGamma n u) = u :=
    fun _ h => bnc01_common_centre hn hvStar (h.2.trans huE)
  have hH0 : H (B0.b0VGamma n uIn) = uIn := hCen _ ⟨le_rfl,hu.le⟩
  have hDiffeo := (bnc01_common_compact_charts hn hvStar (hneg.trans_le hcut)).1
  have hH : IsIncrDiffeoOn 4 H (invFunOn H J) J (Icc uIn (H Vcut)) := by
    change IsIncrDiffeoOn 4 H (invFunOn H J) J (Icc (H (B0.b0VGamma n uIn)) (H Vcut)) at hDiffeo
    rwa [hH0] at hDiffeo
  have hSub : D ⊆ I ×ˢ Icc uIn (H Vcut) := fun _ hp =>
    ⟨⟨hp.1,hp.2.1⟩,⟨hp.1.trans hp.2.2.1,hp.2.2.2⟩⟩
  have hMono := (bnc01_common_smooth hn hvStar).2.1
  have hDomain : paperChartDomain I J H D = P := by
    ext p
    constructor
    · rintro ⟨⟨_,hJ⟩,hp⟩
      have hLower := hp.2.2.1
      change p.1 ≤ H p.2 at hLower
      rw [← hCen p.1 ⟨hp.1,hp.2.1⟩] at hLower
      exact ⟨hp.1,hp.2.1,hMono.le_iff_le.mp hLower,hJ.2⟩
    · intro hp
      have hC := hCen p.1 ⟨hp.1,hp.2.1⟩
      refine ⟨⟨⟨hp.1,hp.2.1⟩,⟨?_,hp.2.2.2⟩⟩,
        ⟨hp.1,hp.2.1,?_,hMono.monotone hp.2.2.2⟩⟩
      · have hStart : B0.b0VGamma n uIn ≤ B0.b0VGamma n p.1 :=
          hMono.le_iff_le.mp (by
            change H (B0.b0VGamma n uIn) ≤ H (B0.b0VGamma n p.1)
            rw [hH0,hC]
            exact hp.1)
        exact hStart.trans hp.2.2.1
      · change p.1 ≤ H p.2
        rw [← hC]
        exact hMono.monotone hp.2.2.1
  refine ⟨hDomain,hCen,?_,?_⟩
  · exact bnc01_common_eq_translation hn hvStar
      ((B0.b0Vchart_neg (by linarith : vStar / 2 < 0)).le.trans hcut)
  · rw [← hDomain]
    exact (bn05_two_charts ordConnected_Icc hI hH hSub hSol).2

end CriticalCollapse.BnChainB
