module

public import CriticalCollapse.Proofs.Core239.Main
public import CriticalCollapse.Proofs.C3xH2_198.Root
public import CriticalCollapse.Proofs.YClass.YRestrict

@[expose] public section
namespace CriticalCollapse.Pers259
open Set YClass Core239 Ctr220 Inv216 GtCore148 Loc4 ReadyD179 ZClass
open scoped ENNReal

/-- Graph node GT-CT-PERS-L#J-nonempty: CORE and C3X-H2
supply a centre-normalised initial solution with finite Z₂ for the restricted initial datum.
This qualitative helper does not yet assert the source's exact model reach v_*/2. -/
theorem gtCtPersL_initial_core {Λ R α M : ℝ} {d : ℝ → ℝ}
    (hΛ : Λ < 0) (hα : 1/2 < α ∧ α < 1) (hR : 0 < R)
    (hd : MemY α R d) (hNorm : yNorm α R d ≤ M) :
    ∃ (δ : ℝ) (F : ℝ → ℝ) (Y : GtCt14.Triple), 0 < δ ∧
      Y ∈ classUJ Λ F 0 δ ∧
      (∀ v ∈ Icc 0 δ, Y.2.2 (v/2,v/2) = d (centreConeRadius Y v)) ∧
      zTwo α (deltaJ 0 δ) Y < ⊤ := by
  have hM : 0 ≤ M := yNorm_nonneg.trans hNorm
  let Mhat := M+1
  let L := min R 1
  let δ := min (deltaStar Λ α Mhat) L
  let K := Inv216.ballRadius α Mhat
  have hMh : 0 < Mhat := by dsimp [Mhat]; linarith only [hM]
  have hL : 0 < L := lt_min hR (by norm_num)
  have hdL := memY_restrict hd hL (min_le_left R 1)
  have hδ : 0 < δ := lt_min (deltaStar_pos hα hMh) hL
  have hδstar : δ ≤ deltaStar Λ α Mhat := min_le_left _ _
  have hδL : 17/32*δ ≤ L := by
    have hh : δ ≤ L := min_le_right _ _
    linarith only [hh,hδ.le]
  obtain ⟨_,hcore⟩ := gtCtCore Λ α hΛ hα Mhat hMh
  obtain ⟨_,Sigma,hSigma,_,_,hFP⟩ := hcore L d δ hL (min_le_right R 1) hdL.1
    (hdL.2.trans (hNorm.trans (by dsimp [Mhat]; linarith))) hδ hδstar hδL
  obtain ⟨F,_,hcone,_,_,_,_,_⟩ := hFP
  have hY := (hSigma F).1
  have hF2 : ContDiffOn ℝ 2 F.1 (Icc 0 (0+δ)) := by simpa only [zero_add] using F.2.1.1
  have hFH : holderSemi1 (α-1/2) (Icc 0 (0+δ))
      (iteratedDerivWithin 2 F.1 (Icc 0 (0+δ))) < ⊤ := by
    simpa only [zero_add] using Inv216.holderSemi1_lt_top F.2.1.2
  have hK : 1 ≤ K := Inv216.ballRadius_ge_one hα.1 hMh.le
  have hκ := (traceBall_admissible (Λ := Λ) (by linarith only [hK] : 0 ≤ K) F.2).1
  have hη : etaJ 0 δ α 2 F.1 ≤ K :=
    (Inv216.etaJ_le_holderSemi F.2.1.2).trans
      ((le_add_of_nonneg_left ckNorm_nonneg).trans F.2.2.2)
  have hwidth : δ ≤ deltaH2 Λ α K := hδstar.trans
    ((deltaStar_le_invariance Λ α Mhat).trans
      ((min_le_right _ _).trans ((min_le_right _ _).trans
        ((min_le_right _ _).trans (min_le_left _ _)))))
  have hZ := C3xH2_198.c3xH2_solutionBound hΛ hα.1 hα.2 hδ hF2 hFH hK hκ hη hwidth hY
  exact ⟨δ,F.1,Sigma F,hδ,hY,hcone,hZ.trans_lt ENNReal.ofReal_lt_top⟩

end CriticalCollapse.Pers259
