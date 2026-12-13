module

public import CriticalCollapse.Proofs.BnChainB.ClippedBondiJets
public import CriticalCollapse.Proofs.BnChainB.IncomingBondiSlice
public import CriticalCollapse.Proofs.GammaCe.GammaFormula
public import CriticalCollapse.Proofs.P66ExtA.Size

@[expose] public section
namespace CriticalCollapse.BnChainB

open Set Function DoubleNull GammaCe Geom P66ExtA

/-- Graph node BN-05d (BRANCH-NEGATIVE L.168–171, exterior).
The full native Bondi estimates can be read on the clipped radial
interval. Both radial derivatives use the full respective cones;
the clipping preserves the left and right endpoints. -/
theorem bn05d_transfer_exterior_scalar_jets
    {Λ u t X W T lo : ℝ} {Ωw rw φw Ω r φ : ℝ × ℝ → ℝ}
    (hu : u < t) (hX : t < X) (hT : 0 < T) (hTW : T ≤ W)
    (hSolW : IsDoubleNullSolution 3 Λ (exteriorRectangle u t W) Ωw rw φw)
    (hSol : IsDoubleNullSolution 3 Λ (kM u t X) Ω r φ)
    (hSlopeW : ∀ w ∈ Icc 0 W, 0 < partialV (exteriorRectangle u t W) rw (u,w))
    (hSlope : ∀ x ∈ Icc u X, 0 < partialV (kM u t X) r (u,x))
    {χ : ℝ → ℝ} (hχ : MapsTo χ (Icc 0 T) (Icc u X))
    (hχ0 : χ 0 = lo) (hχT : χ T = X)
    (hFields : ∀ w ∈ Icc 0 T, rw (u,w) = r (u,χ w) ∧ φw (u,w) = φ (u,χ w)) :
    let J := Icc (rw (u,0)) (rw (u,W))
    let I := Icc (r (u,u)) (r (u,X))
    let S := Icc (r (u,lo)) (r (u,X))
    S ⊆ J ∧ S ⊆ I ∧
    ∀ j : ℕ, j ≤ 3 → ∀ ρ ∈ S,
      iteratedDerivWithin j (coneDatum u 0 W rw φw) J ρ =
        iteratedDerivWithin j (coneDatum u u X r φ) I ρ := by
  intro J I S
  let Q := exteriorRectangle u t W
  let D := kM u t X
  let Wc := Icc (0 : ℝ) W
  let Xc := Icc u X
  let Rw := fun w => rw (u,w)
  let R := fun x => r (u,x)
  have hw : 0 < W := hT.trans_le hTW
  have hx : u < X := hu.trans hX
  have hQ : MapsTo (fun w : ℝ => (u,w)) Wc Q := fun _ hw' => ⟨⟨le_rfl,hu.le⟩,hw'⟩
  have hD : MapsTo (fun x : ℝ => (u,x)) Xc D := fun _ hx' => ⟨le_rfl,hu.le,hx'⟩
  have hRw : ContDiffOn ℝ 4 Rw Wc :=
    hSolW.2.2.2.1.comp (contDiffOn_const.prodMk contDiffOn_id) hQ
  have hR : ContDiffOn ℝ 4 R Xc :=
    hSol.2.2.2.1.comp (contDiffOn_const.prodMk contDiffOn_id) hD
  have hPw : ContDiffOn ℝ 3 (fun w => φw (u,w)) Wc :=
    hSolW.2.2.2.2.1.comp (contDiffOn_const.prodMk contDiffOn_id) hQ
  have hP : ContDiffOn ℝ 3 (fun x => φ (u,x)) Xc :=
    hSol.2.2.2.2.1.comp (contDiffOn_const.prodMk contDiffOn_id) hD
  have hRw' (w : ℝ) (hw' : w ∈ Wc) : 0 < derivWithin Rw Wc w := by
    rw [(trace_hasDerivWithinAt hQ
      (hSolW.2.2.2.1.differentiableOn (by norm_num) _ (hQ hw'))).derivWithin
        (uniqueDiffOn_Icc hw w hw')]
    exact hSlopeW w hw'
  have hR' (x : ℝ) (hx' : x ∈ Xc) : 0 < derivWithin R Xc x := by
    rw [(trace_hasDerivWithinAt hD
      (hSol.2.2.2.1.differentiableOn (by norm_num) _ (hD hx'))).derivWithin
        (uniqueDiffOn_Icc hx x hx')]
    exact hSlope x hx'
  have hdw := Model2.isIncrDiffeoOn_of_contDiffOn_derivWithin_pos ordConnected_Icc
    (show Wc.Nontrivial from ⟨0,⟨le_rfl,hw.le⟩,W,⟨hw.le,le_rfl⟩,hw.ne⟩)
    hRw (by norm_num) hRw'
  have hd := Model2.isIncrDiffeoOn_of_contDiffOn_derivWithin_pos ordConnected_Icc
    (show Xc.Nontrivial from ⟨u,⟨le_rfl,hx.le⟩,X,⟨hx.le,le_rfl⟩,hx.ne⟩)
    hR (by norm_num) hR'
  have hJ : Rw '' Wc = J := hRw.continuousOn.image_Icc_of_monotoneOn hw.le hdw.strictMonoOn.monotoneOn
  have hI : R '' Xc = I := hR.continuousOn.image_Icc_of_monotoneOn hx.le hd.strictMonoOn.monotoneOn
  have hPrw : ContDiffOn ℝ 3 (coneDatum u 0 W rw φw) J := by
    rw [← hJ]
    exact hPw.comp (hdw.contDiffOn_inv.of_le (by norm_num)) hdw.mapsTo_inv
  have hPr : ContDiffOn ℝ 3 (coneDatum u u X r φ) I := by
    rw [← hI]
    exact hP.comp (hd.contDiffOn_inv.of_le (by norm_num)) hd.mapsTo_inv
  have hSlice : BondiConv2.fixedUSlice Q u = Wc := by
    ext w
    exact ⟨fun hw' => hw'.2,fun hw' => hQ hw'⟩
  have hImage : BondiConv2.fixedUSlice (Gt36.bondiMap rw '' Q) u = J := by
    rw [← hJ]
    ext ρ
    constructor
    · rintro ⟨⟨s,w⟩,hp,he⟩
      have hs : s = u := congrArg Prod.fst he
      subst s
      exact ⟨w,hp.2,congrArg Prod.snd he⟩
    · rintro ⟨w,hw',rfl⟩
      exact ⟨(u,w),hQ hw',rfl⟩
  have hEq : EqOn (EpsChainB.incomingBondiScalar Q rw φw u) (coneDatum u 0 W rw φw) J := by
    intro ρ hρ
    obtain ⟨w,hw',rfl⟩ := hJ.ge hρ
    let p := invFunOn (Gt36.bondiMap rw) Q (u,Rw w)
    have hPre : ∃ q ∈ Q, Gt36.bondiMap rw q = (u,Rw w) := ⟨(u,w),hQ hw',rfl⟩
    have hp : p ∈ Q := invFunOn_mem hPre
    have he : (p.1,rw p) = (u,Rw w) := invFunOn_eq hPre
    have hs : p.1 = u := congrArg Prod.fst he
    have hp' : p = (u,p.2) := Prod.ext hs rfl
    have hv : p.2 = w := hdw.strictMonoOn.injOn hp.2 hw' (by
      simpa only [Rw,← hp'] using congrArg Prod.snd he)
    change φw p = φw (u,invFunOn Rw Wc (Rw w))
    rw [hdw.leftInvOn hw', hp',hv]
  have hNative : ContDiffOn ℝ 3 (EpsChainB.incomingBondiScalar Q rw φw u)
      (BondiConv2.fixedUSlice (Gt36.bondiMap rw '' Q) u) := by
    rw [hImage]
    exact hPrw.congr hEq
  have hClip := bn05_clipped_bondi_jets hx hT hSlice (Icc_subset_Icc_right hTW)
    hdw.strictMonoOn hRw.continuousOn hd.strictMonoOn hχ hFields hNative hPr
  have h0 : rw (u,0) = r (u,lo) := by simpa only [hχ0] using (hFields 0 ⟨le_rfl,hT.le⟩).1
  have hEnd : rw (u,T) = r (u,X) := by simpa only [hχT] using (hFields T ⟨hT.le,le_rfl⟩).1
  rw [hImage,h0,hEnd] at hClip
  refine ⟨hClip.1,hClip.2.1,?_⟩
  intro j hj ρ hρ
  exact (iteratedDerivWithin_congr hEq (hClip.1 hρ)).symm.trans (hClip.2.2 j hj ρ hρ)

end CriticalCollapse.BnChainB
