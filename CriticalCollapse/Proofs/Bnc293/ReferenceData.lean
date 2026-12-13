module

public import CriticalCollapse.Proofs.B05274.Root
public import CriticalCollapse.Proofs.Gcc258.Centre

@[expose] public section

namespace CriticalCollapse.Bnc293

open Set Loc4 Loc4b GtCt14 Gcc258 B03265 CentreExt SmallSet2.Unique

/-- Graph node BNC09-Rp-LOC#approx-cone-data:
the shifted outgoing trace has the actual frozen tangential jets, including
one-sided endpoints of the closed data interval. -/
theorem bnc09RpLoc_trace_v {D : Set (ℝ × ℝ)} {H c : ℝ}
    (hD : UniqueDiffOn ℝ D) (hH : 0 < H)
    (hm : MapsTo (fun y : ℝ => (c,c+y)) (Icc 0 H) D) (n : ℕ)
    {f : ℝ × ℝ → ℝ} (hf : ContDiffOn ℝ n f D) :
    ∀ y ∈ Icc 0 H, iteratedDerivWithin n (fun t => f (c,c+t)) (Icc 0 H) y =
      (partialV D)^[n] f (c,c+y) := by
  have hl (y : ℝ) : HasDerivWithinAt (fun t : ℝ => (c,c+t)) ((0 : ℝ),1) (Icc 0 H) y := by
    exact (hasDerivWithinAt_const y (Icc 0 H) c).prodMk
      ((hasDerivWithinAt_id y (Icc 0 H)).const_add c)
  induction n with
  | zero => intro y hy; rfl
  | succ n ih =>
    have hn : ContDiffOn ℝ n f D := hf.of_le (by exact_mod_cast Nat.le_succ n)
    have hg : ContDiffOn ℝ 1 ((partialV D)^[n] f) D :=
      contDiffOn_iterate_dirD (e := (0,1)) hD n 1 (by simpa [Nat.add_comm] using hf)
    intro y hy
    rw [iteratedDerivWithin_succ,derivWithin_congr (ih hn) (ih hn y hy),Function.iterate_succ_apply']
    exact ((hg.differentiableOn one_ne_zero _ (hm hy)).hasFDerivWithinAt.comp_hasDerivWithinAt
      y (hl y) hm).derivWithin (uniqueDiffOn_Icc hH y hy)

/-- Graph node BNC09-Rp-LOC#approx-cone-data (using BNC09-00/01S): the actual canonical Sigma reference supplies all
the regularity, vertex normalization and Raychaudhuri premises used by
the one-dimensional cutoff construction. No reference jet is assumed. -/
theorem bnc09RpLoc_reference_data {q Λ uIn εa εb ε ε₂ εStar H : ℝ} {P : ℝ → Prop}
    (hq : 0 ≤ q) (hΛ : Λ < 0) (hab : εa ≤ εb)
    (hJ : Icc εa εb ⊆ Ioo 0 (bncFamilyCutoff (Elem.eps1 uIn) ε₂ εStar P))
    (huIn : uIn < 0) (huIn1 : |uIn| < 1) (hε : ε ∈ Icc εa εb)
    (hH : 0 < H) (hHη : H ≤ bncCornerEta0 q Λ uIn εa εb) :
    let _η0 := bncCornerEta0 q Λ uIn εa εb
    let c := Elem.uEps ε
    let X := bncCornerSigma q Λ uIn εa εb ε
    ContDiffOn ℝ 3 (fun y => toNullField X.2.2 (c,c+y)) (Icc 0 H) ∧
    ContDiffOn ℝ 4 (fun y => toNullField X.1 (c,c+y)) (Icc 0 H) ∧
    ContDiffOn ℝ 3 (fun y => toNullField X.2.1 (c,c+y)) (Icc 0 H) ∧
    toNullField X.2.1 (c,c)=0 ∧
    (∀ y ∈ Icc 0 H,
      derivWithin (fun t => toNullField X.2.1 (c,c+t)) (Icc 0 H) y*
        derivWithin (fun t => toNullField X.1 (c,c+t)) (Icc 0 H) y =
      derivWithin (derivWithin (fun t => toNullField X.1 (c,c+t)) (Icc 0 H)) (Icc 0 H) y+
        toNullField X.1 (c,c+y)*
          (derivWithin (fun t => toNullField X.2.2 (c,c+t)) (Icc 0 H) y*
            derivWithin (fun t => toNullField X.2.2 (c,c+t)) (Icc 0 H) y)) := by
  intro η0 c X
  obtain ⟨hη,hlo,htop,hwidth⟩ := bnc0903_reference_interval hΛ hab hJ huIn huIn1 hε
  obtain ⟨hF,hn2,_⟩ := bnc0901S_datumBounds hq hε hJ huIn1 (by positivity : 0<2*η0) hlo htop
  have hd : 2*η0 ≤ Bnc238.delta14' (bncFamilyRadius q Λ εa) := hwidth.trans (min_le_left _ _)
  obtain ⟨hX,cf,cw,cr⟩ := bnc0901S_sigma_spec hΛ (by positivity : 0<2*η0) hd hF hn2
  change X ∈ classUJ Λ (bncCentreDatum q ε) (c-η0) (2*η0) at hX
  change ContDiffOn ℝ 3 X.2.2 (deltaJ (c-η0) (2*η0)) at cf
  change ContDiffOn ℝ 3 X.2.1 (deltaJ (c-η0) (2*η0)) at cw
  change ContDiffOn ℝ 4 X.1 (deltaJ (c-η0) (2*η0)) at cr
  have hs := gtContC_nullSolution (k := 3) (by norm_num) hΛ (by positivity : 0<2*η0) hX cr cw cf
  have rf := gtCt14Uniqueness_nullRegular cr
  have wf := gtCt14Uniqueness_nullRegular cw
  have pf := gtCt14Uniqueness_nullRegular cf
  have hend : c-η0+2*η0=c+η0 := by ring
  rw [hend] at hs rf wf pf
  have hm : MapsTo (fun y : ℝ => (c,c+y)) (Icc 0 H) (centreTriangle (c-η0) (c+η0)) := by
    intro y hy
    exact ⟨by linarith,by linarith [hy.1],by linarith [hy.2]⟩
  have hline (k : ℕ) : ContDiffOn ℝ k (fun y : ℝ => (c,c+y)) (Icc 0 H) := by fun_prop
  have hc := LocexFrozen208.nullCentreData (by positivity : 0<2*η0) hX c
    (show c ∈ Icc (c-η0) (c-η0+2*η0) from ⟨by linarith,by linarith⟩)
  have hz : toNullField X.2.1 (c,c)=0 := by simpa only [Real.log_exp] using hc.2.2.1
  refine ⟨pf.comp (hline 3) hm,rf.comp (hline 4) hm,wf.comp (hline 3) hm,hz,?_⟩
  intro y hy
  have he := (GtMisc.gt22_pureRadius_equations (GtMisc.gt19_solution_two hs) (hm hy)).2
  dsimp only at he
  have hlog : (fun p => Real.log (Real.exp (toNullField X.2.1 p))) = toNullField X.2.1 := by
    funext p
    exact Real.log_exp _
  rw [hlog] at he
  have dr := bnc09RpLoc_trace_v hs.2.1 hH hm 1 (rf.of_le (by norm_num)) y hy
  have dw := bnc09RpLoc_trace_v hs.2.1 hH hm 1 (wf.of_le (by norm_num)) y hy
  have dp := bnc09RpLoc_trace_v hs.2.1 hH hm 1 (pf.of_le (by norm_num)) y hy
  have ddr := bnc09RpLoc_trace_v hs.2.1 hH hm 2 (rf.of_le (by norm_num)) y hy
  simp only [iteratedDerivWithin_one,Function.iterate_one] at dr dw dp
  simp only [iteratedDerivWithin_succ,iteratedDerivWithin_zero,Function.iterate_succ_apply',
    Function.iterate_zero_apply] at ddr
  rw [← dr,← dw,← dp,← ddr] at he
  nlinarith only [he]

end CriticalCollapse.Bnc293
