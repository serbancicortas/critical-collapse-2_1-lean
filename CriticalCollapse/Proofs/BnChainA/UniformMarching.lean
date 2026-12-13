module

public import CriticalCollapse.Proofs.BnChainA.CanonicalMarching
public import CriticalCollapse.Proofs.B05274.Root

@[expose] public section
namespace CriticalCollapse.BnChainA
open Set Bnc04b B03265 Gcc258 Loc4 CentreExt SmallSet2.Unique GGGou2

/-- Graph node BNC09-Rp-LOC#uniform-bounds, actual marching application
. Choose all common widths and the top-order bound
before epsilon and the step-1 cone data, then construct the approximant
by the finite march and derive its unchanged C3/C4 norm bound. -/
theorem bnc09RpLoc_uniform_marching {q Λ uIn εa εb ε₂ εStar KC : ℝ} {P : ℝ → Prop}
    (hq : 0 ≤ q) (hΛ : Λ < 0) (hab : εa ≤ εb)
    (hJ : Icc εa εb ⊆ Ioo 0 (bncFamilyCutoff (Elem.eps1 uIn) ε₂ εStar P))
    (huIn : uIn < 0) (huIn1 : |uIn| < 1) (hKC : 0 ≤ KC) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ H : ℝ, 0 < H ∧
      H ≤ bncCornerEta0 q Λ uIn εa εb ∧ H ≤ 1/(8*(KC+1)) ∧
    ∃ η3 : ℝ, 0 < η3 ∧ η3 ≤ H ∧
    ∀ ε ∈ Icc εa εb, ∀ ρ : ℝ, 0 < ρ → ρ < H →
      let c := Elem.uEps ε
      let S := bncCornerSigma q Λ uIn εa εb ε
      ∀ rC ωC φC : ℝ → ℝ,
      ContDiffOn ℝ 4 rC (Icc 0 H) → ContDiffOn ℝ 3 ωC (Icc 0 H) →
      ContDiffOn ℝ 3 φC (Icc 0 H) →
      (∀ y ∈ Icc 0 ρ, rC y=toNullField S.1 (c,c+y) ∧
        ωC y=toNullField S.2.1 (c,c+y) ∧ φC y=toNullField S.2.2 (c,c+y)) →
      YClass.ckNorm 3 H φC+YClass.ckNorm 3 H ωC+YClass.ckNorm 4 H rC ≤ KC+1 →
      (∀ y ∈ Icc 0 H, 1/4 ≤ derivWithin rC (Icc 0 H) y) →
      (∀ y ∈ Icc 0 H, derivWithin ωC (Icc 0 H) y*derivWithin rC (Icc 0 H) y =
        derivWithin (derivWithin rC (Icc 0 H)) (Icc 0 H) y+
          rC y*(derivWithin φC (Icc 0 H) y*derivWithin φC (Icc 0 H) y)) →
      ∃ X : ℝ × ℝ → ℝ × ℝ × ℝ,
        IsDoubleNullSolution 3 Λ (bncQuadrant c H)
          (fun p => Real.exp (X p).2.1) (fun p => (X p).1) (fun p => (X p).2.2) ∧
        (∀ p ∈ Icc (c-H) c ×ˢ Icc c (c+ρ),
          (X p).1=toNullField S.1 p ∧ (X p).2.1=toNullField S.2.1 p ∧
          (X p).2.2=toNullField S.2.2 p) ∧
        (∀ y ∈ Icc 0 H, (X (c,c+y)).1=rC y ∧
          (X (c,c+y)).2.1=ωC y ∧ (X (c,c+y)).2.2=φC y) ∧
        Inv.fieldCkNorm 3 (bncQuadrant c η3) (fun p => (X p).2.2)+
          Inv.fieldCkNorm 3 (bncQuadrant c η3) (fun p => (X p).2.1)+
          Inv.fieldCkNorm 4 (bncQuadrant c η3) (fun p => (X p).1) ≤ C := by
  obtain ⟨B,_,ηm,hηm,hηm0,hMarch⟩ := bnc09RpLoc_canonical_marching hq hΛ hab hJ huIn huIn1 hKC
  obtain ⟨C,hC,η2,hη2,_,hBound⟩ := B05274.bnc0905 hq hΛ hab hJ huIn huIn1 hKC
  let H := min (min (ηm/2) (η2/2)) (1/(8*(KC+1)))
  have hH : 0 < H := lt_min (lt_min (by positivity) (by positivity)) (by positivity)
  have hHm : H ≤ ηm/2 := (min_le_left _ _).trans (min_le_left _ _)
  have hH2 : H ≤ η2/2 := (min_le_left _ _).trans (min_le_right _ _)
  have hH0 : H ≤ bncCornerEta0 q Λ uIn εa εb := (by linarith : H ≤ ηm).trans hηm0
  obtain ⟨η3,hη3,hη3H,hTop⟩ := hBound H hH hH2
  refine ⟨C,hC,H,hH,hH0,min_le_right _ _,η3,hη3,hη3H,?_⟩
  intro ε hε ρ hρ hρH c S rC ωC φC cr cw cp he hn hslope hray
  obtain ⟨X,hX,hbase,hcone,_,_⟩ := hMarch H hH hHm ε hε ρ hρ hρH rC ωC φC
    cr cw cp he hn hslope hray
  have logEq : (fun p => Real.log (Real.exp (X p).2.1))=(fun p => (X p).2.1) :=
    funext (fun _ => Real.log_exp _)
  have htrR : EqOn (fun y => (X (c,c+y)).1) rC (Icc 0 H) := fun y hy => (hcone y hy).1
  have htrW : EqOn (fun y => (X (c,c+y)).2.1) ωC (Icc 0 H) := fun y hy => (hcone y hy).2.1
  have htrF : EqOn (fun y => (X (c,c+y)).2.2) φC (Icc 0 H) := fun y hy => (hcone y hy).2.2
  have jets : ∀ u ∈ Icc (c-H) c, ∀ w : List Bool, w.length ≤ 3 →
      wordPartial (bncQuadrant c H) w (fun p => (X p).1) (u,c)=
        wordPartial (centreTriangle (c-bncCornerEta0 q Λ uIn εa εb) (c+bncCornerEta0 q Λ uIn εa εb))
          w (toNullField S.1) (u,c) ∧
      wordPartial (bncQuadrant c H) w (fun p => (X p).2.1) (u,c)=
        wordPartial (centreTriangle (c-bncCornerEta0 q Λ uIn εa εb) (c+bncCornerEta0 q Λ uIn εa εb))
          w (toNullField S.2.1) (u,c) ∧
      wordPartial (bncQuadrant c H) w (fun p => (X p).2.2) (u,c)=
        wordPartial (centreTriangle (c-bncCornerEta0 q Λ uIn εa εb) (c+bncCornerEta0 q Λ uIn εa εb))
          w (toNullField S.2.2) (u,c) := by
    obtain ⟨_,rr,ww,ff⟩ := bnc09RpLoc_reference_regular hq hΛ hab hJ huIn huIn1 hε
    have cwx : ContDiffOn ℝ 3 (fun p => (X p).2.1) (bncQuadrant c H) := by
      have hh := hX.2.2.1.log (fun p _ => (Real.exp_pos (X p).2.1).ne')
      rwa [logEq] at hh
    intro u hu w hw
    exact ⟨bnc09RpLoc_E1_jets_of_base hH hρ hH0 hρH.le (hX.2.2.2.1.of_le (by norm_num))
        (rr.of_le (by norm_num)) (fun p hp => (hbase p hp).1) u hu w hw,
      bnc09RpLoc_E1_jets_of_base hH hρ hH0 hρH.le cwx ww
        (fun p hp => (hbase p hp).2.1) u hu w hw,
      bnc09RpLoc_E1_jets_of_base hH hρ hH0 hρH.le hX.2.2.2.2.1 ff
        (fun p hp => (hbase p hp).2.2) u hu w hw⟩
  refine ⟨X,hX,hbase,hcone,?_⟩
  have hh := hTop ε hε (fun p => Real.exp (X p).2.1) (fun p => (X p).1) (fun p => (X p).2.2)
    hX (by rw [logEq]; exact jets)
    (cp.congr htrF) (by simpa only [Real.log_exp] using cw.congr htrW) (cr.congr htrR)
    (by
      simp only [Real.log_exp]
      rw [Bnc293.bnc09RpLoc_ckNorm_congr htrF,Bnc293.bnc09RpLoc_ckNorm_congr htrW,
        Bnc293.bnc09RpLoc_ckNorm_congr htrR]
      exact hn)
  rwa [logEq] at hh

end CriticalCollapse.BnChainA
