module

public import CriticalCollapse.Proofs.BnChainA.UniformMarching
public import CriticalCollapse.Proofs.Bnc293.ApproxCanonical

@[expose] public section
namespace CriticalCollapse.BnChainA
open Set Filter Topology YClass Bnc04b B03265 Gcc258 Loc4 CentreExt SmallSet2.Unique Bnc293

/-- Graph nodes BNC09-Rp-LOC#marching and #uniform-bounds, actual
cutoff family. Constructs all approximant solutions
by the finite march, with their literal cutoff cone data, canonical
base agreement and common top-order norm. The sole unresolved named
predecessor is the complete four-clause BN-06 conclusion. -/
theorem bnc09RpLoc_approximation_marching_of_inputs
    {KC Λ q uIn εa εb ε₂ εStar : ℝ} {P : ℝ → Prop}
    (hq : 0 ≤ q) (hΛ : Λ < 0) (hab : εa ≤ εb)
    (hJ : Icc εa εb ⊆ Ioo 0 (bncFamilyCutoff (Elem.eps1 uIn) ε₂ εStar P))
    (huIn : uIn < 0) (huIn1 : |uIn| < 1) (hKC : 0 ≤ KC) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ H : ℝ, 0 < H ∧
      H ≤ bncCornerEta0 q Λ uIn εa εb ∧ H ≤ 1/(8*(KC+1)) ∧
    ∃ η3 : ℝ, 0 < η3 ∧ η3 ≤ H ∧
    ∀ ε ∈ Icc εa εb, ∀ {χ φC rC ωC : ℝ → ℝ}
    (hχ : ContDiff ℝ 4 χ) (hχnear : ∀ x ∈ Icc (0 : ℝ) 1, χ x = 1)
    (hχfar : ∀ x ≥ (2 : ℝ), χ x = 0)
    (hφC : ContDiffOn ℝ 3 φC (Icc 0 H)) (hrC : ContDiffOn ℝ 4 rC (Icc 0 H))
    (hωC : ContDiffOn ℝ 3 ωC (Icc 0 H))
    (hωC0 : ωC 0 = 0)
    (hrC0 : derivWithin rC (Icc 0 H) 0 = 1/2)
    (hK : ckNorm 3 H φC+ckNorm 3 H ωC+ckNorm 4 H rC ≤ KC)
    (hBn06 :
      let c := Elem.uEps ε
      let X := bncCornerSigma q Λ uIn εa εb ε
      let φS := fun y => toNullField X.2.2 (c,c+y)
      let rS := fun y => toNullField X.1 (c,c+y)
      let ωS := fun y => toNullField X.2.1 (c,c+y)
      (∀ j ≤ 5, iteratedDerivWithin j φC (Icc 0 H) 0 = iteratedDerivWithin j φS (Icc 0 H) 0) ∧
      (∀ j ≤ 4, iteratedDerivWithin j rC (Icc 0 H) 0 = iteratedDerivWithin j rS (Icc 0 H) 0) ∧
      (∀ j ≤ 3, iteratedDerivWithin j ωC (Icc 0 H) 0 = iteratedDerivWithin j ωS (Icc 0 H) 0) ∧
      (iteratedDerivWithin 5 rC (Icc 0 H) 0-iteratedDerivWithin 5 rS (Icc 0 H) 0 =
        (3*|Λ|/16)*ε*(2-ε)*q^2/c^2 ∧
        iteratedDerivWithin 5 rC (Icc 0 H) 0 ≠ iteratedDerivWithin 5 rS (Icc 0 H) 0))
    (hRayC : ∀ x ∈ Icc 0 H,
      derivWithin ωC (Icc 0 H) x*derivWithin rC (Icc 0 H) x =
      derivWithin (derivWithin rC (Icc 0 H)) (Icc 0 H) x+
        rC x*(derivWithin φC (Icc 0 H) x*derivWithin φC (Icc 0 H) x))
    {ρ : ℕ → ℝ} (hρ : ∀ n, 0 < ρ n) (hρH : ∀ n, ρ n < H/4)
    (_hρmono : Antitone ρ) (hρlim : Tendsto ρ atTop (𝓝 0)),
    let c := Elem.uEps ε
    let S := bncCornerSigma q Λ uIn εa εb ε
    let φS := fun y => toNullField S.2.2 (c,c+y)
    let rS := fun y => toNullField S.1 (c,c+y)
    let φn := fun n => coneCutoffApprox χ (ρ n) φC φS
    let rn := fun n => coneCutoffApprox χ (ρ n) rC rS
    let ωn := fun n => coneCutoffLogLapse H χ (ρ n) rC φC rS φS
    ∃ (n₀ : ℕ) (X : ℕ → ℝ × ℝ → ℝ × ℝ × ℝ),
      (∀ n ≥ n₀,
        IsDoubleNullSolution 3 Λ (bncQuadrant c H)
          (fun p => Real.exp (X n p).2.1) (fun p => (X n p).1) (fun p => (X n p).2.2) ∧
        (∀ p ∈ Icc (c-H) c ×ˢ Icc c (c+ρ n),
          (X n p).1=toNullField S.1 p ∧ (X n p).2.1=toNullField S.2.1 p ∧
          (X n p).2.2=toNullField S.2.2 p) ∧
        (∀ y ∈ Icc 0 H, (X n (c,c+y)).1=rn n y ∧
          (X n (c,c+y)).2.1=ωn n y ∧ (X n (c,c+y)).2.2=φn n y) ∧
        Inv.fieldCkNorm 3 (bncQuadrant c η3) (fun p => (X n p).2.2)+
          Inv.fieldCkNorm 3 (bncQuadrant c η3) (fun p => (X n p).2.1)+
          Inv.fieldCkNorm 4 (bncQuadrant c η3) (fun p => (X n p).1) ≤ C) ∧
      Tendsto (fun n => ckNorm 3 H ((fun y => (X n (c,c+y)).2.2)-φC)+
        ckNorm 4 H ((fun y => (X n (c,c+y)).1)-rC)+
        ckNorm 3 H ((fun y => (X n (c,c+y)).2.1)-ωC)) atTop (𝓝 0) := by
  classical
  obtain ⟨C,hC,H,hH,hH0,hwidth,η3,hη3,hη3H,hMarch⟩ :=
    bnc09RpLoc_uniform_marching hq hΛ hab hJ huIn huIn1 hKC
  refine ⟨C,hC,H,hH,hH0,hwidth,η3,hη3,hη3H,?_⟩
  intro ε hε χ φC rC ωC hχ hχnear hχfar hφC hrC hωC hωC0 hrC0 hK hBn06 hRayC
    ρ hρ hρH hρmono hρlim c S φS rS φn rn ωn
  obtain ⟨regular,convergence,n₀,data⟩ := bnc09RpLoc_approxConeData_canonical_of_inputs
    hq hΛ hab hJ huIn huIn1 hε hH hH0 hKC hwidth
    hχ hχnear hχfar hφC hrC hωC hωC0 hrC0 hK hBn06 hRayC hρ hρH hρmono hρlim
  have existsX (n : {n : ℕ // n₀ ≤ n}) :=
    hMarch ε hε (ρ n) (hρ n) (by linarith [hρH n]) (rn n) (ωn n) (φn n)
      (regular n).2.1 (data n n.property).1 (regular n).1
      (fun y hy => ⟨(data n n.property).2.1 y hy |>.2.1,
        (data n n.property).2.1 y hy |>.2.2,(data n n.property).2.1 y hy |>.1⟩)
      (data n n.property).2.2.1 (data n n.property).2.2.2.1 (data n n.property).2.2.2.2
  choose X' spec using existsX
  let X := fun n => if hn : n₀ ≤ n then X' ⟨n,hn⟩ else fun _ => (0,0,0)
  have hspec (n : ℕ) (hn : n₀ ≤ n) := spec ⟨n,hn⟩
  refine ⟨n₀,X,?_,?_⟩
  · intro n hn
    simpa only [X,dite_eq_left hn] using hspec n hn
  · apply convergence.congr'
    filter_upwards [eventually_ge_atTop n₀] with n hn
    have ht := (hspec n hn).2.2.1
    have er : EqOn (fun y => (X n (c,c+y)).1-rC y) (rn n-rC) (Icc 0 H) := by
      intro y hy
      simpa only [X,dite_eq_left hn,c,Pi.sub_apply] using congrArg (fun z => z-rC y) (ht y hy).1
    have ew : EqOn (fun y => (X n (c,c+y)).2.1-ωC y) (ωn n-ωC) (Icc 0 H) := by
      intro y hy
      simpa only [X,dite_eq_left hn,c,Pi.sub_apply] using congrArg (fun z => z-ωC y) (ht y hy).2.1
    have ep : EqOn (fun y => (X n (c,c+y)).2.2-φC y) (φn n-φC) (Icc 0 H) := by
      intro y hy
      simpa only [X,dite_eq_left hn,c,Pi.sub_apply] using congrArg (fun z => z-φC y) (ht y hy).2.2
    have nr : ckNorm 4 H ((fun y => (X n (c,c+y)).1)-rC)=ckNorm 4 H (rn n-rC) :=
      bnc09RpLoc_ckNorm_congr er
    have nw : ckNorm 3 H ((fun y => (X n (c,c+y)).2.1)-ωC)=ckNorm 3 H (ωn n-ωC) :=
      bnc09RpLoc_ckNorm_congr ew
    have np : ckNorm 3 H ((fun y => (X n (c,c+y)).2.2)-φC)=ckNorm 3 H (φn n-φC) :=
      bnc09RpLoc_ckNorm_congr ep
    change ckNorm 3 H (φn n-φC)+ckNorm 4 H (rn n-rC)+ckNorm 3 H (ωn n-ωC)=_
    rw [nr,nw,np]

end CriticalCollapse.BnChainA
