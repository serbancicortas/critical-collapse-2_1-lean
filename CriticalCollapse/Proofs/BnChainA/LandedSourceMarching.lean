module

public import CriticalCollapse.Proofs.BnChainA.CanonicalSourceJets
public import CriticalCollapse.Proofs.BnChainA.DirectSourceMarching

@[expose] public section
namespace CriticalCollapse.BnChainA
open Set Filter Topology YClass Bnc293 Bnc04b Bnc04d B03265 Gcc258 Loc4 CentreExt
open SmallSet2.Unique Goursat GtCore148 B0 B0x287 Elem B0ChainB
open scoped ContDiff

/-- Graph node BNC09-Rp-LOC#marching:
the actual background is produced by landed B0-SOL and the source
Def. 6.1 cone traces are matched to the EXACT canonical reference internally.
The cutoff approximants and their complete finite march have all edge,
constraint, overlap, width and termination clauses. No named predecessor,
compatibility, solution or strip estimate is assumed. The common cutoffs
and norm bound precede epsilon and the approximant index. -/
theorem bnc09RpLoc_marching_from_landed_solution
    (N : ℕ) (hn : 4 ≤ N) (Λ : ℝ) (hΛ : Λ < 0) :
    ∃ U Vstar : ℝ, 0 < U ∧ 0 < Vstar ∧
    ∀ uIn V0 : ℝ, |uIn| ≤ U → uIn < 0 → 0 < V0 → V0 ≤ Vstar →
    ∃ Ω2 r φ : ℝ × ℝ → ℝ,
    (IsDoubleNullSolution 3 Λ (b0P N uIn V0) Ω2 r φ ∧
      (∀ k : ℕ, ContDiffOn ℝ k (paperLapse N Ω2) (b0D uIn) ∧
        ContDiffOn ℝ k (fun p => r (toUV N p)) (b0D uIn) ∧
        ContDiffOn ℝ k (fun p => φ (toUV N p)) (b0D uIn)) ∧
      ∀ u ∈ Ico uIn 0, r (u,b0VGamma N u)=0 ∧
        hawkingMass Λ (b0P N uIn V0) Ω2 r (u,b0VGamma N u)=0 ∧
        φ (u,b0VGamma N u)=-b0c N*Real.log (-u) ∧
        partialV (b0P N uIn V0) r (u,b0VGamma N u)/
          (2*(N:ℝ)*|b0VGamma N u|^(2*(N:ℝ)-1))=1/2) ∧
    ∀ {KC εa εb ε₂ εStar : ℝ} {P : ℝ → Prop},
    εa ≤ εb →
    Icc εa εb ⊆ Ioo 0 (bncFamilyCutoff (eps1 uIn) ε₂ εStar P) → 0 ≤ KC →
    ∃ C : ℝ, 0 < C ∧ ∃ η2 : ℝ, 0 < η2 ∧
      η2 ≤ bncCornerEta0 (b0c N) Λ uIn εa εb ∧
    let H := η2/2
    ∀ ε ∈ Icc εa εb, ∀ {χ φC rC ωC : ℝ → ℝ}
    (hχ : ContDiff ℝ 4 χ) (hχnear : ∀ x ∈ Icc (0 : ℝ) 1, χ x = 1)
    (hχfar : ∀ x ≥ (2 : ℝ), χ x = 0)
    (hφC : ContDiffOn ℝ 3 φC (Icc 0 H)) (hrC : ContDiffOn ℝ 4 rC (Icc 0 H))
    (hωC : ContDiffOn ℝ 3 ωC (Icc 0 H))
    (hωC0 : ωC 0 = 0)
    (hrC0 : derivWithin rC (Icc 0 H) 0 = 1/2)
    (hK : ckNorm 3 H φC+ckNorm 3 H ωC+ckNorm 4 H rC ≤ KC)
    (hrData : ∀ y ∈ Icc 0 H, rC y=r (toUV N (uEps ε,uEps ε+y)))
    (hφData : ∀ y ∈ Icc 0 H, φC y=(1-ε)*φ (toUV N (uEps ε,uEps ε+y)))
    (hRayC : ∀ x ∈ Icc 0 H,
      derivWithin ωC (Icc 0 H) x*derivWithin rC (Icc 0 H) x =
      derivWithin (derivWithin rC (Icc 0 H)) (Icc 0 H) x+
        rC x*(derivWithin φC (Icc 0 H) x*derivWithin φC (Icc 0 H) x))
    {ρ : ℕ → ℝ} (hρ : ∀ n, 0 < ρ n) (hρH : ∀ n, ρ n < H/4)
    (_hρmono : Antitone ρ) (hρlim : Tendsto ρ atTop (𝓝 0)),
    let c := Elem.uEps ε
    let S := bncCornerSigma (b0c N) Λ uIn εa εb ε
    let φS := fun y => toNullField S.2.2 (c,c+y)
    let rS := fun y => toNullField S.1 (c,c+y)
    let φn := fun n => coneCutoffApprox χ (ρ n) φC φS
    let rn := fun n => coneCutoffApprox χ (ρ n) rC rS
    let ωn := fun n => coneCutoffLogLapse H χ (ρ n) rC φC rS φS
    ∃ n₀ : ℕ, ∀ n ≥ n₀,
      let ρ := ρ n
      let rC := rn n
      let ωC := ωn n
      let φC := φn n
      ∃ X : ℝ × ℝ → ℝ × ℝ × ℝ,
        IsDoubleNullSolution 3 Λ (bncQuadrant c H)
          (fun p => Real.exp (X p).2.1) (fun p => (X p).1) (fun p => (X p).2.2) ∧
        (∀ p ∈ Icc (c-H) c ×ˢ Icc c (c+ρ),
          (X p).1=toNullField S.1 p ∧ (X p).2.1=toNullField S.2.1 p ∧
          (X p).2.2=toNullField S.2.2 p) ∧
        (∀ y ∈ Icc 0 H, (X (c,c+y)).1=rC y ∧
          (X (c,c+y)).2.1=ωC y ∧ (X (c,c+y)).2.2=φC y) ∧
        Inv.fieldCkNorm 2 (bncQuadrant c H) (fun p => (X p).2.2)+
          Inv.fieldCkNorm 2 (bncQuadrant c H) (fun p => (X p).2.1)+
          Inv.fieldCkNorm 3 (bncQuadrant c H) (fun p => (X p).1) ≤ C ∧
        (∀ p ∈ bncQuadrant c H, (p.2-p.1)/4 ≤ (X p).1) ∧
        (∀ p ∈ bncQuadrant c H,
          cornerJetProfile (bncQuadrant c H) (fun p => (X p).1)
            (fun p => (X p).2.1) (fun p => (X p).2.2) p ≤ C) ∧
        let D := C+bncCornerKL2 (b0c N) Λ εa+KC+1
        let a := aStarGT10 |Λ| (ρ/16) H D
        0 < a ∧ (∀ D' : ℝ, 0 ≤ D' → D' ≤ D →
          a ≤ aStarGT10 |Λ| (ρ/16) H D') ∧ ∃ x : ℕ → ℝ,
          x 0=0 ∧ (∀ k, 0 ≤ x k ∧ x k ≤ H) ∧
          (∀ k, 0 < x (k+1)) ∧
          (∀ k, x (k+1)=min (max (x k-a/2) 0+a) H) ∧
          (∀ k, min (x k+a/2) H ≤ x (k+1)) ∧ x ⌈2*H/a⌉₊=H ∧
          (∀ k, 0 < x k →
            IsDoubleNullSolution 3 Λ (bncMarchDomain c H ρ (x k))
              (fun p => Real.exp (X p).2.1) (fun p => (X p).1) (fun p => (X p).2.2)) ∧
          ∀ k, x k < H →
            let s := max (x k-a/2) 0
            let e := min (s+a) H
            let IL := Icc (c+ρ/2) (c+H)
            let IB := Icc (c-e) (c-s)
            (∀ v ∈ IL, ‖X (c-s,v)‖ ≤ C ∧
              ‖derivWithin (fun t => X (c-s,t)) IL v‖ ≤ C ∧
              (v-(c-s))/4 ≤ (X (c-s,v)).1 ∧ 2*(ρ/16) ≤ (X (c-s,v)).1) ∧
            (∀ v ∈ IL, ∀ j : ℕ, j ≤ 2 →
              |iteratedDerivWithin j (fun z => (X (c-s,z)).1) IL v| ≤ C) ∧
            (∀ u ∈ IB, 2*(ρ/16) ≤ (X (u,c+ρ/2)).1) ∧
            (∀ u ∈ IB, edgeRay IB (fun t => X (t,c+ρ/2)) u=0) ∧
            (∀ v ∈ IL, edgeRay IL (fun t => X (c-s,t)) v=0) ∧
            ∃ W : ℝ × ℝ → ℝ × ℝ × ℝ,
              IsDoubleNullSolution 3 Λ (bncMarchStrip c H ρ s e)
                (fun p => Real.exp (W p).2.1) (fun p => (W p).1) (fun p => (W p).2.2) ∧
              (∀ p ∈ bncMarchStrip c H ρ s e, ρ/16 ≤ (W p).1) ∧
              (∀ v ∈ IL, W (c-s,v)=X (c-s,v)) ∧
              (∀ u ∈ IB, W (u,c+ρ/2)=X (u,c+ρ/2)) ∧
              EqOn W X (bncMarchStrip c H ρ s e) ∧
              EqOn W (fun p => (toNullField S.1 p,toNullField S.2.1 p,toNullField S.2.2 p))
                (Icc (c-e) (c-s) ×ˢ Icc (c+ρ/2) (c+ρ)) ∧
              (interior (Icc (c-e) (c-s) ×ˢ Icc (c+ρ/2) (c+ρ))).Nonempty ∧
              (0 < x k → (interior
                (Icc (c-x k) (c-s) ×ˢ Icc (c+ρ/2) (c+H))).Nonempty) ∧
              (0 < x k → EqOn W X
                (Icc (c-x k) (c-s) ×ˢ Icc (c+ρ/2) (c+H))) ∧
              min (x k+a/2) H ≤ e := by
  obtain ⟨U,Vstar,C_I,C_H,hU,hVstar,hCI,hCH,produce⟩ :=
    B0ChainANinth.b0Sol_source N hn Λ hΛ
  refine ⟨min U (1/2),Vstar,lt_min hU (by norm_num),hVstar,?_⟩
  intro uIn V0 hu huIn hV0 hVstar
  obtain ⟨ΩI,rI,φI,ΩV,rV,φV,h31,h41,Ω2,r,φ,hs⟩ :=
    produce uIn V0 (hu.trans (min_le_left _ _)) huIn hV0 hVstar
  refine ⟨Ω2,r,φ,hs,?_⟩
  intro KC εa εb ε₂ εStar P hab hJ hKC
  have huIn1 : |uIn| < 1 := (hu.trans (min_le_right _ _)).trans_lt (by norm_num)
  obtain ⟨C,hC,η2,hη2,hη20,march⟩ := bnc09RpLoc_complete_marching_of_inputs
    (b0Par_c_pos N hn).le hΛ hab hJ huIn huIn1 hKC
  refine ⟨C,hC,η2,hη2,hη20,?_⟩
  intro H ε hε χ φC rC ωC hχ hχnear hχfar hφC hrC hωC hωC0 hrC0 hK
    hrData hφData hRayC ρ hρ hρH hρmono hρlim
  have hH : 0 < H := by dsimp [H]; positivity
  have hHη : H ≤ bncCornerEta0 (b0c N) Λ uIn εa εb := by dsimp [H]; linarith
  have jets := bn06_canonical_cone_jets hn hΛ hab hJ huIn huIn1 hV0 hε hH hHη
    hs hrData hφData hωC hωC0 (by
      simpa only [show (2:ℕ)=1+1 from rfl, iteratedDerivWithin_succ,
        iteratedDerivWithin_one,iteratedDerivWithin_zero] using hRayC)
  exact march ε hε hχ hχnear hχfar hφC hrC hωC hωC0 hrC0 hK jets hRayC
    hρ hρH hρmono hρlim

end CriticalCollapse.BnChainA
