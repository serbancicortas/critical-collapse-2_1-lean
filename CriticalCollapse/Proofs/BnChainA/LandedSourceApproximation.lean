module

public import CriticalCollapse.Proofs.BnChainA.CanonicalSourceJets
public import CriticalCollapse.Proofs.BnChainA.Approximation
public import CriticalCollapse.Proofs.BnChainA.ApproximationMarching

@[expose] public section
namespace CriticalCollapse.BnChainA
open Set Filter Topology YClass Bnc293 Bnc04b B03265 Gcc258 Loc4 CentreExt SmallSet2.Unique
open B0 B0x287 Elem B0ChainB

/-- Graph node BNC09-Rp-LOC#approx-cone-data:
all cutoff formulas, regularity, exact near-vertex agreement, norm convergence,
positive slope and Ray constraints for the actual source cone. The full
canonical BN-06 conclusion is derived internally from landed B0-SOL. -/
theorem bnc09RpLoc_approxConeData_from_landed_solution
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
    εa ≤ εb → Icc εa εb ⊆ Ioo 0 (bncFamilyCutoff (eps1 uIn) ε₂ εStar P) → 0 ≤ KC →
    ∃ H > 0, H ≤ bncCornerEta0 (b0c N) Λ uIn εa εb/2 ∧ ∀ ε ∈ Icc εa εb,
    ∀ {χ φC rC ωC : ℝ → ℝ}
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
    let X := bncCornerSigma (b0c N) Λ uIn εa εb ε
    let φS := fun y => toNullField X.2.2 (c,c+y)
    let rS := fun y => toNullField X.1 (c,c+y)
    let ωS := fun y => toNullField X.2.1 (c,c+y)
    let φn := fun n => coneCutoffApprox χ (ρ n) φC φS
    let rn := fun n => coneCutoffApprox χ (ρ n) rC rS
    let ωn := fun n => coneCutoffLogLapse H χ (ρ n) rC φC rS φS
    (∀ n, ContDiffOn ℝ 3 (φn n) (Icc 0 H) ∧ ContDiffOn ℝ 4 (rn n) (Icc 0 H) ∧ ωn n 0 = 0) ∧
    Tendsto (fun n => ckNorm 3 H (φn n-φC)+ckNorm 4 H (rn n-rC)+ckNorm 3 H (ωn n-ωC))
      atTop (𝓝 0) ∧
    ∃ n₀ : ℕ, ∀ n ≥ n₀,
      ContDiffOn ℝ 3 (ωn n) (Icc 0 H) ∧
      (∀ y ∈ Icc 0 (ρ n), φn n y=φS y ∧ rn n y=rS y ∧ ωn n y=ωS y) ∧
      ckNorm 3 H (φn n)+ckNorm 3 H (ωn n)+ckNorm 4 H (rn n) ≤ KC+1 ∧
      (∀ y ∈ Icc 0 H, 1/4 ≤ derivWithin (rn n) (Icc 0 H) y) ∧
      (∀ y ∈ Icc 0 H, derivWithin (ωn n) (Icc 0 H) y*derivWithin (rn n) (Icc 0 H) y =
        derivWithin (derivWithin (rn n) (Icc 0 H)) (Icc 0 H) y+
          rn n y*(derivWithin (φn n) (Icc 0 H) y*derivWithin (φn n) (Icc 0 H) y)) := by
  obtain ⟨U,Vstar,C_I,C_H,hU,hVstar,hCI,hCH,produce⟩ :=
    B0ChainANinth.b0Sol_source N hn Λ hΛ
  refine ⟨min U (1/2),Vstar,lt_min hU (by norm_num),hVstar,?_⟩
  intro uIn V0 hu huIn hV0 hVstar
  obtain ⟨ΩI,rI,φI,ΩV,rV,φV,h31,h41,Ω2,r,φ,hs⟩ :=
    produce uIn V0 (hu.trans (min_le_left _ _)) huIn hV0 hVstar
  refine ⟨Ω2,r,φ,hs,?_⟩
  intro KC εa εb ε₂ εStar P hab hJ hKC
  have huIn1 : |uIn| < 1 := (hu.trans (min_le_right _ _)).trans_lt (by norm_num)
  have hη := (bnc0903_reference_interval (q := b0c N) hΛ hab hJ huIn huIn1
    (show εa ∈ Icc εa εb from ⟨le_rfl,hab⟩)).1
  obtain ⟨H,hH,hHη,approx⟩ := BnChainA.bnc09RpLoc_approxConeData_of_inputs
    (b0Par_c_pos N hn).le hΛ hab hJ huIn huIn1 hη le_rfl hKC
  refine ⟨H,hH,hHη,?_⟩
  intro ε hε χ φC rC ωC hχ hχnear hχfar hφC hrC hωC hωC0 hrC0 hK hrData hφData hRayC
    ρ hρ hρH hρmono hρlim
  have hH0 : H ≤ bncCornerEta0 (b0c N) Λ uIn εa εb := by linarith
  have jets := bn06_canonical_cone_jets hn hΛ hab hJ huIn huIn1 hV0 hε hH hH0
    hs hrData hφData hωC hωC0 (by
      simpa only [show (2:ℕ)=1+1 from rfl, iteratedDerivWithin_succ,
        iteratedDerivWithin_one,iteratedDerivWithin_zero] using hRayC)
  exact approx ε hε hχ hχnear hχfar hφC hrC hωC hωC0 hrC0 hK jets hRayC
    hρ hρH hρmono hρlim

/-- Graph node BNC09-Rp-LOC#uniform-bounds:
construct the actual approximant family and all uniform C3/C4 bounds, with
exact cutoff cone traces and C3/C4 cone-data convergence. The full canonical
compatibility is proved inside the root, without a named predecessor. -/
theorem bnc09RpLoc_uniformBounds_from_landed_solution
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
    εa ≤ εb → Icc εa εb ⊆ Ioo 0 (bncFamilyCutoff (eps1 uIn) ε₂ εStar P) → 0 ≤ KC →
    ∃ C : ℝ, 0 ≤ C ∧ ∃ H : ℝ, 0 < H ∧
      H ≤ bncCornerEta0 (b0c N) Λ uIn εa εb ∧ H ≤ 1/(8*(KC+1)) ∧
    ∃ η3 : ℝ, 0 < η3 ∧ η3 ≤ H ∧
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
  obtain ⟨U,Vstar,C_I,C_H,hU,hVstar,hCI,hCH,produce⟩ :=
    B0ChainANinth.b0Sol_source N hn Λ hΛ
  refine ⟨min U (1/2),Vstar,lt_min hU (by norm_num),hVstar,?_⟩
  intro uIn V0 hu huIn hV0 hVstar
  obtain ⟨ΩI,rI,φI,ΩV,rV,φV,h31,h41,Ω2,r,φ,hs⟩ :=
    produce uIn V0 (hu.trans (min_le_left _ _)) huIn hV0 hVstar
  refine ⟨Ω2,r,φ,hs,?_⟩
  intro KC εa εb ε₂ εStar P hab hJ hKC
  have huIn1 : |uIn| < 1 := (hu.trans (min_le_right _ _)).trans_lt (by norm_num)
  obtain ⟨C,hC,H,hH,hH0,hwidth,η3,hη3,hη3H,march⟩ :=
    bnc09RpLoc_approximation_marching_of_inputs (b0Par_c_pos N hn).le
      hΛ hab hJ huIn huIn1 hKC
  refine ⟨C,hC,H,hH,hH0,hwidth,η3,hη3,hη3H,?_⟩
  intro ε hε χ φC rC ωC hχ hχnear hχfar hφC hrC hωC hωC0 hrC0 hK hrData hφData hRayC
    ρ hρ hρH hρmono hρlim
  have jets := bn06_canonical_cone_jets hn hΛ hab hJ huIn huIn1 hV0 hε hH hH0
    hs hrData hφData hωC hωC0 (by
      simpa only [show (2:ℕ)=1+1 from rfl, iteratedDerivWithin_succ,
        iteratedDerivWithin_one,iteratedDerivWithin_zero] using hRayC)
  exact march ε hε hχ hχnear hχfar hφC hrC hωC hωC0 hrC0 hK jets hRayC
    hρ hρH hρmono hρlim

end CriticalCollapse.BnChainA
