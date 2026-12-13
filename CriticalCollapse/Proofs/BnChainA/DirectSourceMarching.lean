module

public import CriticalCollapse.Proofs.BnChainA.CanonicalMarching
public import CriticalCollapse.Proofs.BnChainA.MarchingCertificate
public import CriticalCollapse.Proofs.Bnc293.ApproxCanonical

@[expose] public section
namespace CriticalCollapse.BnChainA
open Set Filter Topology YClass Bnc293 Bnc04b Bnc04d B03265 Gcc258 Loc4 CentreExt SmallSet2.Unique Goursat GtCore148

/-- Graph node BNC09-Rp-LOC#marching: complete
actual cutoff-family export, constructed directly from the canonical
approximation and finite GT-10 march. Every literal edge, constraint,
strip, overlap and termination clause is included. The sole remaining
named predecessor is the ENTIRE BN-06 conclusion, unchanged from the
audited source contract. This does not import the absent Prio13 module. -/
theorem bnc09RpLoc_complete_marching_of_inputs
    {KC Λ q uIn εa εb ε₂ εStar : ℝ} {P : ℝ → Prop}
    (hq : 0 ≤ q) (hΛ : Λ < 0) (hab : εa ≤ εb)
    (hJ : Icc εa εb ⊆ Ioo 0 (bncFamilyCutoff (Elem.eps1 uIn) ε₂ εStar P))
    (huIn : uIn < 0) (huIn1 : |uIn| < 1) (hKC : 0 ≤ KC) :
    ∃ C : ℝ, 0 < C ∧ ∃ η2 : ℝ, 0 < η2 ∧
      η2 ≤ bncCornerEta0 q Λ uIn εa εb ∧
    let H := η2/2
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
        let D := C+bncCornerKL2 q Λ εa+KC+1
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
  obtain ⟨C,hC,ηm,hηm,hηm0,march⟩ :=
    bnc09RpLoc_canonical_marching hq hΛ hab hJ huIn huIn1 hKC
  let η2 := min ηm (1/(4*(KC+1)))
  have hη2 : 0 < η2 := lt_min hηm (by positivity)
  have hη2m : η2 ≤ ηm := min_le_left _ _
  refine ⟨C,hC,η2,hη2,hη2m.trans hηm0,?_⟩
  intro H ε hε χ φC rC ωC hχ hχnear hχfar hφC hrC hωC hωC0 hrC0 hK
    hBn06 hRayC ρ hρ hρH hρmono hρlim c S φS rS φn rn ωn
  have hH : 0 < H := by dsimp [H]; positivity
  have hHm : H ≤ ηm/2 := by dsimp [H]; linarith
  have hH0 : H ≤ bncCornerEta0 q Λ uIn εa εb := by dsimp [H]; linarith
  have hwidth : H ≤ 1/(8*(KC+1)) := by
    have hh : η2 ≤ 1/(4*(KC+1)) := min_le_right _ _
    dsimp [H]
    calc
      η2/2 ≤ (1/(4*(KC+1)))/2 := div_le_div_of_nonneg_right hh (by norm_num)
      _ = 1/(8*(KC+1)) := by rw [div_div]; congr 1 <;> ring
  obtain ⟨regular,_,n₀,data⟩ := bnc09RpLoc_approxConeData_canonical_of_inputs
    hq hΛ hab hJ huIn huIn1 hε hH hH0 hKC hwidth
    hχ hχnear hχfar hφC hrC hωC hωC0 hrC0 hK hBn06 hRayC hρ hρH hρmono hρlim
  refine ⟨n₀,?_⟩
  intro n hn ρ' rC' ωC' φC'
  have hρ' : 0 < ρ' := hρ n
  have hρ'H : ρ' < H := by dsimp [ρ']; linarith [hρH n]
  obtain ⟨X,hX,hbase,hcone,hbound,hr⟩ := march H hH hHm ε hε ρ' hρ' hρ'H
    rC' ωC' φC' (regular n).2.1 (data n hn).1 (regular n).1
    (fun y hy => ⟨(data n hn).2.1 y hy |>.2.1,
      (data n hn).2.1 y hy |>.2.2,(data n hn).2.1 y hy |>.1⟩)
    (data n hn).2.2.1 (data n hn).2.2.2.1 (data n hn).2.2.2.2
  have hb : EqOn X (fun p => (toNullField S.1 p,toNullField S.2.1 p,toNullField S.2.2 p))
      (Icc (c-H) c ×ˢ Icc c (c+ρ')) := by
    intro p hp
    exact Prod.ext (hbase p hp).1 (Prod.ext (hbase p hp).2.1 (hbase p hp).2.2)
  have hKL : 0 ≤ bncCornerKL2 q Λ εa := by
    unfold bncCornerKL2 bncFamilyRadius
    positivity
  have cert := bnc09RpLoc_marching_certificate hρ' hρ'H
    (show 0 ≤ C+bncCornerKL2 q Λ εa+KC+1 by linarith)
    (show C ≤ C+bncCornerKL2 q Λ εa+KC+1 by linarith) hX hb hbound hr
  exact ⟨X,hX,hbase,hcone,hbound,hr,cert⟩

end CriticalCollapse.BnChainA
