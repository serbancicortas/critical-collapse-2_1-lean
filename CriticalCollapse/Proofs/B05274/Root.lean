module

public import CriticalCollapse.Proofs.B05274.Apriori
public import CriticalCollapse.Proofs.B05274.ReferenceThird
public import CriticalCollapse.Proofs.B05274.Trace
public import CriticalCollapse.Proofs.B03265.CornerRoot

@[expose] public section
namespace CriticalCollapse.B05274
open Set B03265 Bnc04b Bnc04c Bnc04d GGGou2 Gcc258 Loc4 CentreExt SmallSet2.Unique

/-- Graph node BNC09-05: for the actual compact
family, choose the third-order bound before epsilon and the solution. For
any common starting quadrant of width H<=eta2/2, choose eta3<=H before
epsilon; every source C³ solution with the prescribed order-three E1
agreement and C³/C⁴ incoming data satisfies the three stated norm bounds.
All derivatives use the frozen within-domain operators. The width H is
chosen for the compact family, before any individual solution. -/
theorem bnc0905 {q Λ uIn εa εb ε₂ εStar KC : ℝ} {P : ℝ → Prop}
    (hq : 0 ≤ q) (hΛ : Λ < 0) (hab : εa ≤ εb)
    (hJ : Icc εa εb ⊆ Ioo 0 (bncFamilyCutoff (Elem.eps1 uIn) ε₂ εStar P))
    (huIn : uIn < 0) (huIn1 : |uIn| < 1) (hKC : 0 ≤ KC) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ η2 : ℝ, 0 < η2 ∧
      η2 ≤ bncCornerEta0 q Λ uIn εa εb ∧
    ∀ H : ℝ, 0 < H → H ≤ η2/2 → ∃ η3 : ℝ, 0 < η3 ∧ η3 ≤ H ∧
    ∀ ε ∈ Icc εa εb,
      let c := Elem.uEps ε
      let η0 := bncCornerEta0 q Λ uIn εa εb
      let S := centreTriangle (c-η0) (c+η0)
      let X := bncCornerSigma q Λ uIn εa εb ε
      ∀ Ω r φ : ℝ × ℝ → ℝ,
      IsDoubleNullSolution 3 Λ (bncQuadrant c H) Ω r φ →
      (∀ u ∈ Icc (c-H) c, ∀ w : List Bool, w.length ≤ 3 →
        wordPartial (bncQuadrant c H) w r (u,c)=wordPartial S w (toNullField X.1) (u,c) ∧
        wordPartial (bncQuadrant c H) w (fun p => Real.log (Ω p)) (u,c)=
          wordPartial S w (toNullField X.2.1) (u,c) ∧
        wordPartial (bncQuadrant c H) w φ (u,c)=wordPartial S w (toNullField X.2.2) (u,c)) →
      ContDiffOn ℝ 3 (fun t => φ (c,c+t)) (Icc 0 H) →
      ContDiffOn ℝ 3 (fun t => Real.log (Ω (c,c+t))) (Icc 0 H) →
      ContDiffOn ℝ 4 (fun t => r (c,c+t)) (Icc 0 H) →
      YClass.ckNorm 3 H (fun t => φ (c,c+t))+
        YClass.ckNorm 3 H (fun t => Real.log (Ω (c,c+t)))+
        YClass.ckNorm 4 H (fun t => r (c,c+t)) ≤ KC+1 →
      Inv.fieldCkNorm 3 (bncQuadrant c η3) φ+
        Inv.fieldCkNorm 3 (bncQuadrant c η3) (fun p => Real.log (Ω p))+
        Inv.fieldCkNorm 4 (bncQuadrant c η3) r ≤ C := by
  obtain ⟨B,hB,η2,hη2,hη20,_,hLow⟩ := B03265.bnc0903 hq hΛ hab hJ huIn huIn1 hKC
  let KL := bncKL3 (bncFamilyRadius q Λ εa) (bncA2 q εa) (bncA3 q εa)
  let E := B+(KC+1)+|KL|
  have hE : 0 ≤ E := by dsimp [E]; positivity
  have hBE : B ≤ E := by dsimp [E]; linarith [abs_nonneg KL]
  have hCE : KC+1 ≤ E := by dsimp [E]; linarith [abs_nonneg KL]
  have hKE : KL ≤ E := by dsimp [E]; linarith [le_abs_self KL]
  obtain ⟨C,hC,hApr⟩ := bnc0905_corner_apriori Λ B E hB.le hE
  refine ⟨C,hC,η2,hη2,hη20,?_⟩
  intro H hH hH2
  obtain ⟨η3,hη3,hη3H,hBound⟩ := hApr H hH
  refine ⟨η3,hη3,hη3H,?_⟩
  intro ε hε c η0 S X Ω r φ hs he hftr hwtr hrtr htr
  have hs2 := GtMisc.gt19_solution_two hs
  have hlow := hLow ε hε H H hH.le hH.le (by linarith) Ω r φ
    (by simpa only [cornerNullRectangle,bncQuadrant] using hs2)
    (by
      intro u hu w hw
      simpa only [cornerNullRectangle,bncQuadrant] using he u hu w (by omega))
    hftr hwtr hrtr htr
  change Inv.fieldCkNorm 2 (bncQuadrant c H) φ+
    Inv.fieldCkNorm 2 (bncQuadrant c H) (fun p => Real.log (Ω p))+
    Inv.fieldCkNorm 3 (bncQuadrant c H) r ≤ B ∧ _ at hlow
  have nr : Inv.fieldCkNorm 3 (bncQuadrant c H) r ≤ B := by
    linarith [hlow.1,Inv.fieldCkNorm_nonneg 2 (bncQuadrant c H) φ,
      Inv.fieldCkNorm_nonneg 2 (bncQuadrant c H) (fun p => Real.log (Ω p))]
  have nf : Inv.fieldCkNorm 2 (bncQuadrant c H) φ ≤ B := by
    linarith [hlow.1,Inv.fieldCkNorm_nonneg 3 (bncQuadrant c H) r,
      Inv.fieldCkNorm_nonneg 2 (bncQuadrant c H) (fun p => Real.log (Ω p))]
  have nw : Inv.fieldCkNorm 2 (bncQuadrant c H) (fun p => Real.log (Ω p)) ≤ B := by
    linarith [hlow.1,Inv.fieldCkNorm_nonneg 2 (bncQuadrant c H) φ,
      Inv.fieldCkNorm_nonneg 3 (bncQuadrant c H) r]
  have hh : c ∈ Icc (c-H) c := ⟨by linarith,le_rfl⟩
  obtain ⟨hS,_,_,hr0,hU,hV⟩ := bnc0903_reference_spec hq hΛ hab hJ huIn huIn1 hε
  have r0 : r (c,c)=0 := (he c hh [] (by decide)).1.trans hr0
  have ru : partialU (bncQuadrant c H) r (c,c)=-(1/2:ℝ) :=
    (he c hh [true] (by decide)).1.trans hU
  have rv : partialV (bncQuadrant c H) r (c,c)=(1/2:ℝ) :=
    (he c hh [false] (by decide)).1.trans hV
  have out : ∀ u ∈ Icc (c-H) c, ∀ w : List Bool, w.length ≤ 3 →
      |wordPartial (bncQuadrant c H) w φ (u,c)| ≤ E ∧
      |wordPartial (bncQuadrant c H) w (fun p => Real.log (Ω p)) (u,c)| ≤ E := by
    intro u hu w hw
    by_cases h2 : w.length ≤ 2
    · have hp : (u,c) ∈ bncQuadrant c H := ⟨hu,le_rfl,by linarith⟩
      have huD := (bnc0905_closed_calculus c hH).1
      have hclD := (bnc0905_closed_calculus c hH).2
      have hb {f : ℝ × ℝ → ℝ} (cf : ContDiffOn ℝ 2 f (bncQuadrant c H))
          (hn : Inv.fieldCkNorm 2 (bncQuadrant c H) f ≤ B) :
          |wordPartial (bncQuadrant c H) w f (u,c)| ≤ E :=
        ((bnc0903_word_le_ckNorm (bnc0904_closed_calculus c hH).2 huD hclD cf w h2 hp).trans hn).trans hBE
      exact ⟨hb (hs.2.2.2.2.1.of_le (by norm_num)) nf,
        hb (hs.2.2.1.of_le (by norm_num) |>.log (fun p hp => (hs.2.2.2.2.2.1 p hp).ne')) nw⟩
    · have hpS : (u,c) ∈ S := ⟨by linarith [hu.1],hu.2,by linarith⟩
      have ht := bnc0905_reference_third hq hΛ hab hJ huIn huIn1 hε w (by omega) (u,c) hpS
      rw [(he u hu w hw).2.2,(he u hu w hw).2.1]
      exact ⟨ht.1.trans hKE,ht.2.trans hKE⟩
  have cp := hs.2.2.2.2.1
  have cw := hs.2.2.1.log (fun p hp => (hs.2.2.2.2.2.1 p hp).ne')
  have ntf : YClass.ckNorm 3 H (fun t => φ (c,c+t)) ≤ E := by
    linarith [YClass.ckNorm_nonneg (k := 3) (ℓ := H) (f := fun t => Real.log (Ω (c,c+t))),
      YClass.ckNorm_nonneg (k := 4) (ℓ := H) (f := fun t => r (c,c+t))]
  have ntw : YClass.ckNorm 3 H (fun t => Real.log (Ω (c,c+t))) ≤ E := by
    linarith [YClass.ckNorm_nonneg (k := 3) (ℓ := H) (f := fun t => φ (c,c+t)),
      YClass.ckNorm_nonneg (k := 4) (ℓ := H) (f := fun t => r (c,c+t))]
  exact hBound η3 hη3 le_rfl c Ω r φ hs r0 ru rv nr nf nw
    (fun p hp => (hlow.2.2.2 p hp).2) out
    (fun v hv => ⟨bnc0905_incoming_third_bound hH cp hftr ntf v hv,
      bnc0905_incoming_third_bound hH cw hwtr ntw v hv⟩)

end CriticalCollapse.B05274
