module

public import CriticalCollapse.Proofs.Prio9.UniformCornerBounds

@[expose] public section
namespace CriticalCollapse.Prio9
open Set B03265 B05274 BnChainA Bnc04b Bnc04d GGGou2 CentreExt SmallSet2.Unique

/-- Graph node BN-07, general-reference top-order estimate. A fixed reference norm bound gives a uniform C3/C4
bound on a smaller quadrant, chosen before the cone data or solution.
No particular centre datum or order-five incompatibility is required.
This is an analytic helper for the general mixed-corner construction. -/
theorem bn07_uniformTopBounds {Λ η0 KC KL : ℝ}
    (hΛ : Λ < 0) (hη0 : 0 < η0) (hKC : 0 ≤ KC)
    (hKL : 0 ≤ KL) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ η2 : ℝ, 0 < η2 ∧
      η2 ≤ η0 ∧
    ∀ H : ℝ, 0 < H → H ≤ η2/2 → ∃ η3 : ℝ, 0 < η3 ∧ η3 ≤ H ∧
    ∀ (c : ℝ) (rS ωS φS : ℝ × ℝ → ℝ)
    (_hsS : IsDoubleNullSolution 3 Λ (centreTriangle (c-η0) (c+η0))
      (fun p => Real.exp (ωS p)) rS φS)
    (_hz : rS (c,c)=0)
    (_hu : partialU (centreTriangle (c-η0) (c+η0)) rS (c,c)=-(1/2:ℝ))
    (_hv : partialV (centreTriangle (c-η0) (c+η0)) rS (c,c)=(1/2:ℝ))
    (_n2 : Inv.fieldCkNorm 2 (centreTriangle (c-η0) (c+η0)) φS +
      Inv.fieldCkNorm 2 (centreTriangle (c-η0) (c+η0)) ωS ≤ KL)
    (_n3 : Inv.fieldCkNorm 3 (centreTriangle (c-η0) (c+η0)) φS +
      Inv.fieldCkNorm 3 (centreTriangle (c-η0) (c+η0)) ωS ≤ KL),
      ∀ Ω r φ : ℝ × ℝ → ℝ,
      IsDoubleNullSolution 3 Λ (bncQuadrant c H) Ω r φ →
      (∀ u ∈ Icc (c-H) c, ∀ w : List Bool, w.length ≤ 3 →
        wordPartial (bncQuadrant c H) w r (u,c)=wordPartial (centreTriangle (c-η0) (c+η0)) w rS (u,c) ∧
        wordPartial (bncQuadrant c H) w (fun p => Real.log (Ω p)) (u,c)=
          wordPartial (centreTriangle (c-η0) (c+η0)) w ωS (u,c) ∧
        wordPartial (bncQuadrant c H) w φ (u,c)=wordPartial (centreTriangle (c-η0) (c+η0)) w φS (u,c)) →
      ContDiffOn ℝ 3 (fun t => φ (c,c+t)) (Icc 0 H) →
      ContDiffOn ℝ 3 (fun t => Real.log (Ω (c,c+t))) (Icc 0 H) →
      ContDiffOn ℝ 4 (fun t => r (c,c+t)) (Icc 0 H) →
      YClass.ckNorm 3 H (fun t => φ (c,c+t))+
        YClass.ckNorm 3 H (fun t => Real.log (Ω (c,c+t)))+
        YClass.ckNorm 4 H (fun t => r (c,c+t)) ≤ KC+1 →
      Inv.fieldCkNorm 3 (bncQuadrant c η3) φ+
        Inv.fieldCkNorm 3 (bncQuadrant c η3) (fun p => Real.log (Ω p))+
        Inv.fieldCkNorm 4 (bncQuadrant c η3) r ≤ C := by
  obtain ⟨B,hB,η2,hη2,hη20,hLow⟩ := bn07_uniformCornerBounds hΛ hη0 hKC hKL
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
  intro c rS ωS φS hsS hz hu hv n2 n3 Ω r φ hs he hftr hwtr hrtr htr
  let S := centreTriangle (c-η0) (c+η0)
  have hs2 := GtMisc.gt19_solution_two hs
  have hlow := hLow c rS ωS φS hsS hz hu hv n2 H H hH.le hH.le (by linarith) Ω r φ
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
  have hr0 := hz
  have hU := hu
  have hV := hv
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
      have hωS : ContDiffOn ℝ 3 ωS S := by
        have hh := hsS.2.2.1.log (fun p _ => (Real.exp_pos (ωS p)).ne')
        have he : (fun p => Real.log (Real.exp (ωS p))) = ωS :=
          funext (fun _ => Real.log_exp _)
        rw [he] at hh
        exact hh
      have bnd {f : ℝ × ℝ → ℝ} (cf : ContDiffOn ℝ 3 f S) :
          |wordPartial S w f (u,c)| ≤ Inv.fieldCkNorm 3 S f :=
        bnc0903_word_le_ckNorm (LocPos.isCompact_centreTriangle _ _) hsS.2.1
          (fun p hp => mem_closure_interior_centreTriangle (by linarith) hp) cf w hw hpS
      have ht : |wordPartial S w φS (u,c)| ≤ KL ∧ |wordPartial S w ωS (u,c)| ≤ KL := by
        constructor
        · exact (bnd hsS.2.2.2.2.1).trans ((le_add_of_nonneg_right (Inv.fieldCkNorm_nonneg _ _ _)).trans n3)
        · exact (bnd hωS).trans ((le_add_of_nonneg_left (Inv.fieldCkNorm_nonneg _ _ _)).trans n3)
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

end CriticalCollapse.Prio9
