module

public import CriticalCollapse.Proofs.Core239.Main

@[expose] public section
namespace CriticalCollapse.Rho260
open Set Filter Topology YClass Inv216 Ctr220 ReadyD179 GtCt14 Core239
open GAb1 Loc4 Abel GtCore148 CentreExt SmallSet2.Unique

/-- Graph node GT-CT-CORE: all eight source
thresholds have a positive minimum, independently of L and ψ. -/
theorem deltaStar_nonnegData_pos {Λ α Mhat : ℝ} (hα : 1 / 2 < α ∧ α < 1)
    (hMhat : 0 ≤ Mhat) : 0 < deltaStar Λ α Mhat := by
  have hK := ballRadius_ge_one hα.1 hMhat
  have hM := bigM2_ge_four Λ (ballRadius α Mhat)
  have hMp : 0 < bigM2 Λ (ballRadius α Mhat) := by linarith
  have hd14 := (delta14_properties hM (le_refl _)).1
  have hc := cA2_ge_four hα.1
  have hs := cSN2_pos (Λ := Λ) hα.2 hK (by linarith : 0 ≤ ballRadius α Mhat)
  have hk : 0 < kK Λ α Mhat := by linarith [kK_ge_four Λ α Mhat]
  have hl := lK_pos (Λ := Λ) hα hMhat
  have hsmall : 0 < smallL2 Λ (ballRadius α Mhat) := by
    unfold smallL2 bigL2
    positivity
  have hdH : 0 < deltaH2 Λ α (ballRadius α Mhat) := by
    unfold deltaH2
    positivity
  have hd3 : 0 < delta3 Λ α Mhat := by
    unfold delta3
    positivity
  have hdL : 0 < deltaL1 α (kK Λ α Mhat) := by
    unfold deltaL1
    positivity
  have hdX : 0 < GtMisc.deltaX1 (kK Λ α Mhat) (lK Λ α Mhat) (α - 1 / 2) := by
    unfold GtMisc.deltaX1
    positivity
  have hd4 := delta4_pos (Λ := Λ) (Mhat := Mhat) hα
  unfold deltaStar
  positivity

/-- Graph node GT-CT-CORE (proof L.68–101):
CORE-GEN, with the common positive threshold chosen before L, ψ and δ.
The clauses are A0, A-INV, A-CTR and A-FP in source order. Sigma is
defined on the source ball, so no nonexistent-solution default is used.
The unique fixed point is unique as a trace on its source interval. -/
theorem gtCtCore_nonnegData (Λ α : ℝ) (hΛ : Λ < 0) (hα : 1 / 2 < α ∧ α < 1)
    (Mhat : ℝ) (hMhat : 0 ≤ Mhat) :
    0 < deltaStar Λ α Mhat ∧
    ∀ (L : ℝ) (ψ : ℝ → ℝ) (δ : ℝ), 0 < L → L ≤ 1 →
      MemY α L ψ → yNorm α L ψ ≤ Mhat → 0 < δ → δ ≤ deltaStar Λ α Mhat →
      17 / 32 * δ ≤ L →
      let β := α - 1 / 2
      let K := Inv216.ballRadius α Mhat
      (traceBall β δ K (ψ 0)).Nonempty ∧
      ∃ Sigma : {F // F ∈ traceBall β δ K (ψ 0)} → Triple,
        let Θ := fun F => abelInverse δ (fun v =>
          ψ (centreConeRadius (Sigma F) v) - centreCorrection δ (Sigma F) v)
        (∀ F, Sigma F ∈ classUJ Λ F.1 0 δ ∧
          ContDiffOn ℝ 3 (centreConeRadius (Sigma F)) (Icc 0 δ) ∧
          centreConeRadius (Sigma F) 0 = 0 ∧
          (∀ v ∈ Icc 0 δ, 15 / 32 ≤ derivWithin (centreConeRadius (Sigma F)) (Icc 0 δ) v ∧
            derivWithin (centreConeRadius (Sigma F)) (Icc 0 δ) v ≤ 17 / 32) ∧
          (∀ v ∈ Icc 0 δ, |iteratedDerivWithin 2 (centreConeRadius (Sigma F)) (Icc 0 δ) v| ≤ 1 / 2) ∧
          (∀ v ∈ Icc 0 δ, |iteratedDerivWithin 3 (centreConeRadius (Sigma F)) (Icc 0 δ) v| ≤ bigM2 Λ K) ∧
          centreConeRadius (Sigma F) '' Icc 0 δ = Icc 0 (centreConeRadius (Sigma F) δ) ∧
          centreConeRadius (Sigma F) '' Icc 0 δ ⊆ Icc 0 (17 / 32 * δ) ∧
          Icc 0 (17 / 32 * δ) ⊆ Icc 0 L) ∧
        (∀ F, yNorm α δ (fun v => ψ (centreConeRadius (Sigma F) v)) ≤
            9 * Mhat + δ ^ (1 - β) * bigM2 Λ K * Mhat ∧
          yNorm α δ (centreCorrection δ (Sigma F)) ≤
            4 * Inv216.cSN2 Λ α K K * δ ^ (1 - β) ∧
          Θ F ∈ traceBall β δ K (ψ 0)) ∧
        (∀ F G, sourceC1HolderNorm β δ (fun v => Θ F v - Θ G v) ≤
            contractionFactor Λ α Mhat δ * sourceC1HolderNorm β δ (fun v => F.1 v - G.1 v) ∧
          contractionFactor Λ α Mhat δ * sourceC1HolderNorm β δ (fun v => F.1 v - G.1 v) ≤
            1 / 2 * sourceC1HolderNorm β δ (fun v => F.1 v - G.1 v)) ∧
        (∃ F, EqOn F.1 (Θ F) (Icc 0 δ) ∧
          (∀ v ∈ Icc 0 δ, (Sigma F).2.2 (v / 2, v / 2) = ψ (centreConeRadius (Sigma F) v)) ∧
          IsDoubleNullSolution 2 Λ (centreTriangle 0 δ)
            (fun q => Real.exp (toNullField (Sigma F).2.1 q))
            (toNullField (Sigma F).1) (toNullField (Sigma F).2.2) ∧
          (∀ p ∈ centreTriangle 0 δ,
            GT03.constraintU (centreTriangle 0 δ)
              (fun q => Real.exp (toNullField (Sigma F).2.1 q))
              (toNullField (Sigma F).1) (toNullField (Sigma F).2.2) p = 0 ∧
            GT03.constraintV (centreTriangle 0 δ)
              (fun q => Real.exp (toNullField (Sigma F).2.1 q))
              (toNullField (Sigma F).1) (toNullField (Sigma F).2.2) p = 0) ∧
          (∀ t ∈ Icc 0 δ, hawkingMass Λ (centreTriangle 0 δ)
            (fun q => Real.exp (toNullField (Sigma F).2.1 q)) (toNullField (Sigma F).1) (t, t) = 0) ∧
          (∀ p ∈ centreTriangle 0 δ, p.1 < p.2 → 0 < toNullField (Sigma F).1 p) ∧
          (∀ G, EqOn G.1 (Θ G) (Icc 0 δ) → EqOn G.1 F.1 (Icc 0 δ))) := by
  classical
  refine ⟨deltaStar_nonnegData_pos hα hMhat, ?_⟩
  intro L ψ δ hL hL1 hψ hψM hδ hδstar hδL
  dsimp only
  let B := {F // F ∈ traceBall (α - 1 / 2) δ (Inv216.ballRadius α Mhat) (ψ 0)}
  have hI := fun (F : B) => gtCtCore_invariance hΛ hα hL hL1 hψ hψM hδ hδstar hδL
    F.2.1 F.2.2.1 F.2.2.2
  let Sigma : B → Triple := fun F => Classical.choose (hI F).1
  have hSigma (F : B) : Sigma F ∈ classUJ Λ F.1 0 δ := Classical.choose_spec (hI F).1
  let Θ : B → ℝ → ℝ := fun F => abelInverse δ (fun v =>
    ψ (centreConeRadius (Sigma F) v) - centreCorrection δ (Sigma F) v)
  have hi := fun F => (hI F).2 (Sigma F) (hSigma F)
  have hmaps (F : B) : Θ F ∈ traceBall (α - 1 / 2) δ (Inv216.ballRadius α Mhat) (ψ 0) :=
    (hi F).2.2.2
  have hc (F G : B) :
      sourceC1HolderNorm (α - 1 / 2) δ (fun v => Θ F v - Θ G v) ≤
        contractionFactor Λ α Mhat δ * sourceC1HolderNorm (α - 1 / 2) δ (fun v => F.1 v - G.1 v) ∧
      contractionFactor Λ α Mhat δ * sourceC1HolderNorm (α - 1 / 2) δ (fun v => F.1 v - G.1 v) ≤
        1 / 2 * sourceC1HolderNorm (α - 1 / 2) δ (fun v => F.1 v - G.1 v) :=
    (gtCtCore_contraction hΛ hα hL hL1 hψ hψM hδ hδstar hδL
      F.2.1 F.2.2.1 F.2.2.2 G.2.1 G.2.2.1 G.2.2.2).2.2 (Sigma F) (hSigma F) (Sigma G) (hSigma G)
  have hne := gtCtCore_nonempty hα.1 hL hψ hψM (δ := δ)
  refine ⟨hne, Sigma, ?_, ?_, hc, ?_⟩
  · intro F
    obtain ⟨hC, h0, h1, h2, h3, hsub, hLsub⟩ := (hi F).1
    have hmono : StrictMonoOn (centreConeRadius (Sigma F)) (Icc 0 δ) :=
      strictMonoOn_of_hasDerivWithinAt_pos (convex_Icc 0 δ) hC.continuousOn
        (fun v hv => ((hC.differentiableOn (by norm_num)) v (interior_subset hv)).hasDerivWithinAt.mono
          interior_subset)
        (fun v hv => by linarith [(h1 v (interior_subset hv)).1])
    have himage : centreConeRadius (Sigma F) '' Icc 0 δ =
        Icc 0 (centreConeRadius (Sigma F) δ) := by
      simpa only [h0] using
        hC.continuousOn.image_Icc_of_monotoneOn hδ.le hmono.monotoneOn
    exact ⟨hSigma F, hC, h0, h1, h2, h3, himage, hsub, hLsub⟩
  · intro F
    exact ⟨(hi F).2.1.2, (hi F).2.2.1.2, hmaps F⟩
  · let T : B → B := fun F => ⟨Θ F, hmaps F⟩
    have hδ1 : δ ≤ 1 := hδstar.trans (min_le_left _ _)
    have hβ : 0 < α - 1 / 2 := by linarith [hα.1]
    have hβ1 : α - 1 / 2 ≤ 1 := by linarith [hα.2]
    have hK : 0 ≤ Inv216.ballRadius α Mhat :=
      zero_le_one.trans (Inv216.ballRadius_ge_one hα.1 hMhat)
    obtain ⟨F, hfix⟩ := traceBall_fixedPoint hδ hδ1 hβ hβ1 hK hne T
      (fun F G => (hc F G).1.trans (hc F G).2)
    have hres : ContDiffOn ℝ 1 (fun v =>
        ψ (centreConeRadius (Sigma F) v) - centreCorrection δ (Sigma F) v) (Icc 0 δ) :=
      ((hi F).2.1.1.1.sub (hi F).2.2.1.1.1).of_le (by norm_num)
    have hcone := (coneData_iff_fixedPoint hδ (hSigma F) hres).2 hfix
    have hRC := gtCt14_constraints hΛ hδ (hSigma F)
    simp only [zero_add] at hRC
    have hsol := classUJ_isDoubleNullSolution hΛ hδ (hSigma F)
    simp only [zero_add] at hsol
    refine ⟨F, hfix, hcone, hsol, hRC.1, hRC.2.1, hRC.2.2, ?_⟩
    intro G hGfix
    exact gtCtCore_fixedPoint_unique hΛ hα hL hL1 hψ hψM hδ hδstar hδL
      G.2 F.2 (hSigma G) (hSigma F) hGfix hfix

end CriticalCollapse.Rho260
