module

public import CriticalCollapse.Proofs.Core239.VcEpsilon
public import CriticalCollapse.Proofs.Core239.VcImage
public import CriticalCollapse.Proofs.Core239.VcTop
public import CriticalCollapse.Proofs.Core239.PinnedC2
public import CriticalCollapse.Proofs.Core239.PinnedBanach
public import CriticalCollapse.Proofs.Core239.TaylorBounds
public import CriticalCollapse.Proofs.Core239.ModelSolution
public import CriticalCollapse.Proofs.Core239.ConeData

@[expose] public section
namespace CriticalCollapse.Core239
open Set YClass GAb1 GtCt14 Loc4 Abel GtCore148 ReadyD179 Inv216 Ctr220
open CentreExt SmallSet2.Unique Flat
open _root_.CriticalCollapse.Inv
open scoped ENNReal

/-- Graph node CTX-VC, existence at vertex zero:
the pinned continuation exists with the exact source constant scope,
attains the cone data, agrees on the entire old closed triangle, and
has the asserted finite Z₂ and scalar X-alpha regularity. This helper
does not assert the arbitrary-vertex or unrestricted uniqueness clauses. -/
theorem ctxVc_pinnedContinuation_zero {Λ α η L M : ℝ} {F ψ : ℝ → ℝ} {X : Triple}
    (hΛ : Λ < 0) (hα : 1 / 2 < α ∧ α < 1) (hη : 0 < η)
    (hF : MemC2Holder (α - 1 / 2) η F) (hX : X ∈ classUJ Λ F 0 η)
    (hψ : MemY α L ψ) (hψM : yNorm α L ψ ≤ M)
    (hcone : ∀ v ∈ Icc 0 η, X.2.2 (v / 2, v / 2) = ψ (centreConeRadius X v))
    (hgap : centreConeRadius X η < L)
    (hsmall : η ≤ vcEtaBar Λ α (kappa2 0 η F + 1)) :
    ∃ (ε : ℝ) (G : ℝ → ℝ) (Y : Triple), 0 < ε ∧
      ε = vcEpsilon Λ α (kappa2 0 η F)
        (holderSemi (α - 1 / 2) η (iteratedDerivWithin 2 F (Icc 0 η)))
        M (L - centreConeRadius X η) hα (le_max_left _ _) (sub_pos.mpr hgap) ∧
      MemC2Holder (α - 1 / 2) (η + ε) G ∧ EqOn G F (Icc 0 η) ∧
      ckNorm 2 (η + ε) G ≤ kappa2 0 η F + 1 ∧
      Y ∈ classUJ Λ G 0 (η + ε) ∧
      (EqOn Y.1 X.1 (deltaJ 0 η) ∧ EqOn Y.2.1 X.2.1 (deltaJ 0 η) ∧
        EqOn Y.2.2 X.2.2 (deltaJ 0 η)) ∧
      (∀ v ∈ Icc 0 (η + ε), Y.2.2 (v / 2, v / 2) = ψ (centreConeRadius Y v)) ∧
      IsDoubleNullSolution 2 Λ (centreTriangle 0 (η + ε))
        (fun q => Real.exp (toNullField Y.2.1 q)) (toNullField Y.1) (toNullField Y.2.2) ∧
      zTwo α (deltaJ 0 (η + ε)) Y < ⊤ ∧
      ContDiffOn ℝ 2 Y.2.2 (deltaJ 0 (η + ε)) ∧
      BddAbove (fieldCkSet 2 (deltaJ 0 (η + ε)) Y.2.2) ∧
      BddAbove (fieldHolderSet 2 (α - 1 / 2) (deltaJ 0 (η + ε)) Y.2.2) ∧
      BddAbove (fieldWeightedSet 2 α (deltaJ 0 (η + ε)) Y.2.2) := by
  classical
  let K₂ := kappa2 0 η F
  let K := K₂ + 1
  let H := holderSemi (α - 1 / 2) η (iteratedDerivWithin 2 F (Icc 0 η))
  let R := vcRadius Λ α K₂ H M
  have hK₂ : 1 ≤ K₂ := le_max_left _ _
  have hK : 1 ≤ K := by dsimp [K]; linarith
  have hH : 0 ≤ H := norm_two_nonneg_holder
  have hM : 0 ≤ M := yNorm_nonneg.trans hψM
  have hpos := vc_constants_pos (Λ := Λ) hα hK
  have hc0pos := hpos.2.2.2.1
  have hc1pos := hpos.2.2.2.2.1
  have hcxpos := hpos.2.2.1
  have hkpos := hpos.1
  have hR0 : 0 ≤ R := by
    dsimp [R, vcRadius]
    have hA : 0 < cA2 α := by linarith [cA2_ge_four hα.1]
    have hMK := bigM2_ge_four Λ K
    positivity
  have hHR : H ≤ R := by
    dsimp [R, vcRadius]
    have hA : 0 ≤ cA2 α := by linarith [cA2_ge_four hα.1]
    have hMK := bigM2_ge_four Λ K
    have hbase : 0 ≤ 2 * cA2 α * ((9 + bigM2 Λ K) * M + 4 * vcC0 Λ α K) := by positivity
    linarith
  let ε := vcEpsilon Λ α K₂ H M (L - centreConeRadius X η) hα hK₂ (sub_pos.mpr hgap)
  obtain ⟨hε, hεbar, hRε, hData, hεgap, hmove⟩ :=
    ctxVc_epsilonProperties Λ α K₂ H M (L - centreConeRadius X η) hα hK₂ (sub_pos.mpr hgap)
  change 0 < ε at hε
  change ε ≤ vcEtaBar Λ α K at hεbar
  change R * ε ^ (α - 1 / 2) ≤ 1 / 2 at hRε
  change vcDatumFactor Λ α K₂ M * ε ^ (α - 1 / 2) ≤ 1 / 4 at hData
  change ε < L - centreConeRadius X η at hεgap
  change ε * (K₂ + 1) ≤ 1 / 8 at hmove
  let δ := η + ε
  have hδ : 0 < δ := by dsimp [δ]; linarith
  have hηδ : η ≤ δ := by dsimp [δ]; linarith
  have hδε : δ ≤ η + ε := le_rfl
  have hδbar : δ ≤ 2 * vcEtaBar Λ α K := by dsimp [δ]; linarith
  obtain ⟨hw, hH2, hTopSmall, hTraceSmall⟩ := ctxVc_widthBounds hα hK hδ.le hδbar
  have hδ1 : δ ≤ 1 := hw.trans (min_le_left _ _)
  have hδ14 : δ ≤ delta14 (bigM2 Λ K) := hw.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hδM : δ ≤ 1 / bigM2 Λ K := hw.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hδL1 : δ ≤ deltaL1 α (vcK Λ K) := hw.trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))
  have hF' : ContDiffOn ℝ 2 F (Icc 0 (0 + η)) := by simpa only [zero_add] using hF.1
  have hFK : ckNorm 2 η F ≤ K₂ := by
    apply ckNorm_le (by linarith : 0 ≤ K₂)
    intro j hj x hx
    have hh := abs_iteratedDerivWithin_le_fC2Norm hη hF' hj (by simpa only [zero_add] using hx)
    simp only [zero_add] at hh
    exact hh.trans (le_max_right _ _)
  let B := {G // G ∈ pinnedBall (α - 1 / 2) η δ K R F}
  have hne : (pinnedBall (α - 1 / 2) η δ K R F).Nonempty :=
    ⟨taylorExtension η F, ctxVc_taylor_mem hη hηδ hδε (by linarith [hα.1]) hK₂ hε.le hmove hF hFK hHR⟩
  have hex (G : B) : ∃ Y : Triple, Y ∈ classUJ Λ G.1 0 δ := by
    apply Vc218.ctxVc_sigmaExists hΛ hη hηδ
      (by simpa only [zero_add] using G.2.1.1)
      ((fC2Norm_le_ckNorm G.2.1.1).trans G.2.2.2.1) hδ14
  let S : B → Triple := fun G => Classical.choose (hex G)
  have hS (G : B) : S G ∈ classUJ Λ G.1 0 δ := Classical.choose_spec (hex G)
  let Θ : B → ℝ → ℝ := fun G => abelInverse δ (fun v =>
    ψ (centreConeRadius (S G) v) - centreCorrection δ (S G) v)
  have himage (G : B) : MapsTo (centreConeRadius (S G)) (Icc 0 δ) (Icc 0 L) :=
    ctxVc_coneImage hΛ hα hη hηδ hδε hF.1 hX G.2.1.1 G.2.2.1 G.2.2.2.1
      hδ1 hδ14 hδM hδL1 (hS G) (by linarith)
  have hcaus (G : B) := C3xCont212.ctxVc_causality hΛ hη hηδ hF'
    (by simpa only [zero_add] using G.2.2.1) hδ14 hX (hS G)
    (by simpa only [C3xCont212.coneRadius, centreConeRadius, zero_add, sub_zero] using hcone)
  have hpin (G : B) : EqOn (Θ G) F (Icc 0 η) := by
    intro v hv
    have hh := (hcaus G).2.2.2 (by simpa only [zero_add] using hv)
    dsimp only [Θ]
    simpa only [_root_.CriticalCollapse.Flat.flatConeInverse, C3xCont212.coneRadius,
      C3xCont212.coneCorrection, centreConeRadius, centreCorrection, zero_add, sub_zero] using! hh
  have htop (G : B) := ctxVc_topEstimate hΛ hα hK hψ hψM hδ hδ1 hδ14 hδM hδL1 hH2
    G.2.1 G.2.2.2.1 G.2.2.2.2 (hS G) (himage G)
  have hΘR (G : B) : holderSemi (α - 1 / 2) δ (iteratedDerivWithin 2 (Θ G) (Icc 0 δ)) ≤ R := by
    have he : 0 ≤ δ ^ (1 - (α - 1 / 2)) := Real.rpow_nonneg hδ.le _
    have he1 : δ ^ (1 - (α - 1 / 2)) ≤ 1 := Real.rpow_le_one hδ.le hδ1 (by linarith [hα.2])
    have hraw := (htop G).2
    rw [ctxVc_traceConstant] at hraw
    have hRdef : R = 2 * cA2 α * ((9 + bigM2 Λ K) * M + 4 * vcC0 Λ α K) + H := rfl
    apply ctxVc_absorbTop (by linarith [cA2_ge_four hα.1])
      (by linarith [bigM2_ge_four Λ K]) hM hpos.2.2.2.1.le hpos.2.2.2.2.1.le hH he he1 hRdef hTopSmall
    convert hraw using 1
    ring
  have hmaps (G : B) : Θ G ∈ pinnedBall (α - 1 / 2) η δ K R F := by
    exact ⟨(htop G).1, hpin G,
      ctxVc_pinnedC2 hη hηδ hδε (by linarith [hα.1]) hK₂ hmove hF.1 hFK
        (htop G).1 (hpin G) (hΘR G) hRε, hΘR G⟩
  let T : B → B := fun G => ⟨Θ G, hmaps G⟩
  have hctr (G₁ G₂ : B) : GAb1.sourceC1HolderNorm (α - 1 / 2) δ
      (fun v => (T G₁).1 v - (T G₂).1 v) ≤
      1 / 2 * GAb1.sourceC1HolderNorm (α - 1 / 2) δ (fun v => G₁.1 v - G₂.1 v) := by
    have hp : EqOn G₁.1 G₂.1 (Icc 0 η) := fun x hx => (G₁.2.2.1 hx).trans (G₂.2.2.1 hx).symm
    have hc := ctxVc_contractionEstimate hΛ hα hK hψ hψM hη hηδ hδε hw
      G₁.2.1.1 G₁.2.2.2.1 G₂.2.1.1 G₂.2.2.2.1 hp (hS G₁) (hS G₂) (himage G₁) (himage G₂)
    have hA0 : 0 ≤ ctxAb1CA α := (ctxAb1_constants_nonneg hα).2.2.le
    have hlinear : ctxAb1CA α * (1344 * M * vcK Λ K ^ 4 * δ * ε ^ (α - 1 / 2)) ≤ 1 / 4 := by
      have hcoef : 0 ≤ ctxAb1CA α * 1344 * M * vcK Λ K ^ 4 * ε ^ (α - 1 / 2) := by positivity
      have hh := mul_le_mul_of_nonneg_left hδbar hcoef
      dsimp only [vcDatumFactor] at hData
      nlinarith [hData]
    have hfac : ctxAb1CA α * (1344 * M * vcK Λ K ^ 4 * δ * ε ^ (α - 1 / 2) +
        2 * vcCX Λ α K * δ ^ (1 - (α - 1 / 2))) ≤ 1 / 2 := by nlinarith
    exact hc.trans (mul_le_mul_of_nonneg_right hfac sourceC1HolderNorm_nonneg)
  obtain ⟨G, hfix⟩ := pinnedBall_fixedPoint hδ hδ1 (by linarith [hα.1])
    (by linarith [hα.2]) (by linarith : 0 ≤ K) hR0 hη.le hηδ hne T hctr
  have hG3 := ctxVc_centreFacts hΛ hα hδ hδ1 hδ14 hδM hK hδL1 G.2.1.1 G.2.2.2.1 (hS G)
  have hres : ContDiffOn ℝ 1 (fun v => ψ (centreConeRadius (S G) v) - centreCorrection δ (S G) v)
      (Icc 0 δ) :=
    ((hψ.1.comp (hG3.2.2.2.1.of_le (by norm_num)) (himage G)).sub
      (gtCtFp_correction_regular hδ (hS G))).of_le (by norm_num)
  have hconeG := (coneData_iff_fixedPoint hδ (hS G) hres).2 hfix
  have hFH : ZClass.holderSemi1 (α - 1 / 2) (Icc 0 (0 + δ))
      (iteratedDerivWithin 2 G.1 (Icc 0 (0 + δ))) < ⊤ := by
    simpa only [zero_add] using holderSemi1_lt_top G.2.1.2
  have hfnorm : fC2Norm 0 δ G.1 ≤ K := (fC2Norm_le_ckNorm G.2.1.1).trans G.2.2.2.1
  have heta : etaJ 0 δ α 2 G.1 ≤ R := (etaJ_le_holderSemi G.2.1.2).trans G.2.2.2.2
  have hGc : ContDiffOn ℝ 2 G.1 (Icc 0 (0 + δ)) := by simpa only [zero_add] using G.2.1.1
  have hz := C3xH2_198.c3xH2_solutionBound hΛ hα.1 hα.2 hδ hGc hFH hK hfnorm heta hH2 (hS G)
  have hclasses := C3xH2_198.c3xH2_classes hΛ hα.1 hα.2 hδ hGc hFH hK hfnorm heta hH2 (hS G)
  have hsol := classUJ_isDoubleNullSolution hΛ hδ (hS G)
  simp only [zero_add] at hsol
  exact ⟨ε, G.1, S G, hε, rfl, G.2.1, G.2.2.1, G.2.2.2.1, hS G, (hcaus G).2.2.1,
    hconeG, hsol, hz.trans_lt ENNReal.ofReal_lt_top, hclasses.2.2⟩

end CriticalCollapse.Core239
