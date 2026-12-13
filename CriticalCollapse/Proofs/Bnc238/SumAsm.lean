module

public import CriticalCollapse.Proofs.Bnc238.SumNorm

/-!
# BNC09-00#corrector: `‖R_h‖` and `‖Z_h‖` in the source sum norm (fix after)

 with `‖·‖` the sum norm
(`topTripleDistance · zeroTriple`):
`‖Z_h‖ ≤ 2(‖R_h‖ + C(M)‖A[G_h]‖_{C²})` and `‖R_h‖ ≤ C₃(M) C₂(M)² ‖F‖²_{C³} |h|`.
-/

@[expose] public section

namespace CriticalCollapse.Bnc238

open Set Loc4 Loc4b GtCt14 Abel SmallSet2.Unique

/-- The constant `C₃(M)` of the remainder bound in the source sum norm. -/
def sumRemConstant (M : ℝ) : ℝ := 3 * remOpConstant M

/-- `Φ₀(X) ∈ C³ × C² × C²(Δ_J)` for `X ∈ 𝔅(M)`. -/
theorem phi0_regular {Λ t₀ δ M : ℝ} {F : ℝ → ℝ} (hδ : 0 < δ) (hmd2 : M * δ ^ 2 ≤ 2)
    {X : Triple} (hX : X ∈ gtCt14Ball Λ t₀ δ F M) :
    ContDiffOn ℝ 3 (phi0 Λ t₀ δ X).1 (deltaJ t₀ δ) ∧
      ContDiffOn ℝ 2 (phi0 Λ t₀ δ X).2.1 (deltaJ t₀ δ) ∧
      ContDiffOn ℝ 2 (phi0 Λ t₀ δ X).2.2 (deltaJ t₀ δ) := by
  obtain ⟨s1, s2, s3⟩ := gtCt14_sources_regular hδ hmd2 hX
  have d1 : ContDiffOn ℝ 3 (sideD (radiusSource Λ X)) (deltaJ t₀ δ) := by
    exact_mod_cast (gtCtD1_kge1 t₀ hδ 1 (by exact_mod_cast s1)).1
  have d2 : ContDiffOn ℝ 2 (sideD (lapseSource Λ t₀ δ X)) (deltaJ t₀ δ) := by
    exact_mod_cast (gtCtD1_kge1 t₀ hδ 0 (by exact_mod_cast s2)).1
  exact ⟨contDiffOn_fst.add d1, d2, (SideS3.gtCtS0_epd_positiveWidth hδ s3).1⟩

/-- Graph node BNC09-00#corrector (R3 in the source sum norm): for `h ≠ 0` and
every `I₁ ⊆ I` with `I₁ + h ⊆ I`, on `Δ_{I₁}`:
`‖R_h‖ ≤ C₃(M) C₂(M)² ‖F‖²_{C³} |h|` with `C₃ = sumRemConstant M`, `C₂ = lipConstant M`. -/
theorem bnc0900Corrector_remainderBound_sum {Λ : ℝ} (hΛ : Λ < 0) {M t₀ δ : ℝ} (hδ : 0 < δ)
    (hδ14 : δ ≤ delta14 M) {F : ℝ → ℝ} (hF : ContDiffOn ℝ 3 F (Icc t₀ (t₀ + δ)))
    (hMF : 4 * (1 + |Λ| + fC2Norm t₀ δ F ^ 2) ≤ M) {X : Triple} (hX : X ∈ classUJ Λ F t₀ δ)
    {h t₁ δ₁ : ℝ} (hh : h ≠ 0) (hδ₁ : 0 < δ₁) (hsub : Icc t₁ (t₁ + δ₁) ⊆ Icc t₀ (t₀ + δ))
    (hsubh : ∀ x ∈ Icc t₁ (t₁ + δ₁), x + h ∈ Icc t₀ (t₀ + δ)) :
    topTripleDistance (deltaJ t₁ δ₁) (bnc0900Rh Λ t₁ δ₁ h X) zeroTriple ≤
      sumRemConstant M * lipConstant M ^ 2 * fC3Norm t₀ δ F ^ 2 * |h| := by
  obtain ⟨-, hδM₁, -, -, -, hM1, bXh, bX, -, -⟩ :=
    bnc0900_subtriangle_setup hΛ hδ hδ14 hF hMF hX hδ₁ hsub hsubh
  obtain ⟨h4, -, -, hmd2⟩ := ball_small_parameters hδ₁ hδM₁ hM1
  have hm : 0 ≤ M := by linarith
  have pXh := phi0_regular hδ₁ hmd2 bXh
  have pX := phi0_regular hδ₁ hmd2 bX
  obtain ⟨r1, w1, f1, -⟩ := id (classUJ_restrict hδ hX hδ₁ hsub)
  obtain ⟨rh, wh, fh, -⟩ := id (classUJ_tripleShift hδ hX hδ₁ hsub hsubh)
  have regDh : ContDiffOn ℝ 3 (bnc0900Dh h X).1 (deltaJ t₁ δ₁) ∧
      ContDiffOn ℝ 2 (bnc0900Dh h X).2.1 (deltaJ t₁ δ₁) ∧
      ContDiffOn ℝ 2 (bnc0900Dh h X).2.2 (deltaJ t₁ δ₁) :=
    ⟨(rh.sub r1).div_const h, (wh.sub w1).div_const h, (fh.sub f1).div_const h⟩
  have rL := linPhi0_regular (Λ := Λ) hδ₁ ⟨r1, w1, f1⟩ (gtCt14Ball_Rpos hδ₁ hmd2 bX) regDh
  have regR : ContDiffOn ℝ 3 (bnc0900Rh Λ t₁ δ₁ h X).1 (deltaJ t₁ δ₁) ∧
      ContDiffOn ℝ 2 (bnc0900Rh Λ t₁ δ₁ h X).2.1 (deltaJ t₁ δ₁) ∧
      ContDiffOn ℝ 2 (bnc0900Rh Λ t₁ δ₁ h X).2.2 (deltaJ t₁ δ₁) :=
    ⟨((pXh.1.sub pX.1).div_const h).sub rL.1, ((pXh.2.1.sub pX.2.1).div_const h).sub rL.2.1,
      ((pXh.2.2.sub pX.2.2).div_const h).sub rL.2.2⟩
  have B := bnc0900Corrector_remainderBound hΛ hδ hδ14 hF hMF hX hh hδ₁ hsub hsubh
  have hC3 : 0 ≤ remOpConstant M := by unfold remOpConstant; linarith [remJetConstant_nonneg M]
  have hb := sumNorm_le_three hδ₁ regR (by positivity) B
  unfold sumRemConstant
  linarith

/-- Graph node BNC09-00#corrector (the corrector estimate in the source sum
norm): under the hypotheses of the root (`δ ≤ δ₁₄′(M)`, `X = Σ(F)`, `Y ∈ 𝔅′`, `Ψ(Y) = Y`), for
every `I₁ ⊆ I` with `I₁ + h ⊆ I` and every bound `α` of `‖A[G_h]‖_{C²}` on `Δ_{I₁}`:
`‖Z_h‖ ≤ 2(‖R_h‖ + C(M) α)` with `C = sumOpConstant M`. -/
theorem bnc0900Corrector_ZhBound_sum {Λ : ℝ} (hΛ : Λ < 0) {M t₀ δ : ℝ} (hδ : 0 < δ)
    (hδ14' : δ ≤ delta14' M) {F : ℝ → ℝ} (hF : ContDiffOn ℝ 3 F (Icc t₀ (t₀ + δ)))
    (hMF : 4 * (1 + |Λ| + fC2Norm t₀ δ F ^ 2) ≤ M) {X Y : Triple} (hX : X ∈ classUJ Λ F t₀ δ)
    (hYB : Y ∈ bnc0900BPrime t₀ δ F)
    (hYfix : EqOn Y.1 (bnc0900Psi Λ t₀ δ F X Y).1 (deltaJ t₀ δ) ∧
      EqOn Y.2.1 (bnc0900Psi Λ t₀ δ F X Y).2.1 (deltaJ t₀ δ) ∧
      EqOn Y.2.2 (bnc0900Psi Λ t₀ δ F X Y).2.2 (deltaJ t₀ δ))
    {h t₁ δ₁ : ℝ} (hδ₁ : 0 < δ₁) (hsub : Icc t₁ (t₁ + δ₁) ⊆ Icc t₀ (t₀ + δ))
    (hsubh : ∀ x ∈ Icc t₁ (t₁ + δ₁), x + h ∈ Icc t₀ (t₀ + δ)) {α : ℝ} (hα0 : 0 ≤ α)
    (hAα : JetDist 2 (deltaJ t₁ δ₁) (centreA (bnc0900Gh t₀ δ F h)) (fun _ => 0) α) :
    topTripleDistance (deltaJ t₁ δ₁) (bnc0900Zh t₀ δ F h X Y) zeroTriple ≤
      2 * (topTripleDistance (deltaJ t₁ δ₁) (bnc0900Rh Λ t₁ δ₁ h X) zeroTriple +
        sumOpConstant M * α) := by
  set D := deltaJ t₁ δ₁ with hD
  have hm : 0 ≤ M := by nlinarith [abs_nonneg Λ, sq_nonneg (fC2Norm t₀ δ F)]
  obtain ⟨hδ14, hCδ, -⟩ := delta14'_spec hm hδ14'
  have hδ₁δ : δ₁ ≤ δ := by
    have h1 := hsub ⟨le_rfl, by linarith⟩
    have h2 := hsub ⟨by linarith, le_rfl⟩
    linarith [h1.1, h2.2]
  have hS0 : 0 ≤ sumOpConstant M := by
    unfold sumOpConstant; linarith [(linOpConstant_pos M hm).le]
  have hCδ₁ : sumOpConstant M * δ₁ ≤ 1 / 2 :=
    (mul_le_mul_of_nonneg_left hδ₁δ hS0).trans hCδ
  obtain ⟨hd14, hδM₁, -, hF1, -, hM1, -, bX, -, -⟩ :=
    bnc0900_subtriangle_setup hΛ hδ hδ14 hF hMF hX hδ₁ hsub hsubh
  obtain ⟨-, -, -, hmd2⟩ := ball_small_parameters hδ₁ hδM₁ hM1
  have hYreg := bPrime_regular hδ hF hYB
  have ZE := bnc0900Corrector_ZhEquation hΛ hδ hδ14 hF hMF hX hYreg hYfix hδ₁ hsub hsubh
  have ZV := bnc0900Corrector_Zh_classV hδ hF hX hYB hδ₁ hsub hsubh
  obtain ⟨hDsub, -⟩ := deltaJ_shift_subset hδ₁ hsub hsubh
  obtain ⟨r1, w1, f1, -⟩ := id (classUJ_restrict hδ hX hδ₁ hsub)
  obtain ⟨rh, wh, fh, -⟩ := id (classUJ_tripleShift hδ hX hδ₁ hsub hsubh)
  have hG := bnc0900Gh_contDiffOn hδ hF hsub hsubh
  have cA := (centreA_props hδ₁ hG).1
  have regZ : ContDiffOn ℝ 3 (bnc0900Zh t₀ δ F h X Y).1 D ∧
      ContDiffOn ℝ 2 (bnc0900Zh t₀ δ F h X Y).2.1 D ∧
      ContDiffOn ℝ 2 (bnc0900Zh t₀ δ F h X Y).2.2 D :=
    ⟨((rh.sub r1).div_const h).sub (hYreg.1.mono hDsub),
      ((wh.sub w1).div_const h).sub (hYreg.2.1.mono hDsub),
      (((fh.sub f1).div_const h).sub (hYreg.2.2.mono hDsub)).sub cA⟩
  have hRpos1 := gtCt14Ball_Rpos hδ₁ hmd2 bX
  have regW : ContDiffOn ℝ 3 (fun _ : ℝ × ℝ => (0 : ℝ)) D ∧
      ContDiffOn ℝ 2 (fun _ : ℝ × ℝ => (0 : ℝ)) D ∧
      ContDiffOn ℝ 2 (centreA (bnc0900Gh t₀ δ F h)) D := ⟨contDiffOn_const, contDiffOn_const, cA⟩
  have LWs := linPhi0_dataBound_sum (Λ := Λ) hδ₁ hδM₁ hF1 hM1 bX hα0 cA hAα
    (fun t ht => ((centreA_props hδ₁ hG).2.1 t ht).2)
  have rL := linPhi0_regular (Λ := Λ) hδ₁ ⟨r1, w1, f1⟩ hRpos1 regZ
  have rW := linPhi0_regular (Λ := Λ) (Z := (fun _ => 0, fun _ => 0,
    centreA (bnc0900Gh t₀ δ F h))) hδ₁ ⟨r1, w1, f1⟩ hRpos1 regW
  have regR : ContDiffOn ℝ 3 (bnc0900Rh Λ t₁ δ₁ h X).1 D ∧
      ContDiffOn ℝ 2 (bnc0900Rh Λ t₁ δ₁ h X).2.1 D ∧
      ContDiffOn ℝ 2 (bnc0900Rh Λ t₁ δ₁ h X).2.2 D := by
    refine ⟨((regZ.1.sub rL.1).sub rW.1).congr (fun p hp => ?_),
      ((regZ.2.1.sub rL.2.1).sub rW.2.1).congr (fun p hp => ?_),
      ((regZ.2.2.sub rL.2.2).sub rW.2.2).congr (fun p hp => ?_)⟩
    · have e := ZE.1 hp; simp only at e ⊢; linarith
    · have e := ZE.2.1 hp; simp only at e ⊢; linarith
    · have e := ZE.2.2 hp; simp only at e ⊢; linarith
  have add := sumNorm_add3_le hδ₁ rL regR rW ZE
  have LZs := linPhi0_contraction_sum (Λ := Λ) hδ₁ hδM₁ hF1 hM1 bX regZ ZV
  have hZ0 := topTripleDistance_zero_nonneg D (bnc0900Zh t₀ δ F h X Y)
  have half : sumOpConstant M * δ₁ * topTripleDistance D (bnc0900Zh t₀ δ F h X Y) zeroTriple ≤
      1 / 2 * topTripleDistance D (bnc0900Zh t₀ δ F h X Y) zeroTriple :=
    mul_le_mul_of_nonneg_right hCδ₁ hZ0
  linarith

/-- Graph node BNC09-00#corrector (step 3, with the remainder measured in the
source sum norm): for `X₁ ∈ 𝔅(M)` (datum `F₁`), `X₂ ∈ 𝔅(M)` (datum `F₂`) at max-jet
`C³ × C² × C²` distance `≤ ε`,
`‖Φ₀(X₁) − Φ₀(X₂) − DΦ₀_{X₂}(X₁ − X₂)‖ ≤ 3 C₃(M) ε²` (`‖·‖` the L.360 sum norm). -/
theorem bnc0900_quadraticRemainder_sum {Λ t₀ δ M ε : ℝ} {F₁ F₂ : ℝ → ℝ} {X₁ X₂ : Triple}
    (hδ : 0 < δ) (hδM : 4 * M * δ ≤ 1)
    (hF₁ : ContDiffOn ℝ 2 F₁ (Icc t₀ (t₀ + δ))) (hF₂ : ContDiffOn ℝ 2 F₂ (Icc t₀ (t₀ + δ)))
    (hM₁ : 4 * (1 + |Λ| + fC2Norm t₀ δ F₁ ^ 2) ≤ M) (hM₂ : 4 * (1 + |Λ| + fC2Norm t₀ δ F₂ ^ 2) ≤ M)
    (hX₁ : X₁ ∈ gtCt14Ball Λ t₀ δ F₁ M) (hX₂ : X₂ ∈ gtCt14Ball Λ t₀ δ F₂ M) (hε : 0 ≤ ε)
    (h : TripleDist (deltaJ t₀ δ) X₁ X₂ ε) :
    topTripleDistance (deltaJ t₀ δ)
      (fun p => (phi0 Λ t₀ δ X₁).1 p - (phi0 Λ t₀ δ X₂).1 p -
          (linPhi0 Λ t₀ δ X₂ (tripleDiff X₁ X₂)).1 p,
        fun p => (phi0 Λ t₀ δ X₁).2.1 p - (phi0 Λ t₀ δ X₂).2.1 p -
          (linPhi0 Λ t₀ δ X₂ (tripleDiff X₁ X₂)).2.1 p,
        fun p => (phi0 Λ t₀ δ X₁).2.2 p - (phi0 Λ t₀ δ X₂).2.2 p -
          (linPhi0 Λ t₀ δ X₂ (tripleDiff X₁ X₂)).2.2 p) zeroTriple ≤
      sumRemConstant M * ε ^ 2 := by
  obtain ⟨h4, -, -, hmd2⟩ := ball_small_parameters hδ hδM hM₁
  have Q := bnc0900_quadraticRemainder hδ hδM hF₁ hF₂ hM₁ hM₂ hX₁ hX₂ hε h
  have p1 := phi0_regular hδ hmd2 hX₁
  have p2 := phi0_regular hδ hmd2 hX₂
  obtain ⟨⟨cr₁, cw₁, cφ₁⟩, -, -⟩ := id hX₁
  obtain ⟨⟨cr₂, cw₂, cφ₂⟩, -, -⟩ := id hX₂
  have rL := linPhi0_regular (Λ := Λ) (Z := tripleDiff X₁ X₂) hδ ⟨cr₂, cw₂, cφ₂⟩
    (gtCt14Ball_Rpos hδ hmd2 hX₂) ⟨cr₁.sub cr₂, cw₁.sub cw₂, cφ₁.sub cφ₂⟩
  have hC3 : 0 ≤ remOpConstant M := by unfold remOpConstant; linarith [remJetConstant_nonneg M]
  have hb := sumNorm_le_three hδ ⟨(p1.1.sub p2.1).sub rL.1, (p1.2.1.sub p2.2.1).sub rL.2.1,
    (p1.2.2.sub p2.2.2).sub rL.2.2⟩ (by positivity) Q
  unfold sumRemConstant
  linarith

end CriticalCollapse.Bnc238
