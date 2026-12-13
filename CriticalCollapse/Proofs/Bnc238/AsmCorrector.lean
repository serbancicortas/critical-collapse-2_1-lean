module

public import CriticalCollapse.Proofs.Bnc238.AsmRemainder

/-!
# BNC09-00#corrector: `‖Z_h‖ ≤ 2(‖R_h‖ + C(M)‖G_h‖_{C²})` and `‖D_h − Y‖`
-/

@[expose] public section

namespace CriticalCollapse.Bnc238

open Set Filter Loc4 Loc4b GtCt14 Abel SmallSet2.Unique

/-- The regularity of `Y ∈ 𝔅′`. -/
theorem bPrime_regular {t₀ δ : ℝ} (hδ : 0 < δ) {F : ℝ → ℝ}
    (hF : ContDiffOn ℝ 3 F (Icc t₀ (t₀ + δ))) {Y : Triple} (hY : Y ∈ bnc0900BPrime t₀ δ F) :
    ContDiffOn ℝ 3 Y.1 (deltaJ t₀ δ) ∧ ContDiffOn ℝ 2 Y.2.1 (deltaJ t₀ δ) ∧
      ContDiffOn ℝ 2 Y.2.2 (deltaJ t₀ δ) := by
  have huI : UniqueDiffOn ℝ (Icc t₀ (t₀ + δ)) := uniqueDiffOn_Icc (by linarith)
  have hF' : ContDiffOn ℝ 2 (derivWithin F (Icc t₀ (t₀ + δ))) (Icc t₀ (t₀ + δ)) :=
    hF.derivWithin huI (by norm_num)
  obtain ⟨⟨h1, h2, h3⟩, -⟩ := hY
  exact ⟨h1, h2, (h3.add (centreA_props hδ hF').1).congr (fun p _ => (sub_add_cancel _ _).symm)⟩

/-- Graph node BNC09-00#corrector (the corrector estimate): let `Λ < 0`,
`0 < δ ≤ δ₁₄′(M)` with `4(1+|Λ|+‖F‖²_{C²}) ≤ M`, `F ∈ C³(I)`, `X = Σ(F)` (`classUJ Λ F t₀ δ`),
`Y ∈ 𝔅′` with `Ψ(Y) = Y`. For every `I₁ ⊆ I` with `I₁ + h ⊆ I` and every bound `r` of `‖R_h‖`
on `Δ_{I₁}` and every bound `α` of `‖A[G_h]‖_{C²}`: `‖Z_h‖ ≤ 2(r + C(M) α)`, with
`C(M) = C₁′(M)`; by FL-A `α = ‖G_h‖_{C²(I₁)}` is admissible. -/
theorem bnc0900Corrector_ZhBound {Λ : ℝ} (hΛ : Λ < 0) {M t₀ δ : ℝ} (hδ : 0 < δ)
    (hδ14' : δ ≤ delta14' M) {F : ℝ → ℝ} (hF : ContDiffOn ℝ 3 F (Icc t₀ (t₀ + δ)))
    (hMF : 4 * (1 + |Λ| + fC2Norm t₀ δ F ^ 2) ≤ M) {X Y : Triple} (hX : X ∈ classUJ Λ F t₀ δ)
    (hYB : Y ∈ bnc0900BPrime t₀ δ F)
    (hYfix : EqOn Y.1 (bnc0900Psi Λ t₀ δ F X Y).1 (deltaJ t₀ δ) ∧
      EqOn Y.2.1 (bnc0900Psi Λ t₀ δ F X Y).2.1 (deltaJ t₀ δ) ∧
      EqOn Y.2.2 (bnc0900Psi Λ t₀ δ F X Y).2.2 (deltaJ t₀ δ))
    {h t₁ δ₁ : ℝ} (hδ₁ : 0 < δ₁) (hsub : Icc t₁ (t₁ + δ₁) ⊆ Icc t₀ (t₀ + δ))
    (hsubh : ∀ x ∈ Icc t₁ (t₁ + δ₁), x + h ∈ Icc t₀ (t₀ + δ)) {r : ℝ} (hr0 : 0 ≤ r)
    (hR : TripleDist (deltaJ t₁ δ₁) (bnc0900Rh Λ t₁ δ₁ h X) zeroTriple r) {α : ℝ} (hα0 : 0 ≤ α)
    (hAα : JetDist 2 (deltaJ t₁ δ₁) (centreA (bnc0900Gh t₀ δ F h)) (fun _ => 0) α) :
    TripleDist (deltaJ t₁ δ₁) (bnc0900Zh t₀ δ F h X Y) zeroTriple
      (2 * (r + linOpConstant M * α)) := by
  set D := deltaJ t₁ δ₁ with hD
  have hu : UniqueDiffOn ℝ D := uniqueDiffOn_deltaJ t₁ hδ₁
  have hm : 0 ≤ M := by nlinarith [abs_nonneg Λ, sq_nonneg (fC2Norm t₀ δ F)]
  obtain ⟨hδ14, -, hCδ⟩ := delta14'_spec hm hδ14'
  have hδ₁δ : δ₁ ≤ δ := by
    have h1 := hsub ⟨le_rfl, by linarith⟩
    have h2 := hsub ⟨by linarith, le_rfl⟩
    linarith [h1.1, h2.2]
  have hC0 : 0 ≤ linOpConstant M := (linOpConstant_pos M hm).le
  have hCδ₁ : linOpConstant M * δ₁ ≤ 1 / 2 :=
    (mul_le_mul_of_nonneg_left hδ₁δ hC0).trans hCδ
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
  have regX : ContDiffOn ℝ 3 X.1 D ∧ ContDiffOn ℝ 2 X.2.1 D ∧ ContDiffOn ℝ 2 X.2.2 D :=
    ⟨r1, w1, f1⟩
  have hRpos1 := gtCt14Ball_Rpos hδ₁ hmd2 bX
  have regW : ContDiffOn ℝ 3 (fun _ : ℝ × ℝ => (0 : ℝ)) D ∧
      ContDiffOn ℝ 2 (fun _ : ℝ × ℝ => (0 : ℝ)) D ∧
      ContDiffOn ℝ 2 (centreA (bnc0900Gh t₀ δ F h)) D := ⟨contDiffOn_const, contDiffOn_const, cA⟩
  have LW := linPhi0_dataBound (Λ := Λ) hδ₁ hδM₁ hF1 hM1 bX hα0 cA hAα
    (fun t ht => ((centreA_props hδ₁ hG).2.1 t ht).2)
  have rL := linPhi0_regular (Λ := Λ) hδ₁ regX hRpos1 regZ
  have rW := linPhi0_regular (Λ := Λ) (Z := (fun _ => 0, fun _ => 0,
    centreA (bnc0900Gh t₀ δ F h))) hδ₁ regX hRpos1 regW
  set Z := bnc0900Zh t₀ δ F h X Y with hZ
  set LZ := linPhi0 Λ t₁ δ₁ X Z with hLZ
  set LW' := linPhi0 Λ t₁ δ₁ X (fun _ => 0, fun _ => 0, centreA (bnc0900Gh t₀ δ F h)) with hLW
  set R := bnc0900Rh Λ t₁ δ₁ h X with hRdef
  have hRd : TripleDist D (fun p => Z.1 p - LZ.1 p - LW'.1 p, fun p => Z.2.1 p - LZ.2.1 p -
      LW'.2.1 p, fun p => Z.2.2 p - LZ.2.2 p - LW'.2.2 p) zeroTriple r := by
    refine ⟨hR.1.congr (fun p hp => ?_) (fun _ _ => rfl), hR.2.1.congr (fun p hp => ?_)
      (fun _ _ => rfl), hR.2.2.congr (fun p hp => ?_) (fun _ _ => rfl)⟩
    · have e := ZE.1 hp; simp only at e ⊢; linarith
    · have e := ZE.2.1 hp; simp only at e ⊢; linarith
    · have e := ZE.2.2 hp; simp only at e ⊢; linarith
  have step : ∀ z, 0 ≤ z → TripleDist D Z zeroTriple z →
      TripleDist D Z zeroTriple (z / 2 + (r + linOpConstant M * α)) := by
    intro z hz hZz
    have LZb := linPhi0_contraction (Λ := Λ) hδ₁ hδM₁ hF1 hM1 bX hz regZ ZV hZz
    have hb : r + linOpConstant M * δ₁ * z + linOpConstant M * α ≤ z / 2 + (r + linOpConstant M * α) := by
      nlinarith
    refine ⟨?_, ?_, ?_⟩
    · have a := jb_add hu ((regZ.1.sub rL.1).sub rW.1) rL.1 hRd.1 LZb.1
      have b := jb_add hu (((regZ.1.sub rL.1).sub rW.1).add rL.1) rW.1 a LW.1
      exact (b.congr (fun p _ => by ring) (fun _ _ => rfl)).mono hb
    · have a := jb_add hu ((regZ.2.1.sub rL.2.1).sub rW.2.1) rL.2.1 hRd.2.1 LZb.2.1
      have b := jb_add hu (((regZ.2.1.sub rL.2.1).sub rW.2.1).add rL.2.1) rW.2.1 a LW.2.1
      exact (b.congr (fun p _ => by ring) (fun _ _ => rfl)).mono hb
    · have a := jb_add hu ((regZ.2.2.sub rL.2.2).sub rW.2.2) rL.2.2 hRd.2.2 LZb.2.2
      have b := jb_add hu (((regZ.2.2.sub rL.2.2).sub rW.2.2).add rL.2.2) rW.2.2 a LW.2.2
      exact (b.congr (fun p _ => by ring) (fun _ _ => rfl)).mono hb
  obtain ⟨z₀, hz₀, h₀⟩ := exists_tripleDist_zero hδ₁ regZ
  exact tripleDist_absorb hz₀ h₀ step (by positivity)

/-- Graph node BNC09-00#corrector: under the hypotheses of
`bnc0900Corrector_ZhBound`, `‖D_h − Y‖ ≤ 2(r + C(M)‖G_h‖_{C²}) + ‖G_h‖_{C²}` on `Δ_{I₁}`
(using `‖A[G_h]‖_{C²} ≤ ‖G_h‖_{C²}`, FL-A). -/
theorem bnc0900Corrector_DhBound {Λ : ℝ} (hΛ : Λ < 0) {M t₀ δ : ℝ} (hδ : 0 < δ)
    (hδ14' : δ ≤ delta14' M) {F : ℝ → ℝ} (hF : ContDiffOn ℝ 3 F (Icc t₀ (t₀ + δ)))
    (hMF : 4 * (1 + |Λ| + fC2Norm t₀ δ F ^ 2) ≤ M) {X Y : Triple} (hX : X ∈ classUJ Λ F t₀ δ)
    (hYB : Y ∈ bnc0900BPrime t₀ δ F)
    (hYfix : EqOn Y.1 (bnc0900Psi Λ t₀ δ F X Y).1 (deltaJ t₀ δ) ∧
      EqOn Y.2.1 (bnc0900Psi Λ t₀ δ F X Y).2.1 (deltaJ t₀ δ) ∧
      EqOn Y.2.2 (bnc0900Psi Λ t₀ δ F X Y).2.2 (deltaJ t₀ δ))
    {h t₁ δ₁ : ℝ} (hδ₁ : 0 < δ₁) (hsub : Icc t₁ (t₁ + δ₁) ⊆ Icc t₀ (t₀ + δ))
    (hsubh : ∀ x ∈ Icc t₁ (t₁ + δ₁), x + h ∈ Icc t₀ (t₀ + δ)) {r : ℝ} (hr0 : 0 ≤ r)
    (hR : TripleDist (deltaJ t₁ δ₁) (bnc0900Rh Λ t₁ δ₁ h X) zeroTriple r) :
    TripleDist (deltaJ t₁ δ₁) (bnc0900Dh h X) Y
      (2 * (r + linOpConstant M * fC2Norm t₁ δ₁ (bnc0900Gh t₀ δ F h)) +
        fC2Norm t₁ δ₁ (bnc0900Gh t₀ δ F h)) := by
  set D := deltaJ t₁ δ₁ with hD
  have hu : UniqueDiffOn ℝ D := uniqueDiffOn_deltaJ t₁ hδ₁
  have hG0 := bnc0900Gh_contDiffOn hδ hF hsub hsubh
  have hZ := bnc0900Corrector_ZhBound hΛ hδ hδ14' hF hMF hX hYB hYfix hδ₁ hsub hsubh hr0 hR
    (fC2Norm_nonneg _ _ _) (LocBnc149.bnc09Corrector_averageC2Bound hδ₁ hG0)
  have hYreg := bPrime_regular hδ hF hYB
  obtain ⟨hDsub, -⟩ := deltaJ_shift_subset hδ₁ hsub hsubh
  obtain ⟨r1, w1, f1, -⟩ := id (classUJ_restrict hδ hX hδ₁ hsub)
  obtain ⟨rh, wh, fh, -⟩ := id (classUJ_tripleShift hδ hX hδ₁ hsub hsubh)
  have hG := bnc0900Gh_contDiffOn hδ hF hsub hsubh
  have cA := (centreA_props hδ₁ hG).1
  have hA := LocBnc149.bnc09Corrector_averageC2Bound hδ₁ hG
  have c1 : ContDiffOn ℝ 3 (bnc0900Dh h X).1 D := (rh.sub r1).div_const h
  have c2 : ContDiffOn ℝ 2 (bnc0900Dh h X).2.1 D := (wh.sub w1).div_const h
  have c3 : ContDiffOn ℝ 2 (bnc0900Dh h X).2.2 D := (fh.sub f1).div_const h
  have hGα : 0 ≤ fC2Norm t₁ δ₁ (bnc0900Gh t₀ δ F h) := fC2Norm_nonneg _ _ _
  refine ⟨jetDist_of_sub hu c1 (hYreg.1.mono hDsub) (hZ.1.mono (by linarith)),
    jetDist_of_sub hu c2 (hYreg.2.1.mono hDsub) (hZ.2.1.mono (by linarith)),
    jetDist_of_sub hu c3 (hYreg.2.2.mono hDsub) ?_⟩
  have s := jb_add hu (((c3.sub (hYreg.2.2.mono hDsub)).sub cA)) cA hZ.2.2 hA
  exact s.congr (fun p _ => by
    change (bnc0900Dh h X).2.2 p - Y.2.2 p - centreA (bnc0900Gh t₀ δ F h) p +
      centreA (bnc0900Gh t₀ δ F h) p = (bnc0900Dh h X).2.2 p - Y.2.2 p
    ring) (fun _ _ => rfl)

end CriticalCollapse.Bnc238
