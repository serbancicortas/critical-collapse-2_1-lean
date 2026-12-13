module

public import CriticalCollapse.Proofs.Bnc238.Linear

/-!
# BNC09-00#corrector: the difference-quotient identity

`D_h − Y = DΦ₀_X(D_h − Y) + R_h + (0, 0, A[G_h])` on `Δ_{I₁}` (`I₁ ⊆ I`, `I₁ + h ⊆ I`, e.g.
`I₁ = I′`), where `R_h` is the quadratic remainder of step 3 for the pair `X_h, X`, divided by
`h` (L.114–118, L.121): `R_h := (Φ₀(X_h) − Φ₀(X))/h − DΦ₀_X D_h`, with `D_h = (X_h − X)/h`.
-/

@[expose] public section

namespace CriticalCollapse.Bnc238

open Set Loc4 Loc4b GtCt14 Abel SmallSet2.Unique

/--: the data-free part `Φ₀` of the GT-CT-14 map, `Φ(X) = Φ₀(X) + (0, 0, A[F])`,
`Φ₀(X) = (ρ + D[H_r], D[H_ω], S[N])` on `Δ_J`. -/
noncomputable def phi0 (Λ t₀ δ : ℝ) (X : Triple) : Triple :=
  (fun p => p.1 + sideD (radiusSource Λ X) p, sideD (lapseSource Λ t₀ δ X),
    sideS (scalarSource t₀ δ X))

/-- (with step 3, L.114–118): the remainder
`R_h = (Φ₀(X_h) − Φ₀(X) − DΦ₀_X(X_h − X))/h`, written with `D_h = (X_h − X)/h` as
`(Φ₀(X_h) − Φ₀(X))/h − DΦ₀_X D_h`, all operators on the sub-triangle `Δ_{[t₁, t₁+δ₁]}`. -/
noncomputable def bnc0900Rh (Λ t₁ δ₁ h : ℝ) (X : Triple) : Triple :=
  (fun p => ((phi0 Λ t₁ δ₁ (tripleShift h X)).1 p - (phi0 Λ t₁ δ₁ X).1 p) / h -
      (linPhi0 Λ t₁ δ₁ X (bnc0900Dh h X)).1 p,
    fun p => ((phi0 Λ t₁ δ₁ (tripleShift h X)).2.1 p - (phi0 Λ t₁ δ₁ X).2.1 p) / h -
      (linPhi0 Λ t₁ δ₁ X (bnc0900Dh h X)).2.1 p,
    fun p => ((phi0 Λ t₁ δ₁ (tripleShift h X)).2.2 p - (phi0 Λ t₁ δ₁ X).2.2 p) / h -
      (linPhi0 Λ t₁ δ₁ X (bnc0900Dh h X)).2.2 p)

/-- Graph node BNC09-00#corrector (first bullet of step 4): let `Λ < 0`,
`0 < δ ≤ δ₁₄(M)`, `F ∈ C³(I)` with `4(1+|Λ|+‖F‖²_{C²}) ≤ M`, `X` the GT-CT-14
solution with trace `F` (`classUJ Λ F t₀ δ`), and `Y ∈ C³ × C² × C²(Δ_I)` a fixed point of the
linearised map `Ψ`. For every `I₁ = [t₁, t₁+δ₁] ⊆ I` with `I₁ + h ⊆ I`, on `Δ_{I₁}`:
`D_h − Y = DΦ₀_X(D_h − Y) + R_h + (0, 0, A[G_h])`. -/
theorem bnc0900Corrector_identity {Λ : ℝ} (hΛ : Λ < 0) {M : ℝ}
    {t₀ δ : ℝ} (hδ : 0 < δ) (hδ14 : δ ≤ delta14 M) {F : ℝ → ℝ}
    (hF : ContDiffOn ℝ 3 F (Icc t₀ (t₀ + δ))) (hMF : 4 * (1 + |Λ| + fC2Norm t₀ δ F ^ 2) ≤ M)
    {X Y : Triple} (hX : X ∈ classUJ Λ F t₀ δ)
    (hY : ContDiffOn ℝ 3 Y.1 (deltaJ t₀ δ) ∧ ContDiffOn ℝ 2 Y.2.1 (deltaJ t₀ δ) ∧
      ContDiffOn ℝ 2 Y.2.2 (deltaJ t₀ δ))
    (hYfix : EqOn Y.1 (bnc0900Psi Λ t₀ δ F X Y).1 (deltaJ t₀ δ) ∧
      EqOn Y.2.1 (bnc0900Psi Λ t₀ δ F X Y).2.1 (deltaJ t₀ δ) ∧
      EqOn Y.2.2 (bnc0900Psi Λ t₀ δ F X Y).2.2 (deltaJ t₀ δ))
    {h t₁ δ₁ : ℝ} (hδ₁ : 0 < δ₁) (hsub : Icc t₁ (t₁ + δ₁) ⊆ Icc t₀ (t₀ + δ))
    (hsubh : ∀ x ∈ Icc t₁ (t₁ + δ₁), x + h ∈ Icc t₀ (t₀ + δ)) :
    EqOn (fun p => (bnc0900Dh h X).1 p - Y.1 p)
        (fun p => (linPhi0 Λ t₁ δ₁ X (fun p => (bnc0900Dh h X).1 p - Y.1 p,
            fun p => (bnc0900Dh h X).2.1 p - Y.2.1 p,
            fun p => (bnc0900Dh h X).2.2 p - Y.2.2 p)).1 p +
          (bnc0900Rh Λ t₁ δ₁ h X).1 p) (deltaJ t₁ δ₁) ∧
      EqOn (fun p => (bnc0900Dh h X).2.1 p - Y.2.1 p)
        (fun p => (linPhi0 Λ t₁ δ₁ X (fun p => (bnc0900Dh h X).1 p - Y.1 p,
            fun p => (bnc0900Dh h X).2.1 p - Y.2.1 p,
            fun p => (bnc0900Dh h X).2.2 p - Y.2.2 p)).2.1 p +
          (bnc0900Rh Λ t₁ δ₁ h X).2.1 p) (deltaJ t₁ δ₁) ∧
      EqOn (fun p => (bnc0900Dh h X).2.2 p - Y.2.2 p)
        (fun p => (linPhi0 Λ t₁ δ₁ X (fun p => (bnc0900Dh h X).1 p - Y.1 p,
            fun p => (bnc0900Dh h X).2.1 p - Y.2.1 p,
            fun p => (bnc0900Dh h X).2.2 p - Y.2.2 p)).2.2 p +
          (bnc0900Rh Λ t₁ δ₁ h X).2.2 p + centreA (bnc0900Gh t₀ δ F h) p) (deltaJ t₁ δ₁) := by
  set I := Icc t₀ (t₀ + δ) with hI
  set I₁ := Icc t₁ (t₁ + δ₁) with hI₁
  have hδ₁δ : δ₁ ≤ δ := by
    have h1 := hsub ⟨le_rfl, by linarith⟩
    have h2 := hsub ⟨by linarith, le_rfl⟩
    linarith [h1.1, h2.2]
  obtain ⟨hDsub, hmap⟩ := deltaJ_shift_subset hδ₁ hsub hsubh
  have huI : UniqueDiffOn ℝ I := uniqueDiffOn_Icc (by linarith)
  -- the two GT-CT-14 solutions on the sub-triangle
  have hXh := classUJ_tripleShift hδ hX hδ₁ hsub hsubh
  have hX1 := classUJ_restrict hδ hX hδ₁ hsub
  have hFh : ContDiffOn ℝ 2 (fun s => F (s + h)) I₁ :=
    (hF.comp (contDiff_id.add contDiff_const).contDiffOn (fun x hx => hsubh x hx)).of_le
      (by norm_num)
  have hF1 : ContDiffOn ℝ 2 F I₁ := (hF.mono hsub).of_le (by norm_num)
  have nFh : fC2Norm t₁ δ₁ (fun s => F (s + h)) ≤ fC2Norm t₀ δ F :=
    fC2Norm_translate_le hδ hF hδ₁ hsubh
  have nF1 : fC2Norm t₁ δ₁ F ≤ fC2Norm t₀ δ F := by
    have := fC2Norm_translate_le hδ hF hδ₁ (c := 0) (fun x hx => by rw [add_zero]; exact hsub hx)
    simpa using this
  have hMh : 4 * (1 + |Λ| + fC2Norm t₁ δ₁ (fun s => F (s + h)) ^ 2) ≤ M := by
    have := pow_le_pow_left₀ (fC2Norm_nonneg _ _ _) nFh 2; nlinarith
  have hM1 : 4 * (1 + |Λ| + fC2Norm t₁ δ₁ F ^ 2) ≤ M := by
    have := pow_le_pow_left₀ (fC2Norm_nonneg _ _ _) nF1 2; nlinarith
  have fXh := classUJ_fixedPoint hΛ hδ₁ (hδ₁δ.trans hδ14) hFh hMh hXh
  have fX := classUJ_fixedPoint hΛ hδ₁ (hδ₁δ.trans hδ14) hF1 hM1 hX1
  -- regularity on the sub-triangle
  obtain ⟨r1, w1, f1, -⟩ := id hX1
  obtain ⟨rh, wh, fh, -⟩ := id hXh
  have hRpos1 := (SmallSet2.Unique.ctxRepr_radiusFactor hδ₁ hX1).2.2
  have regX : ContDiffOn ℝ 3 X.1 (deltaJ t₁ δ₁) ∧ ContDiffOn ℝ 2 X.2.1 (deltaJ t₁ δ₁) ∧
      ContDiffOn ℝ 2 X.2.2 (deltaJ t₁ δ₁) := ⟨r1, w1, f1⟩
  have regY : ContDiffOn ℝ 3 Y.1 (deltaJ t₁ δ₁) ∧ ContDiffOn ℝ 2 Y.2.1 (deltaJ t₁ δ₁) ∧
      ContDiffOn ℝ 2 Y.2.2 (deltaJ t₁ δ₁) :=
    ⟨hY.1.mono hDsub, hY.2.1.mono hDsub, hY.2.2.mono hDsub⟩
  have regD : ContDiffOn ℝ 3 (bnc0900Dh h X).1 (deltaJ t₁ δ₁) ∧
      ContDiffOn ℝ 2 (bnc0900Dh h X).2.1 (deltaJ t₁ δ₁) ∧
      ContDiffOn ℝ 2 (bnc0900Dh h X).2.2 (deltaJ t₁ δ₁) :=
    ⟨(rh.sub r1).div_const h, (wh.sub w1).div_const h, (fh.sub f1).div_const h⟩
  have lin := linPhi0_sub (Λ := Λ) hδ₁ regX hRpos1 regD regY rfl
  have locY := linPhi0_subset (Λ := Λ) hδ hδ₁ hDsub
    ⟨hX.1, hX.2.1, hX.2.2.1⟩ hY
  -- the free solutions
  have hF' : ContDiffOn ℝ 2 (derivWithin F I) I := hF.derivWithin huI (by norm_num)
  have hG := bnc0900Gh_contDiffOn hδ hF hsub hsubh
  refine ⟨fun p hp => ?_, fun p hp => ?_, fun p hp => ?_⟩
  · have a1 : (tripleShift h X).1 p = (phi0 Λ t₁ δ₁ (tripleShift h X)).1 p := fXh.1 hp
    have a2 : X.1 p = (phi0 Λ t₁ δ₁ X).1 p := fX.1 hp
    have y1 : Y.1 p = (linPhi0 Λ t₁ δ₁ X Y).1 p := (hYfix.1 (hDsub hp)).trans (locY.1 hp).symm
    have l1 := lin.1 hp
    simp only at l1 ⊢
    rw [← l1]
    change ((tripleShift h X).1 p - X.1 p) / h - Y.1 p = _
    rw [a1, a2, y1]
    simp only [bnc0900Rh]
    ring
  · have a1 : (tripleShift h X).2.1 p = (phi0 Λ t₁ δ₁ (tripleShift h X)).2.1 p := fXh.2.1 hp
    have a2 : X.2.1 p = (phi0 Λ t₁ δ₁ X).2.1 p := fX.2.1 hp
    have y1 : Y.2.1 p = (linPhi0 Λ t₁ δ₁ X Y).2.1 p :=
      (hYfix.2.1 (hDsub hp)).trans (locY.2.1 hp).symm
    have l1 := lin.2.1 hp
    simp only at l1 ⊢
    rw [← l1]
    change ((tripleShift h X).2.1 p - X.2.1 p) / h - Y.2.1 p = _
    rw [a1, a2, y1]
    simp only [bnc0900Rh]
    ring
  · have a1 : (tripleShift h X).2.2 p =
        centreA (fun s => F (s + h)) p + (phi0 Λ t₁ δ₁ (tripleShift h X)).2.2 p := fXh.2.2 hp
    have a2 : X.2.2 p = centreA F p + (phi0 Λ t₁ δ₁ X).2.2 p := fX.2.2 hp
    have y1 : Y.2.2 p = centreA (derivWithin F I) p + (linPhi0 Λ t₁ δ₁ X Y).2.2 p := by
      have := hYfix.2.2 (hDsub hp)
      rw [this]
      change centreA (derivWithin F I) p + (linPhi0 Λ t₀ δ X Y).2.2 p = _
      rw [locY.2.2 hp]
    have l1 := lin.2.2 hp
    -- linearity of `A`
    have cFh : ContinuousOn (fun s => F (s + h)) I₁ := hFh.continuousOn
    have cF : ContinuousOn F I₁ := hF1.continuousOn
    have cF' : ContinuousOn (derivWithin F I) I₁ := hF'.continuousOn.mono hsub
    have cG : ContinuousOn (bnc0900Gh t₀ δ F h) I₁ := hG.continuousOn
    have A1 := centreA_lin cFh cF h⁻¹ (-h⁻¹) hp
    have A2 := centreA_lin cF' cG 1 1 hp
    have efun : (fun t => h⁻¹ * F (t + h) + -h⁻¹ * F t) =
        (fun t => 1 * derivWithin F I t + 1 * bnc0900Gh t₀ δ F h t) := by
      funext t
      simp only [bnc0900Gh]
      ring
    rw [efun] at A1
    have hA : (centreA (fun s => F (s + h)) p - centreA F p) / h =
        centreA (derivWithin F I) p + centreA (bnc0900Gh t₀ δ F h) p := by
      have := A1.symm.trans A2
      simp only at this
      rw [div_eq_inv_mul, mul_sub]
      linarith
    simp only at l1 ⊢
    rw [← l1]
    change ((tripleShift h X).2.2 p - X.2.2 p) / h - Y.2.2 p = _
    rw [a1, a2, y1]
    simp only [bnc0900Rh]
    have e : (centreA (fun s => F (s + h)) p + (phi0 Λ t₁ δ₁ (tripleShift h X)).2.2 p -
        (centreA F p + (phi0 Λ t₁ δ₁ X).2.2 p)) / h =
        (centreA (fun s => F (s + h)) p - centreA F p) / h +
          ((phi0 Λ t₁ δ₁ (tripleShift h X)).2.2 p - (phi0 Λ t₁ δ₁ X).2.2 p) / h := by ring
    rw [e, hA]
    ring

end CriticalCollapse.Bnc238
