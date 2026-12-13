module

public import CriticalCollapse.Proofs.Bnc238.AsmHelpers

/-!
# BNC09-00#corrector: the remainder bound `‖R_h‖ ≤ C₃ C₂² ‖F‖²_{C³} |h|`
-/

@[expose] public section

namespace CriticalCollapse.Bnc238

open Set Filter Loc4 Loc4b GtCt14 Abel SmallSet2.Unique

/-- On a sub-triangle `Δ_{I₁}` (`I₁ ⊆ I`, `I₁ + h ⊆ I`) the translate `X_h` and the restriction of
`X = Σ(F)` lie in the GT-CT-14 balls for the data `F_h`, `F` and are fixed points of the GT-CT-14
maps there. -/
theorem bnc0900_subtriangle_setup {Λ : ℝ} (hΛ : Λ < 0) {M t₀ δ : ℝ} (hδ : 0 < δ)
    (hδ14 : δ ≤ delta14 M) {F : ℝ → ℝ} (hF : ContDiffOn ℝ 3 F (Icc t₀ (t₀ + δ)))
    (hMF : 4 * (1 + |Λ| + fC2Norm t₀ δ F ^ 2) ≤ M) {X : Triple} (hX : X ∈ classUJ Λ F t₀ δ)
    {h t₁ δ₁ : ℝ} (hδ₁ : 0 < δ₁) (hsub : Icc t₁ (t₁ + δ₁) ⊆ Icc t₀ (t₀ + δ))
    (hsubh : ∀ x ∈ Icc t₁ (t₁ + δ₁), x + h ∈ Icc t₀ (t₀ + δ)) :
    δ₁ ≤ delta14 M ∧ 4 * M * δ₁ ≤ 1 ∧
    ContDiffOn ℝ 2 (fun s => F (s + h)) (Icc t₁ (t₁ + δ₁)) ∧
    ContDiffOn ℝ 2 F (Icc t₁ (t₁ + δ₁)) ∧
    4 * (1 + |Λ| + fC2Norm t₁ δ₁ (fun s => F (s + h)) ^ 2) ≤ M ∧
    4 * (1 + |Λ| + fC2Norm t₁ δ₁ F ^ 2) ≤ M ∧
    tripleShift h X ∈ gtCt14Ball Λ t₁ δ₁ (fun s => F (s + h)) M ∧
    X ∈ gtCt14Ball Λ t₁ δ₁ F M ∧
    (EqOn (tripleShift h X).1 (gtCt14Map Λ t₁ δ₁ (fun s => F (s + h)) (tripleShift h X)).1
        (deltaJ t₁ δ₁) ∧
      EqOn (tripleShift h X).2.1
        (gtCt14Map Λ t₁ δ₁ (fun s => F (s + h)) (tripleShift h X)).2.1 (deltaJ t₁ δ₁) ∧
      EqOn (tripleShift h X).2.2
        (gtCt14Map Λ t₁ δ₁ (fun s => F (s + h)) (tripleShift h X)).2.2 (deltaJ t₁ δ₁)) ∧
    (EqOn X.1 (gtCt14Map Λ t₁ δ₁ F X).1 (deltaJ t₁ δ₁) ∧
      EqOn X.2.1 (gtCt14Map Λ t₁ δ₁ F X).2.1 (deltaJ t₁ δ₁) ∧
      EqOn X.2.2 (gtCt14Map Λ t₁ δ₁ F X).2.2 (deltaJ t₁ δ₁)) := by
  have hδ₁δ : δ₁ ≤ δ := by
    have h1 := hsub ⟨le_rfl, by linarith⟩
    have h2 := hsub ⟨by linarith, le_rfl⟩
    linarith [h1.1, h2.2]
  have hd14 : δ₁ ≤ delta14 M := hδ₁δ.trans hδ14
  have h4 : 4 ≤ M := by nlinarith [abs_nonneg Λ, sq_nonneg (fC2Norm t₀ δ F)]
  have hM : 4 * (1 + |Λ|) ≤ M := by nlinarith [sq_nonneg (fC2Norm t₀ δ F)]
  obtain ⟨-, hδM₁, -, -⟩ := delta14_properties h4 hd14
  have hFh : ContDiffOn ℝ 2 (fun s => F (s + h)) (Icc t₁ (t₁ + δ₁)) :=
    (hF.comp (contDiff_id.add contDiff_const).contDiffOn (fun x hx => hsubh x hx)).of_le
      (by norm_num)
  have hF1 : ContDiffOn ℝ 2 F (Icc t₁ (t₁ + δ₁)) := (hF.mono hsub).of_le (by norm_num)
  have nFh : fC2Norm t₁ δ₁ (fun s => F (s + h)) ≤ fC2Norm t₀ δ F :=
    fC2Norm_translate_le hδ hF hδ₁ hsubh
  have nF1 : fC2Norm t₁ δ₁ F ≤ fC2Norm t₀ δ F := by
    have := fC2Norm_translate_le hδ hF hδ₁ (c := 0) (fun x hx => by rw [add_zero]; exact hsub hx)
    simpa using this
  have hMh : 4 * (1 + |Λ| + fC2Norm t₁ δ₁ (fun s => F (s + h)) ^ 2) ≤ M := by
    have := pow_le_pow_left₀ (fC2Norm_nonneg _ _ _) nFh 2; nlinarith
  have hM1 : 4 * (1 + |Λ| + fC2Norm t₁ δ₁ F ^ 2) ≤ M := by
    have := pow_le_pow_left₀ (fC2Norm_nonneg _ _ _) nF1 2; nlinarith
  have hXh := classUJ_tripleShift hδ hX hδ₁ hsub hsubh
  have hX1 := classUJ_restrict hδ hX hδ₁ hsub
  obtain ⟨-, -, H⟩ := GtCt14e.gtCt14 Λ hΛ M hM
  obtain ⟨S, hS, -⟩ := H t₁ δ₁ hδ₁ hd14
  obtain ⟨bh, -, -, uh, -⟩ := hS _ hFh hMh
  obtain ⟨b1, -, -, u1, -⟩ := hS _ hF1 hM1
  refine ⟨hd14, hδM₁, hFh, hF1, hMh, hM1, gtCt14Ball_congr bh (uh _ hXh),
    gtCt14Ball_congr b1 (u1 _ hX1), classUJ_fixedPoint hΛ hδ₁ hd14 hFh hMh hXh,
    classUJ_fixedPoint hΛ hδ₁ hd14 hF1 hM1 hX1⟩

/-- The GT-CT-14 Lipschitz constant `C₂(M) = 2(2M+1)` of the max-jet form
(`GtCt14.gtCt14_fixedPoint_lipschitz`). -/
def lipConstant (M : ℝ) : ℝ := 2 * (2 * M + 1)

/-- Graph node BNC09-00#corrector (R3): under the GT-CT-14 hypotheses, for
`h ≠ 0` and every `I₁ ⊆ I` with `I₁ + h ⊆ I`, on `Δ_{I₁}`:
`‖R_h‖ ≤ C₃(M) ‖X_h − X‖²/|h| ≤ C₃(M) C₂(M)² ‖F‖²_{C³} |h|`. -/
theorem bnc0900Corrector_remainderBound {Λ : ℝ} (hΛ : Λ < 0) {M t₀ δ : ℝ} (hδ : 0 < δ)
    (hδ14 : δ ≤ delta14 M) {F : ℝ → ℝ} (hF : ContDiffOn ℝ 3 F (Icc t₀ (t₀ + δ)))
    (hMF : 4 * (1 + |Λ| + fC2Norm t₀ δ F ^ 2) ≤ M) {X : Triple} (hX : X ∈ classUJ Λ F t₀ δ)
    {h t₁ δ₁ : ℝ} (hh : h ≠ 0) (hδ₁ : 0 < δ₁) (hsub : Icc t₁ (t₁ + δ₁) ⊆ Icc t₀ (t₀ + δ))
    (hsubh : ∀ x ∈ Icc t₁ (t₁ + δ₁), x + h ∈ Icc t₀ (t₀ + δ)) :
    TripleDist (deltaJ t₁ δ₁) (bnc0900Rh Λ t₁ δ₁ h X) zeroTriple
      (remOpConstant M * lipConstant M ^ 2 * fC3Norm t₀ δ F ^ 2 * |h|) := by
  set D := deltaJ t₁ δ₁ with hD
  have hu : UniqueDiffOn ℝ D := uniqueDiffOn_deltaJ t₁ hδ₁
  obtain ⟨hd14, hδM₁, hFh, hF1, hMh, hM1, bXh, bX, fXh, fX⟩ :=
    bnc0900_subtriangle_setup hΛ hδ hδ14 hF hMF hX hδ₁ hsub hsubh
  obtain ⟨h4, -, -, hmd2⟩ := ball_small_parameters hδ₁ hδM₁ hM1
  have hm : 0 ≤ M := by linarith
  set ε := lipConstant M * fC2Norm t₁ δ₁ (fun t => F (t + h) - F t) with hεdef
  have hε : 0 ≤ ε := mul_nonneg (by unfold lipConstant; linarith) (fC2Norm_nonneg _ _ _)
  have lip : TripleDist D (tripleShift h X) X ε :=
    gtCt14_fixedPoint_lipschitz hδ₁ hd14 hFh hF1 hMh hM1 bXh bX fXh fX
  have Q := bnc0900_quadraticRemainder hδ₁ hδM₁ hFh hF1 hMh hM1 bXh bX hε lip
  obtain ⟨E1, E2, E3, c1, c2, c3⟩ := remainder_operatorForm hδ₁ hmd2 bXh bX
  have o1 : ContDiffOn ℝ 3 (sideD (fun q => radiusSource Λ (tripleShift h X) q -
      radiusSource Λ X q - linRadiusSource Λ X (tripleDiff (tripleShift h X) X) q)) D := by
    exact_mod_cast (gtCtD1_kge1 t₁ hδ₁ 1 (by exact_mod_cast c1)).1
  have o2 : ContDiffOn ℝ 2 (sideD (fun q => lapseSource Λ t₁ δ₁ (tripleShift h X) q -
      lapseSource Λ t₁ δ₁ X q - linLapseSource Λ t₁ δ₁ X (tripleDiff (tripleShift h X) X) q)) D := by
    exact_mod_cast (gtCtD1_kge1 t₁ hδ₁ 0 (by exact_mod_cast c2)).1
  have o3 := (SideS3.gtCtS0_epd_positiveWidth hδ₁ c3).1
  -- the remainder is `h⁻¹` times the quadratic remainder of `(X_h, X)`
  obtain ⟨r1, w1, f1, -⟩ := id (classUJ_restrict hδ hX hδ₁ hsub)
  obtain ⟨rh, wh, fh, -⟩ := id (classUJ_tripleShift hδ hX hδ₁ hsub hsubh)
  have regΔ : ContDiffOn ℝ 3 (tripleDiff (tripleShift h X) X).1 D ∧
      ContDiffOn ℝ 2 (tripleDiff (tripleShift h X) X).2.1 D ∧
      ContDiffOn ℝ 2 (tripleDiff (tripleShift h X) X).2.2 D := ⟨rh.sub r1, wh.sub w1, fh.sub f1⟩
  have hDh : bnc0900Dh h X = (fun p => h⁻¹ * (tripleDiff (tripleShift h X) X).1 p,
      fun p => h⁻¹ * (tripleDiff (tripleShift h X) X).2.1 p,
      fun p => h⁻¹ * (tripleDiff (tripleShift h X) X).2.2 p) := by
    refine Prod.ext (funext fun p => ?_) (Prod.ext (funext fun p => ?_) (funext fun p => ?_)) <;>
      simp only [bnc0900Dh, tripleDiff, tripleShift] <;> ring
  obtain ⟨s1, s2, s3⟩ := linPhi0_smul (Λ := Λ) (X := X) hδ₁ regΔ h⁻¹ hDh
  have hQ1 := Q.1.congr (fun p hp => E1 hp) (fun _ _ => rfl)
  have hQ2 := Q.2.1.congr (fun p hp => E2 hp) (fun _ _ => rfl)
  have hQ3 := Q.2.2.congr (fun p hp => E3 hp) (fun _ _ => rfl)
  have k1 := jb_cmul hu o1 hQ1 h⁻¹
  have k2 := jb_cmul hu o2 hQ2 h⁻¹
  have k3 := jb_cmul hu o3 hQ3 h⁻¹
  -- the bound
  have hn := fC2Norm_dataDiff_le hδ hF hδ₁ hsub hsubh
  have hε2 : ε ≤ lipConstant M * (|h| * fC3Norm t₀ δ F) :=
    mul_le_mul_of_nonneg_left hn (by unfold lipConstant; linarith)
  have hb : |h⁻¹| * (remOpConstant M * ε ^ 2) ≤
      remOpConstant M * lipConstant M ^ 2 * fC3Norm t₀ δ F ^ 2 * |h| := by
    have hC3 : 0 ≤ remOpConstant M := by unfold remOpConstant; linarith [remJetConstant_nonneg M]
    have hsq : ε ^ 2 ≤ (lipConstant M * (|h| * fC3Norm t₀ δ F)) ^ 2 := pow_le_pow_left₀ hε hε2 2
    have hpos : 0 < |h| := abs_pos.2 hh
    rw [abs_inv]
    calc |h|⁻¹ * (remOpConstant M * ε ^ 2)
        ≤ |h|⁻¹ * (remOpConstant M * (lipConstant M * (|h| * fC3Norm t₀ δ F)) ^ 2) := by gcongr
      _ = remOpConstant M * lipConstant M ^ 2 * fC3Norm t₀ δ F ^ 2 * |h| := by
          field_simp
  refine ⟨(k1.congr (fun p hp => ?_) (fun _ _ => rfl)).mono hb,
    (k2.congr (fun p hp => ?_) (fun _ _ => rfl)).mono hb,
    (k3.congr (fun p hp => ?_) (fun _ _ => rfl)).mono hb⟩
  · have e := E1 hp
    simp only at e
    change h⁻¹ * _ = ((phi0 Λ t₁ δ₁ (tripleShift h X)).1 p - (phi0 Λ t₁ δ₁ X).1 p) / h -
      (linPhi0 Λ t₁ δ₁ X (bnc0900Dh h X)).1 p
    rw [s1 hp, ← e]; ring
  · have e := E2 hp
    simp only at e
    change h⁻¹ * _ = ((phi0 Λ t₁ δ₁ (tripleShift h X)).2.1 p - (phi0 Λ t₁ δ₁ X).2.1 p) / h -
      (linPhi0 Λ t₁ δ₁ X (bnc0900Dh h X)).2.1 p
    rw [s2 hp, ← e]; ring
  · have e := E3 hp
    simp only at e
    change h⁻¹ * _ = ((phi0 Λ t₁ δ₁ (tripleShift h X)).2.2 p - (phi0 Λ t₁ δ₁ X).2.2 p) / h -
      (linPhi0 Λ t₁ δ₁ X (bnc0900Dh h X)).2.2 p
    rw [s3 hp, ← e]; ring

end CriticalCollapse.Bnc238
