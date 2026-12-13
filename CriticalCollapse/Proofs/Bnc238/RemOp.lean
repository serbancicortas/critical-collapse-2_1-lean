module

public import CriticalCollapse.Proofs.Bnc238.RemScalar

/-!
# BNC09-00#corrector, step 3: the quadratic remainder estimate

For `X₁, X₂ ∈ 𝔅(M)` (data `F₁, F₂`) with `‖X₁ − X₂‖ ≤ ε`:
`‖Φ₀(X₁) − Φ₀(X₂) − DΦ₀_{X₂}(X₁ − X₂)‖ ≤ C₃(M) ε²`, where `Φ₀(X) = (ρ + D[H_r], D[H_ω], S[N])`.
The remainder is `(D[H_r rem], D[H_ω rem], S[N rem])` with the source remainders of
`RemJets.lean`/`RemScalar.lean`; GT-CT-D1 and S3′ (vanishing case) apply (L.117–118).
Also: `DΦ₀_X` is homogeneous (`linPhi0_smul`), so `R_h = (Φ₀(X_h) − Φ₀(X) − DΦ₀_X(X_h − X))/h`.
-/

@[expose] public section

namespace CriticalCollapse.Bnc238

open Set Loc4 Loc4b GtCt14 Abel SmallSet2.Unique

theorem sideD_const_mul (c : ℝ) (H : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    sideD (fun q => c * H q) p = c * sideD H p := by
  simp only [sideD, intervalIntegral.integral_const_mul]; ring

theorem sideS_const_mul (c : ℝ) (g : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    sideS (fun q => c * g q) p = c * sideS g p := by
  have hW : ∀ ρ σ t, sideW (fun q => c * g q) ρ σ t = c * sideW g ρ σ t := by
    intro ρ σ t
    simp only [sideW]
    rw [← intervalIntegral.integral_const_mul]
    congr 1; funext s; ring
  simp only [sideS, hW]
  rw [← intervalIntegral.integral_const_mul]
  congr 1; funext σ; ring

/--: `DΦ₀_X` is homogeneous: `DΦ₀_X(cZ) = c DΦ₀_X Z` on `Δ_J`. -/
theorem linPhi0_smul {Λ t₀ δ : ℝ} (hδ : 0 < δ) {X Z Z' : Triple}
    (hZ : ContDiffOn ℝ 3 Z.1 (deltaJ t₀ δ) ∧ ContDiffOn ℝ 2 Z.2.1 (deltaJ t₀ δ) ∧
      ContDiffOn ℝ 2 Z.2.2 (deltaJ t₀ δ)) (c : ℝ)
    (hZ' : Z' = (fun p => c * Z.1 p, fun p => c * Z.2.1 p, fun p => c * Z.2.2 p)) :
    EqOn (linPhi0 Λ t₀ δ X Z').1 (fun p => c * (linPhi0 Λ t₀ δ X Z).1 p) (deltaJ t₀ δ) ∧
      EqOn (linPhi0 Λ t₀ δ X Z').2.1 (fun p => c * (linPhi0 Λ t₀ δ X Z).2.1 p) (deltaJ t₀ δ) ∧
      EqOn (linPhi0 Λ t₀ δ X Z').2.2 (fun p => c * (linPhi0 Λ t₀ δ X Z).2.2 p) (deltaJ t₀ δ) := by
  subst hZ'
  have hu : UniqueDiffOn ℝ (deltaJ t₀ δ) := uniqueDiffOn_deltaJ t₀ hδ
  have dφ : DifferentiableOn ℝ Z.2.2 (deltaJ t₀ δ) := hZ.2.2.differentiableOn (by norm_num)
  have dr : DifferentiableOn ℝ Z.1 (deltaJ t₀ δ) := hZ.1.differentiableOn (by norm_num)
  have cRZ : ContDiffOn ℝ 2 (loc4R t₀ δ Z.1) (deltaJ t₀ δ) := (loc4Prod_R t₀ hδ 2 hZ.1).1
  have dRZ : DifferentiableOn ℝ (loc4R t₀ δ Z.1) (deltaJ t₀ δ) := cRZ.differentiableOn (by norm_num)
  have eR : EqOn (loc4R t₀ δ (fun q => c * Z.1 q)) (fun q => c * loc4R t₀ δ Z.1 q)
      (deltaJ t₀ δ) := by
    intro p hp
    simp only [loc4R]
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun s hs => ?_
    rw [uIcc_of_le zero_le_one] at hs
    exact pd_const_mul hu dr c true (rhoStar_deltaJ t₀ δ p hp s hs)
  have e1 : EqOn (linRadiusSource Λ X (fun p => c * Z.1 p, fun p => c * Z.2.1 p,
      fun p => c * Z.2.2 p)) (fun q => c * linRadiusSource Λ X Z q) (deltaJ t₀ δ) :=
    fun q _ => by simp only [linRadiusSource]; ring
  have e2 : EqOn (linLapseSource Λ t₀ δ X (fun p => c * Z.1 p, fun p => c * Z.2.1 p,
      fun p => c * Z.2.2 p)) (fun q => c * linLapseSource Λ t₀ δ X Z q) (deltaJ t₀ δ) := by
    intro q hq
    have a : partialU (deltaJ t₀ δ) (fun p => c * Z.2.2 p) q = c * partialU (deltaJ t₀ δ) Z.2.2 q :=
      pd_const_mul hu dφ c true hq
    have b : partialV (deltaJ t₀ δ) (fun p => c * Z.2.2 p) q = c * partialV (deltaJ t₀ δ) Z.2.2 q :=
      pd_const_mul hu dφ c false hq
    simp only [linLapseSource]
    rw [a, b]; ring
  have e3 : EqOn (linScalarSource t₀ δ X (fun p => c * Z.1 p, fun p => c * Z.2.1 p,
      fun p => c * Z.2.2 p)) (fun q => c * linScalarSource t₀ δ X Z q) (deltaJ t₀ δ) := by
    intro q hq
    have a : partialU (deltaJ t₀ δ) (fun p => c * Z.2.2 p) q = c * partialU (deltaJ t₀ δ) Z.2.2 q :=
      pd_const_mul hu dφ c true hq
    have b : partialV (deltaJ t₀ δ) (fun p => c * Z.2.2 p) q = c * partialV (deltaJ t₀ δ) Z.2.2 q :=
      pd_const_mul hu dφ c false hq
    have u : partialU (deltaJ t₀ δ) (loc4R t₀ δ (fun q => c * Z.1 q)) q =
        c * partialU (deltaJ t₀ δ) (loc4R t₀ δ Z.1) q := by
      rw [Calc.partialU_congr eR hq]; exact pd_const_mul hu dRZ c true hq
    have v : partialV (deltaJ t₀ δ) (loc4R t₀ δ (fun q => c * Z.1 q)) q =
        c * partialV (deltaJ t₀ δ) (loc4R t₀ δ Z.1) q := by
      rw [Calc.partialV_congr eR hq]; exact pd_const_mul hu dRZ c false hq
    have r0 : loc4R t₀ δ (fun q => c * Z.1 q) q = c * loc4R t₀ δ Z.1 q := eR hq
    simp only [linScalarSource]
    rw [a, b, u, v, r0]; ring
  refine ⟨fun p hp => ?_, fun p hp => ?_, fun p hp => ?_⟩
  · change sideD _ p = c * sideD _ p
    rw [D1K0.sideD_congr_on (t₀ := t₀) (δ := δ) e1 hp, sideD_const_mul]
  · change sideD _ p = c * sideD _ p
    rw [D1K0.sideD_congr_on (t₀ := t₀) (δ := δ) e2 hp, sideD_const_mul]
  · change sideS _ p = c * sideS _ p
    rw [sideS_congr (t₀ := t₀) (δ := δ) e3 hp, sideS_const_mul]

/-- The constant `C₃(M)` of the quadratic remainder. -/
def remOpConstant (M : ℝ) : ℝ := 2 * remJetConstant M

section Rem

variable {Λ t₀ δ M ε : ℝ} {F₁ F₂ : ℝ → ℝ} {X₁ X₂ : Triple}

/-- The three source remainders and the operator form of the quadratic remainder. -/
theorem remainder_operatorForm (hδ : 0 < δ) (hmd2 : M * δ ^ 2 ≤ 2)
    (hX₁ : X₁ ∈ gtCt14Ball Λ t₀ δ F₁ M) (hX₂ : X₂ ∈ gtCt14Ball Λ t₀ δ F₂ M) :
    EqOn (fun p => (phi0 Λ t₀ δ X₁).1 p - (phi0 Λ t₀ δ X₂).1 p -
        (linPhi0 Λ t₀ δ X₂ (tripleDiff X₁ X₂)).1 p)
      (sideD (fun q => radiusSource Λ X₁ q - radiusSource Λ X₂ q -
        linRadiusSource Λ X₂ (tripleDiff X₁ X₂) q)) (deltaJ t₀ δ) ∧
    EqOn (fun p => (phi0 Λ t₀ δ X₁).2.1 p - (phi0 Λ t₀ δ X₂).2.1 p -
        (linPhi0 Λ t₀ δ X₂ (tripleDiff X₁ X₂)).2.1 p)
      (sideD (fun q => lapseSource Λ t₀ δ X₁ q - lapseSource Λ t₀ δ X₂ q -
        linLapseSource Λ t₀ δ X₂ (tripleDiff X₁ X₂) q)) (deltaJ t₀ δ) ∧
    EqOn (fun p => (phi0 Λ t₀ δ X₁).2.2 p - (phi0 Λ t₀ δ X₂).2.2 p -
        (linPhi0 Λ t₀ δ X₂ (tripleDiff X₁ X₂)).2.2 p)
      (sideS (fun q => scalarSource t₀ δ X₁ q - scalarSource t₀ δ X₂ q -
        linScalarSource t₀ δ X₂ (tripleDiff X₁ X₂) q)) (deltaJ t₀ δ) ∧
    ContDiffOn ℝ 2 (fun q => radiusSource Λ X₁ q - radiusSource Λ X₂ q -
        linRadiusSource Λ X₂ (tripleDiff X₁ X₂) q) (deltaJ t₀ δ) ∧
    ContDiffOn ℝ 1 (fun q => lapseSource Λ t₀ δ X₁ q - lapseSource Λ t₀ δ X₂ q -
        linLapseSource Λ t₀ δ X₂ (tripleDiff X₁ X₂) q) (deltaJ t₀ δ) ∧
    ContDiffOn ℝ 1 (fun q => scalarSource t₀ δ X₁ q - scalarSource t₀ δ X₂ q -
        linScalarSource t₀ δ X₂ (tripleDiff X₁ X₂) q) (deltaJ t₀ δ) := by
  set D := deltaJ t₀ δ with hD
  obtain ⟨s1, s2, s3⟩ := gtCt14_sources_regular hδ hmd2 hX₁
  obtain ⟨s1', s2', s3'⟩ := gtCt14_sources_regular hδ hmd2 hX₂
  obtain ⟨⟨cr₁, cw₁, cφ₁⟩, -, -⟩ := id hX₁
  obtain ⟨⟨cr₂, cw₂, cφ₂⟩, -, -⟩ := id hX₂
  have hRpos₂ := gtCt14Ball_Rpos hδ hmd2 hX₂
  have cΔ : ContDiffOn ℝ 3 (tripleDiff X₁ X₂).1 D ∧ ContDiffOn ℝ 2 (tripleDiff X₁ X₂).2.1 D ∧
      ContDiffOn ℝ 2 (tripleDiff X₁ X₂).2.2 D := ⟨cr₁.sub cr₂, cw₁.sub cw₂, cφ₁.sub cφ₂⟩
  obtain ⟨-, l2, l3⟩ := linSources_contDiffOn (Λ := Λ) hδ ⟨cr₂, cw₂, cφ₂⟩ hRpos₂ cΔ
  have l1 : ContDiffOn ℝ 2 (linRadiusSource Λ X₂ (tripleDiff X₁ X₂)) D :=
    (contDiffOn_const.mul cw₂.exp).mul (((cr₂.of_le (by norm_num)).mul cΔ.2.1).add
      (cΔ.1.of_le (by norm_num)))
  have c1 : ContDiffOn ℝ 2 (fun q => radiusSource Λ X₁ q - radiusSource Λ X₂ q -
      linRadiusSource Λ X₂ (tripleDiff X₁ X₂) q) D := (s1.sub s1').sub l1
  refine ⟨fun p hp => ?_, fun p hp => ?_, fun p hp => ?_, c1, (s2.sub s2').sub l2,
    (s3.sub s3').sub l3⟩
  · have a := sideD_sub hδ (s1.of_le (by norm_num)) (s1'.of_le (by norm_num)) hp
    have b := sideD_sub hδ ((s1.sub s1').of_le (by norm_num)) (l1.of_le (by norm_num)) hp
    simp only at a b
    change p.1 + sideD (radiusSource Λ X₁) p - (p.1 + sideD (radiusSource Λ X₂) p) -
      sideD (linRadiusSource Λ X₂ (tripleDiff X₁ X₂)) p = _
    rw [← b, ← a]; ring
  · have a := sideD_sub hδ s2 s2' hp
    have b := sideD_sub hδ (s2.sub s2') l2 hp
    simp only at a b
    change sideD (lapseSource Λ t₀ δ X₁) p - sideD (lapseSource Λ t₀ δ X₂) p -
      sideD (linLapseSource Λ t₀ δ X₂ (tripleDiff X₁ X₂)) p = _
    rw [← b, ← a]
  · have a := sideS_sub hδ s3 s3' hp
    have b := sideS_sub hδ (s3.sub s3') l3 hp
    simp only at a b
    change sideS (scalarSource t₀ δ X₁) p - sideS (scalarSource t₀ δ X₂) p -
      sideS (linScalarSource t₀ δ X₂ (tripleDiff X₁ X₂)) p = _
    rw [← b, ← a]

/-- Graph node BNC09-00#corrector (step 3, used at L.121): for
`X₁ ∈ 𝔅(M)` with datum `F₁`, `X₂ ∈ 𝔅(M)` with datum `F₂` (`4Mδ ≤ 1`) and `‖X₁ − X₂‖ ≤ ε`, the
quadratic remainder `Φ₀(X₁) − Φ₀(X₂) − DΦ₀_{X₂}(X₁ − X₂)` has norm `≤ C₃(M) ε²`. -/
theorem bnc0900_quadraticRemainder (hδ : 0 < δ) (hδM : 4 * M * δ ≤ 1)
    (hF₁ : ContDiffOn ℝ 2 F₁ (Icc t₀ (t₀ + δ))) (hF₂ : ContDiffOn ℝ 2 F₂ (Icc t₀ (t₀ + δ)))
    (hM₁ : 4 * (1 + |Λ| + fC2Norm t₀ δ F₁ ^ 2) ≤ M) (hM₂ : 4 * (1 + |Λ| + fC2Norm t₀ δ F₂ ^ 2) ≤ M)
    (hX₁ : X₁ ∈ gtCt14Ball Λ t₀ δ F₁ M) (hX₂ : X₂ ∈ gtCt14Ball Λ t₀ δ F₂ M) (hε : 0 ≤ ε)
    (h : TripleDist (deltaJ t₀ δ) X₁ X₂ ε) :
    TripleDist (deltaJ t₀ δ)
      (fun p => (phi0 Λ t₀ δ X₁).1 p - (phi0 Λ t₀ δ X₂).1 p -
          (linPhi0 Λ t₀ δ X₂ (tripleDiff X₁ X₂)).1 p,
        fun p => (phi0 Λ t₀ δ X₁).2.1 p - (phi0 Λ t₀ δ X₂).2.1 p -
          (linPhi0 Λ t₀ δ X₂ (tripleDiff X₁ X₂)).2.1 p,
        fun p => (phi0 Λ t₀ δ X₁).2.2 p - (phi0 Λ t₀ δ X₂).2.2 p -
          (linPhi0 Λ t₀ δ X₂ (tripleDiff X₁ X₂)).2.2 p) zeroTriple (remOpConstant M * ε ^ 2) := by
  set D := deltaJ t₀ δ with hD
  obtain ⟨h4, hd16, -, hmd2⟩ := ball_small_parameters hδ hδM hM₁
  have hδ2 : δ ≤ 2 := by linarith
  obtain ⟨E1, E2, E3, c1, c2, c3⟩ := remainder_operatorForm hδ hmd2 hX₁ hX₂
  obtain ⟨jr, zr⟩ := remRadius_jets hδ hδM hF₁ hF₂ hM₁ hM₂ hX₁ hX₂ hε h
  have jw := remLapse_jets hδ hδM hF₁ hF₂ hM₁ hM₂ hX₁ hX₂ hε h
  obtain ⟨jn, zn⟩ := remScalar_jets hδ hδM hF₁ hF₂ hM₁ hM₂ hX₁ hX₂ hε h
  set K := remJetConstant M * ε ^ 2 with hK
  have hK0 : 0 ≤ K := mul_nonneg (remJetConstant_nonneg M) (sq_nonneg ε)
  have hC : remOpConstant M * ε ^ 2 = 2 * K := by rw [hK]; unfold remOpConstant; ring
  rw [hC]
  refine ⟨?_, ?_, ?_⟩
  · have h3 := sideD_jetBound_three hδ hδ2 hK0 c1 zr (jd_partials jr) (jd_partials2 jr)
    exact (h3.congr (fun p hp => (E1 hp).symm) (fun _ _ => rfl)).mono (by nlinarith)
  · have h2 := sideD_jetBound_two hδ hδ2 hK0 c2 (fun p hp => by
      simpa only [sub_zero] using jw.zero p hp) (jd_partials jw)
    exact (h2.congr (fun p hp => (E2 hp).symm) (fun _ _ => rfl)).mono (by nlinarith)
  · have hB := fun p (hp : p ∈ D) => radial_bound hδ c3 zn (fun q hq => (jd_partials jn q hq).1) hp
    have h2 := sideS_jetBound_two hδ hδ2 hK0 hK0 c3 hB (sideC1Norm_le_of_jetDist hδ jn)
    exact (h2.congr (fun p hp => (E3 hp).symm) (fun _ _ => rfl)).mono (by nlinarith)

end Rem

end CriticalCollapse.Bnc238
