module

public import CriticalCollapse.Proofs.Bnc238.RemJets

/-!
# BNC09-00#corrector, step 3: the scalar remainder

With `R_i = loc4R r_i`, `ΔR = R₁ − R₂`, `Num(X) = R_t φ_t − R_ρ φ_ρ`, `N = R⁻¹ Num`:
`N(X₁) − N(X₂) − N′_{X₂}(X₁ − X₂) = R₂⁻¹ B − R₂⁻¹ ΔR (N(X₁) − N(X₂))`, where
`B = ΔR_t Δφ_t − ΔR_ρ Δφ_ρ`: a sum of products of two differences (L.117), vanishing on `Γ`.
-/

@[expose] public section

namespace CriticalCollapse.Bnc238

open Set Loc4 Loc4b GtCt14 Abel SmallSet2.Unique

/-- The scalar remainder `N(X₁) − N(X₂) − N′_{X₂}(X₁ − X₂)` is `O(ε²)` in `C¹` and vanishes on
`Γ`. -/
theorem remScalar_jets {Λ t₀ δ M ε : ℝ} {F₁ F₂ : ℝ → ℝ} {X₁ X₂ : Triple} (hδ : 0 < δ)
    (hδM : 4 * M * δ ≤ 1)
    (hF₁ : ContDiffOn ℝ 2 F₁ (Icc t₀ (t₀ + δ))) (hF₂ : ContDiffOn ℝ 2 F₂ (Icc t₀ (t₀ + δ)))
    (hM₁ : 4 * (1 + |Λ| + fC2Norm t₀ δ F₁ ^ 2) ≤ M) (hM₂ : 4 * (1 + |Λ| + fC2Norm t₀ δ F₂ ^ 2) ≤ M)
    (hX₁ : X₁ ∈ gtCt14Ball Λ t₀ δ F₁ M) (hX₂ : X₂ ∈ gtCt14Ball Λ t₀ δ F₂ M) (hε : 0 ≤ ε)
    (h : TripleDist (deltaJ t₀ δ) X₁ X₂ ε) :
    JetDist 1 (deltaJ t₀ δ) (fun q => scalarSource t₀ δ X₁ q - scalarSource t₀ δ X₂ q -
        linScalarSource t₀ δ X₂ (tripleDiff X₁ X₂) q) (fun _ => 0) (remJetConstant M * ε ^ 2) ∧
      ∀ t, ((0 : ℝ), t) ∈ deltaJ t₀ δ → scalarSource t₀ δ X₁ (0, t) - scalarSource t₀ δ X₂ (0, t) -
        linScalarSource t₀ δ X₂ (tripleDiff X₁ X₂) (0, t) = 0 := by
  set D := deltaJ t₀ δ with hD
  have hu : UniqueDiffOn ℝ D := uniqueDiffOn_deltaJ t₀ hδ
  obtain ⟨h4, -, -, hmd2⟩ := ball_small_parameters hδ hδM hM₁
  have hm : 0 ≤ M := by linarith
  obtain ⟨-, -, bR₂, -⟩ := ball_jetBounds hδ hδM hF₂ hM₂ hX₂
  obtain ⟨⟨cr₁, -, cφ₁⟩, -, -⟩ := id hX₁
  obtain ⟨⟨cr₂, -, cφ₂⟩, -, -⟩ := id hX₂
  set R₁ := loc4R t₀ δ X₁.1 with hR₁
  set R₂ := loc4R t₀ δ X₂.1 with hR₂
  have cR₁ : ContDiffOn ℝ 2 R₁ D := (loc4Prod_R t₀ hδ 2 cr₁).1
  have cR₂ : ContDiffOn ℝ 2 R₂ D := (loc4Prod_R t₀ hδ 2 cr₂).1
  have hRh₁ : ∀ p ∈ D, 1 / 2 ≤ R₁ p := fun p hp => ball_R_ge_half hδ hmd2 hX₁ hp
  have hRh₂ : ∀ p ∈ D, 1 / 2 ≤ R₂ p := fun p hp => ball_R_ge_half hδ hmd2 hX₂ hp
  have hne₁ : ∀ p ∈ D, R₁ p ≠ 0 := fun p hp => by linarith [hRh₁ p hp]
  have hne₂ : ∀ p ∈ D, R₂ p ≠ 0 := fun p hp => by linarith [hRh₂ p hp]
  have eR := loc4R_sub hδ (cr₁.of_le (by norm_num)) (cr₂.of_le (by norm_num))
  have dR₁ : DifferentiableOn ℝ R₁ D := cR₁.differentiableOn (by norm_num)
  have dR₂ : DifferentiableOn ℝ R₂ D := cR₂.differentiableOn (by norm_num)
  have dφ₁ : DifferentiableOn ℝ X₁.2.2 D := cφ₁.differentiableOn (by norm_num)
  have dφ₂ : DifferentiableOn ℝ X₂.2.2 D := cφ₂.differentiableOn (by norm_num)
  -- the product identity
  have e : EqOn (fun q => (R₂ q)⁻¹ * ((pd D false R₁ q - pd D false R₂ q) *
          (pd D false X₁.2.2 q - pd D false X₂.2.2 q) -
        (pd D true R₁ q - pd D true R₂ q) * (pd D true X₁.2.2 q - pd D true X₂.2.2 q)) -
        (R₂ q)⁻¹ * ((R₁ q - R₂ q) * (scalarSource t₀ δ X₁ q - scalarSource t₀ δ X₂ q)))
      (fun q => scalarSource t₀ δ X₁ q - scalarSource t₀ δ X₂ q -
        linScalarSource t₀ δ X₂ (tripleDiff X₁ X₂) q) D := by
    intro q hq
    have a : partialU D (fun q => X₁.2.2 q - X₂.2.2 q) q =
        partialU D X₁.2.2 q - partialU D X₂.2.2 q := pd_sub hu true dφ₁ dφ₂ hq
    have b : partialV D (fun q => X₁.2.2 q - X₂.2.2 q) q =
        partialV D X₁.2.2 q - partialV D X₂.2.2 q := pd_sub hu false dφ₁ dφ₂ hq
    have c : partialU D (loc4R t₀ δ (fun q => X₁.1 q - X₂.1 q)) q =
        partialU D R₁ q - partialU D R₂ q := by
      rw [Calc.partialU_congr eR hq]; exact pd_sub hu true dR₁ dR₂ hq
    have d : partialV D (loc4R t₀ δ (fun q => X₁.1 q - X₂.1 q)) q =
        partialV D R₁ q - partialV D R₂ q := by
      rw [Calc.partialV_congr eR hq]; exact pd_sub hu false dR₁ dR₂ hq
    have r0 : loc4R t₀ δ (fun q => X₁.1 q - X₂.1 q) q = R₁ q - R₂ q := eR hq
    have n1 := hne₁ q hq
    have n2 := hne₂ q hq
    simp only [linScalarSource, scalarSource, tripleDiff]
    simp only [← hR₁, ← hR₂, ← hD]
    rw [a, b, c, d, r0]
    simp only [pd, Bool.false_eq_true, ite_false, ite_true]
    field_simp
    ring
  -- jets
  have bi := jetBound_inv_one hu hm cR₂ bR₂ hRh₂
  have ci : ContDiffOn ℝ 1 (fun q => (R₂ q)⁻¹) D := (cR₂.of_le (by norm_num)).inv hne₂
  have dRj := jetDist_R hδ cr₁ cr₂ h.1
  have dR := jetDist_sub hu cR₁ cR₂ dRj
  have cpR₁ := fun d => pd_contDiffOn hu (n := 1) cR₁ d
  have cpR₂ := fun d => pd_contDiffOn hu (n := 1) cR₂ d
  have cpφ₁ := fun d => pd_contDiffOn hu (n := 1) cφ₁ d
  have cpφ₂ := fun d => pd_contDiffOn hu (n := 1) cφ₂ d
  have dpR := fun d => jetDist_sub hu (cpR₁ d) (cpR₂ d) (dRj.pd d)
  have dpφ := fun d => jetDist_sub hu (cpφ₁ d) (cpφ₂ d) (h.2.2.pd d)
  have prod := fun d => jetBound_mul hu hε hε ((cpR₁ d).sub (cpR₂ d)) ((cpφ₁ d).sub (cpφ₂ d))
    (dpR d) (dpφ d)
  have cB := (((cpR₁ false).sub (cpR₂ false)).mul ((cpφ₁ false).sub (cpφ₂ false))).sub
    (((cpR₁ true).sub (cpR₂ true)).mul ((cpφ₁ true).sub (cpφ₂ true)))
  have B := jb_sub hu (((cpR₁ false).sub (cpR₂ false)).mul ((cpφ₁ false).sub (cpφ₂ false)))
    (((cpR₁ true).sub (cpR₂ true)).mul ((cpφ₁ true).sub (cpφ₂ true))) (prod false) (prod true)
  have hI : 0 ≤ 4 * (M + 1) := by linarith
  have T1 := jetBound_mul hu hI (by positivity) ci cB bi B
  obtain ⟨-, -, cN₁⟩ := gtCt14_sources_regular hδ hmd2 hX₁
  obtain ⟨-, -, cN₂⟩ := gtCt14_sources_regular hδ hmd2 hX₂
  have SD := (sourceDifferenceJets hδ hδM hε hF₁ hF₂ hM₁ hM₂ hX₁ hX₂ h).2.2
  have dN := jetDist_sub hu cN₁ cN₂ SD
  have hSJ : 0 ≤ scalarJetConstant M := by unfold scalarJetConstant; positivity
  have cRd : ContDiffOn ℝ 1 (fun q => R₁ q - R₂ q) D :=
    (cR₁.of_le (by norm_num)).sub (cR₂.of_le (by norm_num))
  have P := jetBound_mul hu hε (mul_nonneg hSJ hε) cRd (cN₁.sub cN₂) dR.lower dN
  have T2 := jetBound_mul hu hI (by positivity) ci (cRd.mul (cN₁.sub cN₂)) bi P
  have T3 := jb_sub hu (ci.mul cB) (ci.mul (cRd.mul (cN₁.sub cN₂))) T1 T2
  refine ⟨(T3.congr e (fun _ _ => rfl)).mono ?_, fun t ht => ?_⟩
  · unfold remJetConstant scalarJetConstant
    have h1 : M ≤ M + 1 := by linarith
    have hp4 : 0 ≤ (M + 1) ^ 4 * ε ^ 2 := by positivity
    have k : 2 ^ 1 * (4 * (M + 1)) * (2 ^ 1 * ε * ε + 2 ^ 1 * ε * ε) +
        2 ^ 1 * (4 * (M + 1)) * (2 ^ 1 * ε * ((64 * M + 160 * M ^ 2) * (M + 1) * ε)) ≤
        2 ^ 1 * (4 * (M + 1)) * (2 ^ 1 * ε * ε + 2 ^ 1 * ε * ε) +
        2 ^ 1 * (4 * (M + 1)) * (2 ^ 1 * ε * ((64 * (M + 1) + 160 * (M + 1) ^ 2) * (M + 1) * ε)) := by
      gcongr
    refine k.trans ?_
    have h14 : M + 1 ≤ (M + 1) ^ 4 := le_self_pow₀ (by linarith) (by norm_num)
    have h24 : (M + 1) ^ 2 ≤ (M + 1) ^ 4 := pow_le_pow_right₀ (by linarith) (by norm_num)
    have h34 : (M + 1) ^ 3 ≤ (M + 1) ^ 4 := pow_le_pow_right₀ (by linarith) (by norm_num)
    have e1 := mul_le_mul_of_nonneg_right h14 (sq_nonneg ε)
    have e2 := mul_le_mul_of_nonneg_right h24 (sq_nonneg ε)
    have e3 := mul_le_mul_of_nonneg_right h34 (sq_nonneg ε)
    nlinarith
  · have et := e ht
    simp only at et
    rw [← et]
    have z := fun d => ball_R_pd_gamma hδ hX₁ d ht
    have z' := fun d => ball_R_pd_gamma hδ hX₂ d ht
    have r1 : R₁ (0, t) = 1 := by rw [hR₁, loc4R_centre]; exact (hX₁.2.1 t ht).2.1
    have r2 : R₂ (0, t) = 1 := by rw [hR₂, loc4R_centre]; exact (hX₂.2.1 t ht).2.1
    rw [z false, z' false, z true, z' true, r1, r2]
    ring

end CriticalCollapse.Bnc238
