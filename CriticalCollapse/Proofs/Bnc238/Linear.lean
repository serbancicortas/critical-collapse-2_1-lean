module

public import CriticalCollapse.Proofs.Bnc238.Locality

/-!
# BNC09-00#corrector: linearity of `DΦ₀_X` and of `A`

 (the linearised map is linear in `Y`) and FL-A (`A[F]` is linear in `F`).
Linearity of `D` and `S` on `Δ_J` is the landed `GtCt14.sideD_sub`, `GtCt14.sideS_sub`
(for `C¹` sources).
-/

@[expose] public section

namespace CriticalCollapse.Bnc238

open Set Loc4 Loc4b GtCt14 Abel SmallSet2.Unique

/-- `A[·]` is linear on `Δ_J` for data continuous on `J`. -/
theorem centreA_lin {t₀ δ : ℝ} {F G : ℝ → ℝ} (hF : ContinuousOn F (Icc t₀ (t₀ + δ)))
    (hG : ContinuousOn G (Icc t₀ (t₀ + δ))) (a b : ℝ) :
    EqOn (centreA (fun t => a * F t + b * G t)) (fun q => a * centreA F q + b * centreA G q)
      (deltaJ t₀ δ) := by
  intro p hp
  have ca : Continuous (fun θ : ℝ => p.2 + p.1 * Real.sin θ) := by fun_prop
  have hrange : ∀ θ : ℝ, p.2 + p.1 * Real.sin θ ∈ Icc t₀ (t₀ + δ) := fun θ =>
    Flat.flACm3_argument_mem hp ⟨Real.neg_one_le_sin θ, Real.sin_le_one θ⟩
  have cF : ContinuousOn (fun θ : ℝ => F (p.2 + p.1 * Real.sin θ))
      (uIcc (-(Real.pi / 2)) (Real.pi / 2)) :=
    hF.comp ca.continuousOn (fun θ _ => hrange θ)
  have cG : ContinuousOn (fun θ : ℝ => G (p.2 + p.1 * Real.sin θ))
      (uIcc (-(Real.pi / 2)) (Real.pi / 2)) :=
    hG.comp ca.continuousOn (fun θ _ => hrange θ)
  change Flat.flatA (fun t => a * F t + b * G t) p.2 p.1 =
    a * Flat.flatA F p.2 p.1 + b * Flat.flatA G p.2 p.1
  simp only [Flat.flatA_eq_theta, one_mul]
  rw [intervalIntegral.integral_add (cF.intervalIntegrable.const_mul a)
    (cG.intervalIntegrable.const_mul b), intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul]
  ring

/-- The radial average `R` is linear for `C¹` fields on `Δ_J`. -/
theorem loc4R_sub {t₀ δ : ℝ} (hδ : 0 < δ) {r r' : ℝ × ℝ → ℝ}
    (hr : ContDiffOn ℝ 1 r (deltaJ t₀ δ)) (hr' : ContDiffOn ℝ 1 r' (deltaJ t₀ δ)) :
    EqOn (loc4R t₀ δ (fun p => r p - r' p)) (fun p => loc4R t₀ δ r p - loc4R t₀ δ r' p)
      (deltaJ t₀ δ) := by
  have hu : UniqueDiffOn ℝ (deltaJ t₀ δ) := uniqueDiffOn_deltaJ t₀ hδ
  intro p hp
  have hc : ∀ {f : ℝ × ℝ → ℝ}, ContDiffOn ℝ 1 f (deltaJ t₀ δ) →
      IntervalIntegrable (fun s : ℝ => partialU (deltaJ t₀ δ) f (s * p.1, p.2))
        MeasureTheory.volume 0 1 := by
    intro f hf
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le zero_le_one]
    have hcont : ContinuousOn (partialU (deltaJ t₀ δ) f) (deltaJ t₀ δ) :=
      (Calc.contDiffOn_partialU hu (n := 0) (by simpa using hf)).continuousOn
    exact hcont.comp (by fun_prop : Continuous fun s : ℝ => (s * p.1, p.2)).continuousOn
      (fun s hs => rhoStar_deltaJ t₀ δ p hp s hs)
  unfold loc4R
  beta_reduce
  rw [← intervalIntegral.integral_sub (hc hr) (hc hr')]
  refine intervalIntegral.integral_congr fun s hs => ?_
  rw [uIcc_of_le zero_le_one] at hs
  exact pd_sub hu true (hr.differentiableOn one_ne_zero) (hr'.differentiableOn one_ne_zero)
    (rhoStar_deltaJ t₀ δ p hp s hs)

/-- The linearised sources are `C¹` on `Δ_J` for `X, Y ∈ C³ × C² × C²(Δ_J)` with `R > 0`. -/
theorem linSources_contDiffOn {Λ t₀ δ : ℝ} (hδ : 0 < δ) {X Y : Triple}
    (hX : ContDiffOn ℝ 3 X.1 (deltaJ t₀ δ) ∧ ContDiffOn ℝ 2 X.2.1 (deltaJ t₀ δ) ∧
      ContDiffOn ℝ 2 X.2.2 (deltaJ t₀ δ))
    (hRpos : ∀ p ∈ deltaJ t₀ δ, 0 < loc4R t₀ δ X.1 p)
    (hY : ContDiffOn ℝ 3 Y.1 (deltaJ t₀ δ) ∧ ContDiffOn ℝ 2 Y.2.1 (deltaJ t₀ δ) ∧
      ContDiffOn ℝ 2 Y.2.2 (deltaJ t₀ δ)) :
    ContDiffOn ℝ 1 (linRadiusSource Λ X Y) (deltaJ t₀ δ) ∧
      ContDiffOn ℝ 1 (linLapseSource Λ t₀ δ X Y) (deltaJ t₀ δ) ∧
      ContDiffOn ℝ 1 (linScalarSource t₀ δ X Y) (deltaJ t₀ δ) := by
  have hu : UniqueDiffOn ℝ (deltaJ t₀ δ) := uniqueDiffOn_deltaJ t₀ hδ
  obtain ⟨hr, hω, hφ⟩ := hX
  obtain ⟨hYr, hYω, hYφ⟩ := hY
  have h1 : ∀ {n : ℕ} {f : ℝ × ℝ → ℝ}, ContDiffOn ℝ n f (deltaJ t₀ δ) → 1 ≤ n →
      ContDiffOn ℝ 1 f (deltaJ t₀ δ) := fun hf hn => hf.of_le (by exact_mod_cast hn)
  have pU : ∀ {f : ℝ × ℝ → ℝ}, ContDiffOn ℝ 2 f (deltaJ t₀ δ) →
      ContDiffOn ℝ 1 (partialU (deltaJ t₀ δ) f) (deltaJ t₀ δ) := fun hf =>
    Calc.contDiffOn_partialU hu (n := 1) (by exact_mod_cast hf)
  have pV : ∀ {f : ℝ × ℝ → ℝ}, ContDiffOn ℝ 2 f (deltaJ t₀ δ) →
      ContDiffOn ℝ 1 (partialV (deltaJ t₀ δ) f) (deltaJ t₀ δ) := fun hf =>
    Calc.contDiffOn_partialV hu (n := 1) (by exact_mod_cast hf)
  have hR : ContDiffOn ℝ 2 (loc4R t₀ δ X.1) (deltaJ t₀ δ) := (loc4Prod_R t₀ hδ 2 hr).1
  have hYR : ContDiffOn ℝ 2 (loc4R t₀ δ Y.1) (deltaJ t₀ δ) := (loc4Prod_R t₀ hδ 2 hYr).1
  have hne : ∀ p ∈ deltaJ t₀ δ, loc4R t₀ δ X.1 p ≠ 0 := fun p hp => (hRpos p hp).ne'
  have hR1 := h1 hR (by norm_num)
  have hYR1 := h1 hYR (by norm_num)
  refine ⟨?_, ?_, ?_⟩
  · exact (contDiffOn_const.mul (h1 hω (by norm_num)).exp).mul
      (((h1 hr (by norm_num)).mul (h1 hYω (by norm_num))).add (h1 hYr (by norm_num)))
  · exact (((contDiffOn_const.mul (pV hφ)).mul (pV hYφ)).sub
      ((contDiffOn_const.mul (pU hφ)).mul (pU hYφ))).add
      ((contDiffOn_const.mul (h1 hω (by norm_num)).exp).mul (h1 hYω (by norm_num)))
  · unfold linScalarSource
    exact (((((pV hR).div hR1 hne).mul (pV hYφ)).sub (((pU hR).div hR1 hne).mul (pU hYφ))).sub
      (((pU hφ).mul ((pU hYR).sub (((pU hR).mul hYR1).div hR1 hne))).div hR1 hne)).add
      (((pV hφ).mul ((pV hYR).sub (((pV hR).mul hYR1).div hR1 hne))).div hR1 hne)

/--: `DΦ₀_X` is linear on `Δ_J`:
`DΦ₀_X Y − DΦ₀_X Y′ = DΦ₀_X (Y − Y′)` for `X, Y, Y′ ∈ C³ × C² × C²(Δ_J)`, `R > 0`. -/
theorem linPhi0_sub {Λ t₀ δ : ℝ} (hδ : 0 < δ) {X Y Y' Z : Triple}
    (hX : ContDiffOn ℝ 3 X.1 (deltaJ t₀ δ) ∧ ContDiffOn ℝ 2 X.2.1 (deltaJ t₀ δ) ∧
      ContDiffOn ℝ 2 X.2.2 (deltaJ t₀ δ))
    (hRpos : ∀ p ∈ deltaJ t₀ δ, 0 < loc4R t₀ δ X.1 p)
    (hY : ContDiffOn ℝ 3 Y.1 (deltaJ t₀ δ) ∧ ContDiffOn ℝ 2 Y.2.1 (deltaJ t₀ δ) ∧
      ContDiffOn ℝ 2 Y.2.2 (deltaJ t₀ δ))
    (hY' : ContDiffOn ℝ 3 Y'.1 (deltaJ t₀ δ) ∧ ContDiffOn ℝ 2 Y'.2.1 (deltaJ t₀ δ) ∧
      ContDiffOn ℝ 2 Y'.2.2 (deltaJ t₀ δ))
    (hZ : Z = (fun p => Y.1 p - Y'.1 p, fun p => Y.2.1 p - Y'.2.1 p,
      fun p => Y.2.2 p - Y'.2.2 p)) :
    EqOn (fun p => (linPhi0 Λ t₀ δ X Y).1 p - (linPhi0 Λ t₀ δ X Y').1 p)
        (linPhi0 Λ t₀ δ X Z).1 (deltaJ t₀ δ) ∧
      EqOn (fun p => (linPhi0 Λ t₀ δ X Y).2.1 p - (linPhi0 Λ t₀ δ X Y').2.1 p)
        (linPhi0 Λ t₀ δ X Z).2.1 (deltaJ t₀ δ) ∧
      EqOn (fun p => (linPhi0 Λ t₀ δ X Y).2.2 p - (linPhi0 Λ t₀ δ X Y').2.2 p)
        (linPhi0 Λ t₀ δ X Z).2.2 (deltaJ t₀ δ) := by
  subst hZ
  have hu : UniqueDiffOn ℝ (deltaJ t₀ δ) := uniqueDiffOn_deltaJ t₀ hδ
  obtain ⟨s1, s2, s3⟩ := linSources_contDiffOn (Λ := Λ) hδ hX hRpos hY
  obtain ⟨s1', s2', s3'⟩ := linSources_contDiffOn (Λ := Λ) hδ hX hRpos hY'
  have dφ : DifferentiableOn ℝ Y.2.2 (deltaJ t₀ δ) := hY.2.2.differentiableOn (by norm_num)
  have dφ' : DifferentiableOn ℝ Y'.2.2 (deltaJ t₀ δ) := hY'.2.2.differentiableOn (by norm_num)
  have hRY : ContDiffOn ℝ 2 (loc4R t₀ δ Y.1) (deltaJ t₀ δ) := (loc4Prod_R t₀ hδ 2 hY.1).1
  have hRY' : ContDiffOn ℝ 2 (loc4R t₀ δ Y'.1) (deltaJ t₀ δ) := (loc4Prod_R t₀ hδ 2 hY'.1).1
  have eR := loc4R_sub hδ (hY.1.of_le (by norm_num)) (hY'.1.of_le (by norm_num))
  have e1 : EqOn (fun q => linRadiusSource Λ X Y q - linRadiusSource Λ X Y' q)
      (linRadiusSource Λ X (fun p => Y.1 p - Y'.1 p, fun p => Y.2.1 p - Y'.2.1 p,
        fun p => Y.2.2 p - Y'.2.2 p)) (deltaJ t₀ δ) := fun q _ => by
    simp only [linRadiusSource]; ring
  have e2 : EqOn (fun q => linLapseSource Λ t₀ δ X Y q - linLapseSource Λ t₀ δ X Y' q)
      (linLapseSource Λ t₀ δ X (fun p => Y.1 p - Y'.1 p, fun p => Y.2.1 p - Y'.2.1 p,
        fun p => Y.2.2 p - Y'.2.2 p)) (deltaJ t₀ δ) := fun q hq => by
    have a : partialU (deltaJ t₀ δ) (fun q => Y.2.2 q - Y'.2.2 q) q =
        partialU (deltaJ t₀ δ) Y.2.2 q - partialU (deltaJ t₀ δ) Y'.2.2 q :=
      pd_sub hu true dφ dφ' hq
    have b : partialV (deltaJ t₀ δ) (fun q => Y.2.2 q - Y'.2.2 q) q =
        partialV (deltaJ t₀ δ) Y.2.2 q - partialV (deltaJ t₀ δ) Y'.2.2 q :=
      pd_sub hu false dφ dφ' hq
    simp only [linLapseSource]
    rw [a, b]
    ring
  have e3 : EqOn (fun q => linScalarSource t₀ δ X Y q - linScalarSource t₀ δ X Y' q)
      (linScalarSource t₀ δ X (fun p => Y.1 p - Y'.1 p, fun p => Y.2.1 p - Y'.2.1 p,
        fun p => Y.2.2 p - Y'.2.2 p)) (deltaJ t₀ δ) := fun q hq => by
    have a : partialU (deltaJ t₀ δ) (fun q => Y.2.2 q - Y'.2.2 q) q =
        partialU (deltaJ t₀ δ) Y.2.2 q - partialU (deltaJ t₀ δ) Y'.2.2 q :=
      pd_sub hu true dφ dφ' hq
    have b : partialV (deltaJ t₀ δ) (fun q => Y.2.2 q - Y'.2.2 q) q =
        partialV (deltaJ t₀ δ) Y.2.2 q - partialV (deltaJ t₀ δ) Y'.2.2 q :=
      pd_sub hu false dφ dφ' hq
    have c : partialU (deltaJ t₀ δ) (fun q => loc4R t₀ δ Y.1 q - loc4R t₀ δ Y'.1 q) q =
        partialU (deltaJ t₀ δ) (loc4R t₀ δ Y.1) q - partialU (deltaJ t₀ δ) (loc4R t₀ δ Y'.1) q :=
      pd_sub hu true (hRY.differentiableOn (by norm_num)) (hRY'.differentiableOn (by norm_num)) hq
    have d : partialV (deltaJ t₀ δ) (fun q => loc4R t₀ δ Y.1 q - loc4R t₀ δ Y'.1 q) q =
        partialV (deltaJ t₀ δ) (loc4R t₀ δ Y.1) q - partialV (deltaJ t₀ δ) (loc4R t₀ δ Y'.1) q :=
      pd_sub hu false (hRY.differentiableOn (by norm_num)) (hRY'.differentiableOn (by norm_num)) hq
    have cU := Calc.partialU_congr eR hq
    have cV := Calc.partialV_congr eR hq
    simp only [linScalarSource]
    rw [a, b, cU, cV, c, d, eR hq]
    ring
  refine ⟨fun p hp => ?_, fun p hp => ?_, fun p hp => ?_⟩
  · exact (sideD_sub hδ s1 s1' hp).trans (D1K0.sideD_congr_on (t₀ := t₀) (δ := δ) e1 hp)
  · exact (sideD_sub hδ s2 s2' hp).trans (D1K0.sideD_congr_on (t₀ := t₀) (δ := δ) e2 hp)
  · exact (sideS_sub hδ s3 s3' hp).trans (sideS_congr (t₀ := t₀) (δ := δ) e3 hp)

end CriticalCollapse.Bnc238
