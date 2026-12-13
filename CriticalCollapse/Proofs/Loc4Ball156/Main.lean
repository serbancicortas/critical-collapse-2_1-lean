module

public import CriticalCollapse.Proofs.Loc4Ball156.Radius

/-!
Version 2 of LOC4-BALL uses the GT-CT-14 ball `gtCt14Ball`.
-/

@[expose] public section

namespace CriticalCollapse.Loc4Ball156

open Set Abel Loc4 Loc4b CentreExt SmallSet2.Unique CriticalCollapse.GtCt14 Flat

/-- FL-A, order-exact form: every ordered `Δ_J` partial of `A[F]` of order `j ≤ 2` is bounded
by `|F|_j` (the top-order seminorm of `F` on `J`). -/
theorem centreA_word_le_semi {t₀ δ : ℝ} (hδ : 0 < δ) {F : ℝ → ℝ}
    (hF : ContDiffOn ℝ 2 F (Icc t₀ (t₀ + δ))) (w : List Bool) (hw : w.length ≤ 2) {p : ℝ × ℝ}
    (hp : p ∈ deltaJ t₀ δ) :
    |flatWordDerivative (deltaJ t₀ δ) w (centreA F) p| ≤
      (flatIntervalOrderSemi t₀ δ w.length F).toReal := by
  have hF' : ContDiffOn ℝ w.length F (Icc t₀ (t₀ + δ)) := hF.of_le (by exact_mod_cast hw)
  have hsemi := flACm3_orderSemi_le (t₀ := t₀) w.length hδ hF'
  have h1 : ENNReal.ofReal |flatWordDerivative (deltaJ t₀ δ) w (centreA F) p| ≤
      flatOrderSemi t₀ δ w.length (fun p => flatA F p.2 p.1) := by
    refine le_iSup_of_le w.get (le_iSup_of_le p (le_iSup_of_le hp ?_))
    rw [List.ofFn_get]
    rfl
  exact (ENNReal.ofReal_le_iff_le_toReal (flACm3_intervalOrderSemi_ne_top w.length hδ hF')).1
    (h1.trans hsemi)

/-- `|F|_j ≤ ‖F‖_{C²(J)}` as real numbers (`j ≤ 2`). -/
theorem semi_toReal_le_fC2Norm {t₀ δ : ℝ} (hδ : 0 < δ) {F : ℝ → ℝ}
    (hF : ContDiffOn ℝ 2 F (Icc t₀ (t₀ + δ))) {j : ℕ} (hj : j ≤ 2) :
    (flatIntervalOrderSemi t₀ δ j F).toReal ≤ fC2Norm t₀ δ F := by
  unfold fC2Norm
  exact ENNReal.toReal_mono (flatIntervalCmNorm_two_ne_top hδ hF)
    (le_iSup_of_le (⟨j, by omega⟩ : Fin (2 + 1)) le_rfl)

/-- Core of LOC4-BALL for a nondegenerate interval `0 < δ` (see `loc4Ball`): for `Λ < 0`, `F ∈ C²(J)`,
an admissible radius `M ≥ 4(1 + |Λ| + ‖F‖²_{C²(J)})`, `δ ≤ min(1, (2M)^{-1/2})` and
`X = (r, ω, φ)` in the GT-CT-14 ball `𝔅(M)`, the table of LOC4 §2.2 holds on `Δ_J` (pointwise in
`ρ`, ordered within-`Δ_J` partials, `|·|_j` the top-order seminorm): the `r` rows
`|r|₃ ≤ M, |r|₂ ≤ ρM, |r|₁ ≤ 1+ρ²M/2, |r|₀ ≤ ρ+ρ³M/6 ≤ 1`; the `ω` rows
`|ω|₂ ≤ M, |ω|₁ ≤ ρM, |ω|₀ ≤ ρ²M/2 ≤ Mδ²/8 ≤ 1/16`; the `φ` rows `|φ|_j ≤ |F|_j + 1`
(`j ≤ 2`); `|R-1| ≤ ρ²M/2 ≤ 1/16`, `R ≥ 1/2`, `|Q|₀ ≤ 2` for `R = ∫₀¹ ∂_ρ r(sρ,t) ds`,
`Q = 1/R`; `e^ω < 2`; `r ≥ ρ/2`; `|Λ| ≤ M/4`; and `𝔫₂(X) ≤ M+1`. -/
theorem loc4Ball_pos {Λ t₀ δ M : ℝ} {F : ℝ → ℝ} {X : Triple}
    (_hΛ : Λ < 0) (hδ0 : 0 < δ) (hF : ContDiffOn ℝ 2 F (Icc t₀ (t₀ + δ)))
    (hM : 4 * (1 + |Λ| + fC2Norm t₀ δ F ^ 2) ≤ M)
    (hδ : δ ≤ min 1 (Real.sqrt (2 * M))⁻¹)
    (hX : X ∈ gtCt14Ball Λ t₀ δ F M) :
    -- radius rows
    ((∀ p ∈ deltaJ t₀ δ, ∀ d₁ d₂ d₃ : Bool,
        |pd (deltaJ t₀ δ) d₁ (pd (deltaJ t₀ δ) d₂ (pd (deltaJ t₀ δ) d₃ X.1)) p| ≤ M) ∧
      (∀ p ∈ deltaJ t₀ δ, ∀ d₁ d₂ : Bool,
        |pd (deltaJ t₀ δ) d₁ (pd (deltaJ t₀ δ) d₂ X.1) p| ≤ p.1 * M) ∧
      (∀ p ∈ deltaJ t₀ δ, ∀ d : Bool,
        |pd (deltaJ t₀ δ) d X.1 p| ≤ 1 + p.1 ^ 2 * M / 2) ∧
      (∀ p ∈ deltaJ t₀ δ,
        |X.1 p| ≤ p.1 + p.1 ^ 3 * M / 6 ∧ p.1 + p.1 ^ 3 * M / 6 ≤ 1)) ∧
    -- lapse rows
    ((∀ p ∈ deltaJ t₀ δ, ∀ d₁ d₂ : Bool,
        |pd (deltaJ t₀ δ) d₁ (pd (deltaJ t₀ δ) d₂ X.2.1) p| ≤ M) ∧
      (∀ p ∈ deltaJ t₀ δ, ∀ d : Bool, |pd (deltaJ t₀ δ) d X.2.1 p| ≤ p.1 * M) ∧
      (∀ p ∈ deltaJ t₀ δ, |X.2.1 p| ≤ p.1 ^ 2 * M / 2 ∧
        p.1 ^ 2 * M / 2 ≤ M * δ ^ 2 / 8 ∧ M * δ ^ 2 / 8 ≤ 1 / 16)) ∧
    -- scalar rows
    ((∀ p ∈ deltaJ t₀ δ, |X.2.2 p| ≤ (flatIntervalOrderSemi t₀ δ 0 F).toReal + 1) ∧
      (∀ p ∈ deltaJ t₀ δ, ∀ d : Bool,
        |pd (deltaJ t₀ δ) d X.2.2 p| ≤ (flatIntervalOrderSemi t₀ δ 1 F).toReal + 1) ∧
      (∀ p ∈ deltaJ t₀ δ, ∀ d₁ d₂ : Bool,
        |pd (deltaJ t₀ δ) d₁ (pd (deltaJ t₀ δ) d₂ X.2.2) p| ≤
          (flatIntervalOrderSemi t₀ δ 2 F).toReal + 1)) ∧
    -- R, Q
    (∀ p ∈ deltaJ t₀ δ, |loc4R t₀ δ X.1 p - 1| ≤ p.1 ^ 2 * M / 2 ∧ p.1 ^ 2 * M / 2 ≤ 1 / 16 ∧
      1 / 2 ≤ loc4R t₀ δ X.1 p ∧ |(loc4R t₀ δ X.1 p)⁻¹| ≤ 2) ∧
    -- e^ω, r, Λ
    (∀ p ∈ deltaJ t₀ δ, Real.exp (X.2.1 p) < 2) ∧
    (∀ p ∈ deltaJ t₀ δ, p.1 / 2 ≤ X.1 p) ∧
    |Λ| ≤ M / 4 ∧
    -- 𝔫₂(X) ≤ M + 1
    (1 ≤ M + 1 ∧
      (∀ p ∈ deltaJ t₀ δ, |X.1 p| ≤ M + 1 ∧ (∀ d : Bool, |pd (deltaJ t₀ δ) d X.1 p| ≤ M + 1) ∧
        (∀ d₁ d₂ : Bool, |pd (deltaJ t₀ δ) d₁ (pd (deltaJ t₀ δ) d₂ X.1) p| ≤ M + 1) ∧
        (∀ d₁ d₂ d₃ : Bool,
          |pd (deltaJ t₀ δ) d₁ (pd (deltaJ t₀ δ) d₂ (pd (deltaJ t₀ δ) d₃ X.1)) p| ≤ M + 1)) ∧
      (∀ p ∈ deltaJ t₀ δ, |X.2.1 p| ≤ M + 1 ∧ (∀ d : Bool, |pd (deltaJ t₀ δ) d X.2.1 p| ≤ M + 1) ∧
        (∀ d₁ d₂ : Bool, |pd (deltaJ t₀ δ) d₁ (pd (deltaJ t₀ δ) d₂ X.2.1) p| ≤ M + 1)) ∧
      (∀ p ∈ deltaJ t₀ δ, |X.2.2 p| ≤ M + 1 ∧ (∀ d : Bool, |pd (deltaJ t₀ δ) d X.2.2 p| ≤ M + 1) ∧
        (∀ d₁ d₂ : Bool, |pd (deltaJ t₀ δ) d₁ (pd (deltaJ t₀ δ) d₂ X.2.2) p| ≤ M + 1))) := by
  set D := deltaJ t₀ δ with hD
  set N := fC2Norm t₀ δ F with hN
  have hN0 : 0 ≤ N := fC2Norm_nonneg t₀ δ F
  have hΛ0 : 0 ≤ |Λ| := abs_nonneg Λ
  have hM4 : 4 ≤ M := by nlinarith [sq_nonneg N]
  have hΛM : |Λ| ≤ M / 4 := by nlinarith [sq_nonneg N]
  have hNM : N + 1 ≤ M := by nlinarith [sq_nonneg (N - 1 / 8)]
  have hδ1 : δ ≤ 1 := hδ.trans (min_le_left _ _)
  have hMδ : M * δ ^ 2 ≤ 1 / 2 := by
    have hs : 0 < Real.sqrt (2 * M) := Real.sqrt_pos.2 (by linarith)
    have h2 : δ ≤ (Real.sqrt (2 * M))⁻¹ := hδ.trans (min_le_right _ _)
    have h3 : δ * Real.sqrt (2 * M) ≤ 1 := by
      have := mul_le_mul_of_nonneg_right h2 hs.le
      rwa [inv_mul_cancel₀ hs.ne'] at this
    have h4 : (δ * Real.sqrt (2 * M)) ^ 2 ≤ 1 := by
      have : 0 ≤ δ * Real.sqrt (2 * M) := by positivity
      nlinarith
    rw [mul_pow, Real.sq_sqrt (by linarith)] at h4
    nlinarith
  have hρ : ∀ p ∈ D, 0 ≤ p.1 ∧ p.1 ≤ δ / 2 := fun p hp => ⟨hp.1, hp.2.1⟩
  have hρ2 : ∀ p ∈ D, p.1 ^ 2 * M ≤ M * δ ^ 2 / 4 := by
    intro p hp
    have h1 := hρ p hp
    have : p.1 ^ 2 ≤ δ ^ 2 / 4 := by nlinarith [h1.1, h1.2]
    nlinarith
  obtain ⟨⟨hr, hω, hφ⟩, hG, hB1, hB2, hB3⟩ := hX
  have hu : UniqueDiffOn ℝ D := uniqueDiffOn_deltaJ t₀ hδ0
  -- radius
  have hGr : ∀ t, ((0 : ℝ), t) ∈ D → X.1 (0, t) = 0 ∧ partialU D X.1 (0, t) = 1 ∧
      partialU D (partialU D X.1) (0, t) = 0 := fun t ht =>
    ⟨(hG t ht).1, (hG t ht).2.1, (hG t ht).2.2.1⟩
  obtain ⟨r2, r1, r0⟩ := radius_jet_bounds hδ0 hr hGr hB1
  have hfirst : ∀ q ∈ D, |partialU D X.1 q - 1| ≤ q.1 ^ 2 * M / 2 := by
    intro q hq
    simpa [pd] using r1 q hq true
  have hM0 : 0 ≤ M := by linarith
  have hR := fun p (hp : p ∈ D) => loc4R_sub_one_le hδ0 hr hM0 hfirst hp
  have hr3 : ∀ p ∈ D, |X.1 p| ≤ p.1 + p.1 ^ 3 * M / 6 ∧ p.1 + p.1 ^ 3 * M / 6 ≤ 1 := by
    intro p hp
    have h1 := hρ p hp
    have h0 := r0 p hp
    refine ⟨?_, ?_⟩
    · have := abs_sub_abs_le_abs_sub (X.1 p) p.1
      rw [abs_of_nonneg h1.1] at this
      linarith
    · have := hρ2 p hp
      have h5 : p.1 ^ 3 * M = p.1 * (p.1 ^ 2 * M) := by ring
      nlinarith [h1.1, h1.2]
  have hr1 : ∀ p ∈ D, ∀ d : Bool, |pd D d X.1 p| ≤ 1 + p.1 ^ 2 * M / 2 := by
    intro p hp d
    have h := r1 p hp d
    have := abs_sub_abs_le_abs_sub (pd D d X.1 p) (if d then 1 else 0)
    cases d <;> simp at h this <;> linarith
  -- lapse and scalar via vanishing jets
  obtain ⟨w1, w0⟩ := vanishing_jet_bounds hδ0 hω (K := M)
    (fun t ht => (hG t ht).2.2.2.2.1) (fun t ht => (hG t ht).2.2.2.2.2.1) hB2
  have hA : ContDiffOn ℝ 2 (centreA F) D := (centreA_props hδ0 hF).1
  have hψ : ContDiffOn ℝ 2 (fun q => X.2.2 q - centreA F q) D := hφ.sub hA
  have hdφ : DifferentiableOn ℝ X.2.2 D := hφ.differentiableOn (by norm_num)
  have hdA : DifferentiableOn ℝ (centreA F) D := hA.differentiableOn (by norm_num)
  have hdφ1 : ∀ d : Bool, DifferentiableOn ℝ (pd D d X.2.2) D := fun d =>
    ((contDiffOn_pd hδ0 (n := 1) hφ d)).differentiableOn one_ne_zero
  have hdA1 : ∀ d : Bool, DifferentiableOn ℝ (pd D d (centreA F)) D := fun d =>
    ((contDiffOn_pd hδ0 (n := 1) hA d)).differentiableOn one_ne_zero
  have hψ1 : ∀ p ∈ D, ∀ d : Bool, pd D d (fun q => X.2.2 q - centreA F q) p =
      pd D d X.2.2 p - pd D d (centreA F) p := fun p hp d => pd_sub hδ0 hdφ hdA d hp
  have hψ2 : ∀ p ∈ D, ∀ d₁ d₂ : Bool,
      pd D d₁ (pd D d₂ (fun q => X.2.2 q - centreA F q)) p =
        pd D d₁ (pd D d₂ X.2.2) p - pd D d₁ (pd D d₂ (centreA F)) p := by
    intro p hp d₁ d₂
    rw [pd_congr (pd_sub hδ0 hdφ hdA d₂) d₁ hp]
    exact pd_sub hδ0 (hdφ1 d₂) (hdA1 d₂) d₁ hp
  obtain ⟨v1, v0⟩ := vanishing_jet_bounds hδ0 hψ (K := 1)
    (fun t ht => by
      have := (centreA_props hδ0 hF).2.1 t ht
      simp [(hG t ht).2.2.2.2.2.2.2.1, this.1])
    (fun t ht => by
      have := (centreA_props hδ0 hF).2.1 t ht
      have h := partialU_sub hu hdφ hdA ht
      simp only at h
      rw [h, (hG t ht).2.2.2.2.2.2.2.2.1, this.2]; simp)
    (fun q hq d₁ d₂ => by
      rw [hψ2 q hq d₁ d₂]
      have := hB3 q hq d₁ d₂
      exact this)
  have hFs : ∀ j ≤ 2, (flatIntervalOrderSemi t₀ δ j F).toReal ≤ N :=
    fun j hj => semi_toReal_le_fC2Norm hδ0 hF hj
  have hs0 := fun p (hp : p ∈ D) => centreA_word_le_semi hδ0 hF [] (by simp) hp
  have hs1 := fun (d : Bool) p (hp : p ∈ D) => centreA_word_le_semi hδ0 hF [d] (by simp) hp
  have hs2 := fun (d₁ d₂ : Bool) p (hp : p ∈ D) => centreA_word_le_semi hδ0 hF [d₂, d₁] (by simp) hp
  have hφ0 : ∀ p ∈ D, |X.2.2 p| ≤ (flatIntervalOrderSemi t₀ δ 0 F).toReal + 1 := by
    intro p hp
    have h1 := hs0 p hp
    have h2 := v0 p hp
    simp only [flatWordDerivative, List.length_nil] at h1
    have h3 := hρ p hp
    have h4 : p.1 ^ 2 ≤ 1 := by nlinarith
    have : |X.2.2 p| ≤ |centreA F p| + |X.2.2 p - centreA F p| := by
      have := abs_add_le (centreA F p) (X.2.2 p - centreA F p)
      simpa using this
    linarith
  have hφ1 : ∀ p ∈ D, ∀ d : Bool,
      |pd D d X.2.2 p| ≤ (flatIntervalOrderSemi t₀ δ 1 F).toReal + 1 := by
    intro p hp d
    have h1 := hs1 d p hp
    have h2 := v1 p hp d
    rw [hψ1 p hp d] at h2
    have h3 := hρ p hp
    have h1' : |pd D d (centreA F) p| ≤ (flatIntervalOrderSemi t₀ δ 1 F).toReal := by
      cases d <;> exact h1
    have : |pd D d X.2.2 p| ≤ |pd D d (centreA F) p| +
        |pd D d X.2.2 p - pd D d (centreA F) p| := by
      have := abs_add_le (pd D d (centreA F) p) (pd D d X.2.2 p - pd D d (centreA F) p)
      simpa using this
    nlinarith
  have hφ2 : ∀ p ∈ D, ∀ d₁ d₂ : Bool,
      |pd D d₁ (pd D d₂ X.2.2) p| ≤ (flatIntervalOrderSemi t₀ δ 2 F).toReal + 1 := by
    intro p hp d₁ d₂
    have h1 := hs2 d₁ d₂ p hp
    have h2 := hB3 p hp d₁ d₂
    have h1' : |pd D d₁ (pd D d₂ (centreA F)) p| ≤
        (flatIntervalOrderSemi t₀ δ 2 F).toReal := by
      cases d₁ <;> cases d₂ <;> exact h1
    have := abs_add_le (pd D d₁ (pd D d₂ (centreA F)) p)
      (pd D d₁ (pd D d₂ X.2.2) p - pd D d₁ (pd D d₂ (centreA F)) p)
    simp only [add_sub_cancel] at this
    linarith
  -- radius lower bound
  have hrad : ∀ p ∈ D, p.1 / 2 ≤ X.1 p := fun p hp =>
    radius_ge_half hδ0 hr (fun t ht => hGr t ht)
      (fun q hq => by simpa [pd] using hB1 q hq true true true) (by linarith) hp
  -- ω small
  have hωs : ∀ p ∈ D, |X.2.1 p| ≤ p.1 ^ 2 * M / 2 ∧
      p.1 ^ 2 * M / 2 ≤ M * δ ^ 2 / 8 ∧ M * δ ^ 2 / 8 ≤ 1 / 16 := by
    intro p hp
    have := w0 p hp
    have h5 := hρ2 p hp
    refine ⟨by linarith, by linarith, by linarith⟩
  refine ⟨⟨hB1, r2, hr1, hr3⟩, ⟨hB2, fun p hp d => by simpa [mul_comm] using w1 p hp d, hωs⟩,
    ⟨hφ0, hφ1, hφ2⟩, ?_, ?_, hrad, hΛM, ?_⟩
  · intro p hp
    have h1 := hR p hp
    have h5 := hρ2 p hp
    have hsq : p.1 ^ 2 * M / 2 ≤ 1 / 16 := by linarith
    have hR1 : 1 / 2 ≤ loc4R t₀ δ X.1 p := by
      have := (abs_le.mp h1).1
      linarith
    refine ⟨h1, hsq, hR1, ?_⟩
    rw [abs_of_pos (inv_pos.2 (by linarith))]
    have : (loc4R t₀ δ X.1 p)⁻¹ ≤ (1 / 2)⁻¹ := inv_anti₀ (by norm_num) hR1
    linarith
  · intro p hp
    have h1 := hωs p hp
    have h2 : X.2.1 p ≤ 1 / 16 := by linarith [(abs_le.mp h1.1).2]
    have h3 : Real.exp (-X.2.1 p) ≥ 1 - X.2.1 p := by
      have := Real.add_one_le_exp (-X.2.1 p)
      linarith
    have h4 : Real.exp (X.2.1 p) * Real.exp (-X.2.1 p) = 1 := by
      rw [← Real.exp_add]; simp
    have h5 : 0 < Real.exp (X.2.1 p) := Real.exp_pos _
    nlinarith
  · refine ⟨by linarith, ?_, ?_, ?_⟩
    · intro p hp
      have h5 := hρ2 p hp
      have h1 := hρ p hp
      refine ⟨by linarith [hr3 p hp], fun d => ?_, fun d₁ d₂ => ?_, fun d₁ d₂ d₃ => ?_⟩
      · have := hr1 p hp d
        linarith
      · have := r2 p hp d₁ d₂
        nlinarith
      · linarith [hB1 p hp d₁ d₂ d₃]
    · intro p hp
      have h5 := hρ2 p hp
      have h1 := hρ p hp
      have hs := hωs p hp
      refine ⟨by linarith [hs.1, hs.2.1, hs.2.2], fun d => ?_, fun d₁ d₂ => ?_⟩
      · have := w1 p hp d
        nlinarith
      · linarith [hB2 p hp d₁ d₂]
    · intro p hp
      have a0 := hFs 0 (by norm_num)
      have a1 := hFs 1 (by norm_num)
      have a2 := hFs 2 (by norm_num)
      refine ⟨by linarith [hφ0 p hp], fun d => ?_, fun d₁ d₂ => ?_⟩
      · linarith [hφ1 p hp d]
      · linarith [hφ2 p hp d₁ d₂]

/-- Graph node LOC4-BALL (contract version 2):
for `Λ < 0`, `F ∈ C²(J)` (`J = [t₀, t₀+δ]`), an admissible radius
`M ≥ 4(1 + |Λ| + ‖F‖²_{C²(J)})`, `δ ≤ min(1, (2M)^{-1/2})` and `X = (r, ω, φ)` in the GT-CT-14
ball `𝔅(M)`, the table of LOC4 §2.2 holds on `Δ_J` (pointwise in `ρ`, ordered within-`Δ_J`
partials, `|·|_j` the top-order seminorm): the `r` rows
`|r|₃ ≤ M, |r|₂ ≤ ρM, |r|₁ ≤ 1+ρ²M/2, |r|₀ ≤ ρ+ρ³M/6 ≤ 1`; the `ω` rows
`|ω|₂ ≤ M, |ω|₁ ≤ ρM, |ω|₀ ≤ ρ²M/2 ≤ Mδ²/8 ≤ 1/16`; the `φ` rows `|φ|_j ≤ |F|_j + 1`
(`j ≤ 2`); `|R-1| ≤ ρ²M/2 ≤ 1/16`, `R ≥ 1/2`, `|Q|₀ ≤ 2` for `R = ∫₀¹ ∂_ρ r(sρ,t) ds`,
`Q = 1/R`; `e^ω < 2`; `r ≥ ρ/2`; `|Λ| ≤ M/4`; and `𝔫₂(X) ≤ M+1`. No hypothesis `0 < δ` is
assumed: for `δ ≤ 0` the ball is empty or `Δ_J` is empty. -/
theorem loc4Ball {Λ t₀ δ M : ℝ} {F : ℝ → ℝ} {X : Triple}
    (hΛ : Λ < 0) (hF : ContDiffOn ℝ 2 F (Icc t₀ (t₀ + δ)))
    (hM : 4 * (1 + |Λ| + fC2Norm t₀ δ F ^ 2) ≤ M)
    (hδ : δ ≤ min 1 (Real.sqrt (2 * M))⁻¹)
    (hX : X ∈ gtCt14Ball Λ t₀ δ F M) :
    -- radius rows
    ((∀ p ∈ deltaJ t₀ δ, ∀ d₁ d₂ d₃ : Bool,
        |pd (deltaJ t₀ δ) d₁ (pd (deltaJ t₀ δ) d₂ (pd (deltaJ t₀ δ) d₃ X.1)) p| ≤ M) ∧
      (∀ p ∈ deltaJ t₀ δ, ∀ d₁ d₂ : Bool,
        |pd (deltaJ t₀ δ) d₁ (pd (deltaJ t₀ δ) d₂ X.1) p| ≤ p.1 * M) ∧
      (∀ p ∈ deltaJ t₀ δ, ∀ d : Bool,
        |pd (deltaJ t₀ δ) d X.1 p| ≤ 1 + p.1 ^ 2 * M / 2) ∧
      (∀ p ∈ deltaJ t₀ δ,
        |X.1 p| ≤ p.1 + p.1 ^ 3 * M / 6 ∧ p.1 + p.1 ^ 3 * M / 6 ≤ 1)) ∧
    -- lapse rows
    ((∀ p ∈ deltaJ t₀ δ, ∀ d₁ d₂ : Bool,
        |pd (deltaJ t₀ δ) d₁ (pd (deltaJ t₀ δ) d₂ X.2.1) p| ≤ M) ∧
      (∀ p ∈ deltaJ t₀ δ, ∀ d : Bool, |pd (deltaJ t₀ δ) d X.2.1 p| ≤ p.1 * M) ∧
      (∀ p ∈ deltaJ t₀ δ, |X.2.1 p| ≤ p.1 ^ 2 * M / 2 ∧
        p.1 ^ 2 * M / 2 ≤ M * δ ^ 2 / 8 ∧ M * δ ^ 2 / 8 ≤ 1 / 16)) ∧
    -- scalar rows
    ((∀ p ∈ deltaJ t₀ δ, |X.2.2 p| ≤ (flatIntervalOrderSemi t₀ δ 0 F).toReal + 1) ∧
      (∀ p ∈ deltaJ t₀ δ, ∀ d : Bool,
        |pd (deltaJ t₀ δ) d X.2.2 p| ≤ (flatIntervalOrderSemi t₀ δ 1 F).toReal + 1) ∧
      (∀ p ∈ deltaJ t₀ δ, ∀ d₁ d₂ : Bool,
        |pd (deltaJ t₀ δ) d₁ (pd (deltaJ t₀ δ) d₂ X.2.2) p| ≤
          (flatIntervalOrderSemi t₀ δ 2 F).toReal + 1)) ∧
    -- R, Q
    (∀ p ∈ deltaJ t₀ δ, |loc4R t₀ δ X.1 p - 1| ≤ p.1 ^ 2 * M / 2 ∧ p.1 ^ 2 * M / 2 ≤ 1 / 16 ∧
      1 / 2 ≤ loc4R t₀ δ X.1 p ∧ |(loc4R t₀ δ X.1 p)⁻¹| ≤ 2) ∧
    -- e^ω, r, Λ
    (∀ p ∈ deltaJ t₀ δ, Real.exp (X.2.1 p) < 2) ∧
    (∀ p ∈ deltaJ t₀ δ, p.1 / 2 ≤ X.1 p) ∧
    |Λ| ≤ M / 4 ∧
    -- 𝔫₂(X) ≤ M + 1
    (1 ≤ M + 1 ∧
      (∀ p ∈ deltaJ t₀ δ, |X.1 p| ≤ M + 1 ∧ (∀ d : Bool, |pd (deltaJ t₀ δ) d X.1 p| ≤ M + 1) ∧
        (∀ d₁ d₂ : Bool, |pd (deltaJ t₀ δ) d₁ (pd (deltaJ t₀ δ) d₂ X.1) p| ≤ M + 1) ∧
        (∀ d₁ d₂ d₃ : Bool,
          |pd (deltaJ t₀ δ) d₁ (pd (deltaJ t₀ δ) d₂ (pd (deltaJ t₀ δ) d₃ X.1)) p| ≤ M + 1)) ∧
      (∀ p ∈ deltaJ t₀ δ, |X.2.1 p| ≤ M + 1 ∧ (∀ d : Bool, |pd (deltaJ t₀ δ) d X.2.1 p| ≤ M + 1) ∧
        (∀ d₁ d₂ : Bool, |pd (deltaJ t₀ δ) d₁ (pd (deltaJ t₀ δ) d₂ X.2.1) p| ≤ M + 1)) ∧
      (∀ p ∈ deltaJ t₀ δ, |X.2.2 p| ≤ M + 1 ∧ (∀ d : Bool, |pd (deltaJ t₀ δ) d X.2.2 p| ≤ M + 1) ∧
        (∀ d₁ d₂ : Bool, |pd (deltaJ t₀ δ) d₁ (pd (deltaJ t₀ δ) d₂ X.2.2) p| ≤ M + 1))) := by
  by_cases hδ0 : 0 < δ
  · exact loc4Ball_pos hΛ hδ0 hF hM hδ hX
  · have hM4 : 4 ≤ M := by nlinarith [sq_nonneg (fC2Norm t₀ δ F), abs_nonneg Λ]
    have hΛM : |Λ| ≤ M / 4 := by nlinarith [sq_nonneg (fC2Norm t₀ δ F)]
    have hpt : ∀ p ∈ deltaJ t₀ δ, p = ((0 : ℝ), t₀) ∧ δ = 0 := by
      intro p hp
      have h1 := hp.1; have h2 := hp.2.1; have h3 := hp.2.2.1; have h4 := hp.2.2.2
      push Not at hδ0
      have hδ' : δ = 0 := by linarith
      refine ⟨Prod.ext (by simp; linarith) (by simp; linarith), hδ'⟩
    by_cases hne : ∃ p, p ∈ deltaJ t₀ δ
    · exfalso
      obtain ⟨p, hp⟩ := hne
      obtain ⟨hpe, hδ'⟩ := hpt p hp
      have hmem : ((0 : ℝ), t₀) ∈ deltaJ t₀ δ := hpe ▸ hp
      have hone := (hX.2.1 t₀ hmem).2.1
      have hacc : ¬ AccPt ((0 : ℝ), t₀) (Filter.principal (deltaJ t₀ δ)) := by
        rw [accPt_principal_iff_nhdsWithin]
        have : deltaJ t₀ δ \ {((0 : ℝ), t₀)} = ∅ := by
          ext q
          simp only [mem_sdiff, mem_singleton_iff, mem_empty_iff_false, iff_false, not_and,
            not_not]
          intro hq
          exact (hpt q hq).1
        simp [this]
      have : partialU (deltaJ t₀ δ) X.1 ((0 : ℝ), t₀) = 0 := by
        simp [partialU, fderivWithin_zero_of_not_accPt hacc]
      rw [this] at hone
      norm_num at hone
    · push Not at hne
      have hE : ∀ p, p ∉ deltaJ t₀ δ := fun p hp => hne p hp
      refine ⟨⟨fun p hp => absurd hp (hE p), fun p hp => absurd hp (hE p),
        fun p hp => absurd hp (hE p), fun p hp => absurd hp (hE p)⟩,
        ⟨fun p hp => absurd hp (hE p), fun p hp => absurd hp (hE p),
          fun p hp => absurd hp (hE p)⟩,
        ⟨fun p hp => absurd hp (hE p), fun p hp => absurd hp (hE p),
          fun p hp => absurd hp (hE p)⟩,
        fun p hp => absurd hp (hE p), fun p hp => absurd hp (hE p),
        fun p hp => absurd hp (hE p), hΛM, by linarith,
        ⟨fun p hp => absurd hp (hE p), fun p hp => absurd hp (hE p),
          fun p hp => absurd hp (hE p)⟩⟩

end CriticalCollapse.Loc4Ball156
