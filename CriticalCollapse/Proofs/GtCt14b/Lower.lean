module

public import CriticalCollapse.Proofs.GtCt14b.Ball

/-!
# GT-CT-14, step 1: lower orders of a difference are controlled by `ρ` × the top order

: two elements of `𝔅` have `Δr` vanishing on Γ to order 3 and
`Δω, Δφ` to order 2, so, integrating in `ρ` from Γ, the lower-order partials are bounded by `ρ`
times the top-order ones. Here: (a) `radial_bound`, `|f| ≤ Kρ` for `f` vanishing on Γ with
`|∂_ρ f| ≤ K`; (b) `jetDist_succ_of_vanish`, the inductive step; (c) `tripleDist_of_top`: for
two triples with the Γ-conditions, top-order bounds `η` of the differences give the whole
`C³ × C² × C²` distance `η` (when `δ ≤ 2`, i.e. `ρ ≤ 1`).
-/

@[expose] public section

namespace CriticalCollapse.GtCt14

open Set Filter Topology Abel Loc4 Loc4b S0R

theorem partialU_zero_fun (D : Set (ℝ × ℝ)) : partialU D (fun _ => (0 : ℝ)) = fun _ => 0 := by
  funext p; simp [partialU]

theorem partialV_zero_fun (D : Set (ℝ × ℝ)) : partialV D (fun _ => (0 : ℝ)) = fun _ => 0 := by
  funext p; simp [partialV]

theorem jetDist_zero_succ {D : Set (ℝ × ℝ)} {n : ℕ} {h : ℝ × ℝ → ℝ} {η : ℝ} :
    JetDist (n + 1) D h (fun _ => 0) η ↔ (∀ p ∈ D, |h p| ≤ η) ∧
      JetDist n D (partialU D h) (fun _ => 0) η ∧ JetDist n D (partialV D h) (fun _ => 0) η := by
  simp only [JetDist, partialU_zero_fun, partialV_zero_fun, sub_zero]

/-- `JetDist` only sees values on the carrier. -/
theorem JetDist.congr {D : Set (ℝ × ℝ)} :
    ∀ {n : ℕ} {f f' g g' : ℝ × ℝ → ℝ} {ε : ℝ}, EqOn f f' D → EqOn g g' D →
      JetDist n D f g ε → JetDist n D f' g' ε
  | 0, _, _, _, _, _, hf, hg, h => fun p hp => by rw [← hf hp, ← hg hp]; exact h p hp
  | _ + 1, _, _, _, _, _, hf, hg, h =>
      ⟨fun p hp => by rw [← hf hp, ← hg hp]; exact h.1 p hp,
        JetDist.congr (fun _ hx => Calc.partialU_congr hf hx)
          (fun _ hx => Calc.partialU_congr hg hx) h.2.1,
        JetDist.congr (fun _ hx => Calc.partialV_congr hf hx)
          (fun _ hx => Calc.partialV_congr hg hx) h.2.2⟩

/-- `JetDist n D f g ε` from the bounds of the difference `f − g` (both `Cⁿ`). -/
theorem jetDist_of_sub {D : Set (ℝ × ℝ)} (hu : UniqueDiffOn ℝ D) :
    ∀ {n : ℕ} {f g : ℝ × ℝ → ℝ} {ε : ℝ}, ContDiffOn ℝ n f D → ContDiffOn ℝ n g D →
      JetDist n D (fun q => f q - g q) (fun _ => 0) ε → JetDist n D f g ε
  | 0, _, _, _, _, _, h => fun p hp => by simpa using h p hp
  | n + 1, f, g, ε, hf, hg, h => by
      rw [jetDist_zero_succ] at h
      have hfd : DifferentiableOn ℝ f D := hf.differentiableOn (by simp)
      have hgd : DifferentiableOn ℝ g D := hg.differentiableOn (by simp)
      refine ⟨fun p hp => h.1 p hp, ?_, ?_⟩
      · exact jetDist_of_sub hu (Calc.contDiffOn_partialU hu hf) (Calc.contDiffOn_partialU hu hg)
          (h.2.1.congr (partialU_sub hu hfd hgd) (fun _ _ => rfl))
      · exact jetDist_of_sub hu (Calc.contDiffOn_partialV hu hf) (Calc.contDiffOn_partialV hu hg)
          (h.2.2.congr (partialV_sub hu hfd hgd) (fun _ _ => rfl))

/-- The bounds of the difference `f − g` from `JetDist n D f g ε` (both `Cⁿ`). -/
theorem jetDist_sub {D : Set (ℝ × ℝ)} (hu : UniqueDiffOn ℝ D) :
    ∀ {n : ℕ} {f g : ℝ × ℝ → ℝ} {ε : ℝ}, ContDiffOn ℝ n f D → ContDiffOn ℝ n g D →
      JetDist n D f g ε → JetDist n D (fun q => f q - g q) (fun _ => 0) ε
  | 0, _, _, _, _, _, h => fun p hp => by simpa using h p hp
  | n + 1, f, g, ε, hf, hg, h => by
      rw [jetDist_zero_succ]
      have hfd : DifferentiableOn ℝ f D := hf.differentiableOn (by simp)
      have hgd : DifferentiableOn ℝ g D := hg.differentiableOn (by simp)
      refine ⟨fun p hp => h.1 p hp, ?_, ?_⟩
      · exact (jetDist_sub hu (Calc.contDiffOn_partialU hu hf) (Calc.contDiffOn_partialU hu hg)
          h.2.1).congr (fun p hp => (partialU_sub hu hfd hgd hp).symm) (fun _ _ => rfl)
      · exact (jetDist_sub hu (Calc.contDiffOn_partialV hu hf) (Calc.contDiffOn_partialV hu hg)
          h.2.2).congr (fun p hp => (partialV_sub hu hfd hgd hp).symm) (fun _ _ => rfl)

/-- (integrating in `ρ` from Γ): if `f ∈ C¹(Δ_J)` vanishes on Γ and
`|∂_ρ f| ≤ K` on `Δ_J`, then `|f(ρ,t)| ≤ Kρ`. -/
theorem radial_bound {t₀ δ K : ℝ} (hδ : 0 < δ) {f : ℝ × ℝ → ℝ}
    (hf : ContDiffOn ℝ 1 f (deltaJ t₀ δ))
    (h0 : ∀ t, ((0 : ℝ), t) ∈ deltaJ t₀ δ → f (0, t) = 0)
    (hK : ∀ q ∈ deltaJ t₀ δ, |partialU (deltaJ t₀ δ) f q| ≤ K) {p : ℝ × ℝ}
    (hp : p ∈ deltaJ t₀ δ) : |f p| ≤ K * p.1 := by
  have hprim := radial_primitive hδ hf h0 hp
  change f p = p.1 * avgI 0 (partialU (deltaJ t₀ δ) f) p at hprim
  rw [hprim, abs_mul, abs_of_nonneg hp.1, mul_comm K]
  apply mul_le_mul_of_nonneg_left _ hp.1
  unfold avgI
  have hb := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := 1) (C := K)
    (f := fun s => s ^ 0 * partialU (deltaJ t₀ δ) f (scaleRho s p)) (fun s hs => by
      have hs' : s ∈ Icc (0 : ℝ) 1 := mem_Icc_of_mem_uIoc (by simpa using hs)
      simpa [Real.norm_eq_abs] using hK _ (rhoStar_deltaJ t₀ δ p hp s hs'))
  simpa [Real.norm_eq_abs] using hb

/-- Inductive step of L.341–342: `h ∈ C¹` vanishing on Γ whose first partials are within `η`
(to order `n`) of zero is within `η` of zero to order `n + 1`, when `δ ≤ 2`. -/
theorem jetDist_succ_of_vanish {t₀ δ η : ℝ} (hδ : 0 < δ) (hδ2 : δ ≤ 2) {n : ℕ}
    {h : ℝ × ℝ → ℝ} (hh : ContDiffOn ℝ 1 h (deltaJ t₀ δ))
    (h0 : ∀ t, ((0 : ℝ), t) ∈ deltaJ t₀ δ → h (0, t) = 0)
    (hU : JetDist n (deltaJ t₀ δ) (partialU (deltaJ t₀ δ) h) (fun _ => 0) η)
    (hV : JetDist n (deltaJ t₀ δ) (partialV (deltaJ t₀ δ) h) (fun _ => 0) η) :
    JetDist (n + 1) (deltaJ t₀ δ) h (fun _ => 0) η := by
  rw [jetDist_zero_succ]
  refine ⟨fun p hp => ?_, hU, hV⟩
  have hb := radial_bound hδ hh h0 (fun q hq => by simpa using hU.zero q hq) hp
  have hη : 0 ≤ η := (abs_nonneg _).trans (by simpa using hU.zero p hp)
  have hρ : p.1 ≤ 1 := by linarith [hp.2.1]
  nlinarith [hp.1]

/-- The order-0 step: top-order bounds are `JetDist 0`. -/
theorem jetDist_zero_of_bound {D : Set (ℝ × ℝ)} {h : ℝ × ℝ → ℝ} {η : ℝ}
    (hb : ∀ p ∈ D, |h p| ≤ η) : JetDist 0 D h (fun _ => 0) η := fun p hp => by simpa using hb p hp

/-- A `C²` function vanishing with its `ρ`-derivative on Γ, with all ordered second partials
bounded by `η`, is within `η` of zero in `C²(Δ_J)` (L.342, `δ ≤ 2`). -/
theorem jetDist2_of_top {t₀ δ η : ℝ} (hδ : 0 < δ) (hδ2 : δ ≤ 2) {h : ℝ × ℝ → ℝ}
    (hh : ContDiffOn ℝ 2 h (deltaJ t₀ δ))
    (h0 : ∀ t, ((0 : ℝ), t) ∈ deltaJ t₀ δ → h (0, t) = 0 ∧ partialU (deltaJ t₀ δ) h (0, t) = 0)
    (htop : ∀ p ∈ deltaJ t₀ δ, ∀ d₁ d₂ : Bool,
      |pd (deltaJ t₀ δ) d₁ (pd (deltaJ t₀ δ) d₂ h) p| ≤ η) :
    JetDist 2 (deltaJ t₀ δ) h (fun _ => 0) η := by
  set D := deltaJ t₀ δ with hD
  have hu : UniqueDiffOn ℝ D := uniqueDiffOn_deltaJ t₀ hδ
  have hU1 : ContDiffOn ℝ 1 (partialU D h) D := Calc.contDiffOn_partialU hu hh
  have hV1 : ContDiffOn ℝ 1 (partialV D h) D := Calc.contDiffOn_partialV hu hh
  have hV0 : ∀ t, ((0 : ℝ), t) ∈ D → partialV D h (0, t) = 0 := fun t ht =>
    centre_tangent_zero hδ (hh.differentiableOn two_ne_zero) (fun t' ht' => (h0 t' ht').1) ht
  refine jetDist_succ_of_vanish hδ hδ2 (hh.of_le (by norm_num)) (fun t ht => (h0 t ht).1) ?_ ?_
  · refine jetDist_succ_of_vanish hδ hδ2 hU1 (fun t ht => (h0 t ht).2) ?_ ?_
    · exact jetDist_zero_of_bound fun p hp => by simpa [pd] using htop p hp true true
    · exact jetDist_zero_of_bound fun p hp => by simpa [pd] using htop p hp false true
  · refine jetDist_succ_of_vanish hδ hδ2 hV1 hV0 ?_ ?_
    · exact jetDist_zero_of_bound fun p hp => by simpa [pd] using htop p hp true false
    · exact jetDist_zero_of_bound fun p hp => by simpa [pd] using htop p hp false false

/-- A `C³` function vanishing with its first two `ρ`-derivatives on Γ, with all ordered third
partials bounded by `η`, is within `η` of zero in `C³(Δ_J)` (L.341, `δ ≤ 2`). -/
theorem jetDist3_of_top {t₀ δ η : ℝ} (hδ : 0 < δ) (hδ2 : δ ≤ 2) {h : ℝ × ℝ → ℝ}
    (hh : ContDiffOn ℝ 3 h (deltaJ t₀ δ))
    (h0 : ∀ t, ((0 : ℝ), t) ∈ deltaJ t₀ δ → h (0, t) = 0 ∧ partialU (deltaJ t₀ δ) h (0, t) = 0 ∧
      partialU (deltaJ t₀ δ) (partialU (deltaJ t₀ δ) h) (0, t) = 0)
    (htop : ∀ p ∈ deltaJ t₀ δ, ∀ d₁ d₂ d₃ : Bool,
      |pd (deltaJ t₀ δ) d₁ (pd (deltaJ t₀ δ) d₂ (pd (deltaJ t₀ δ) d₃ h)) p| ≤ η) :
    JetDist 3 (deltaJ t₀ δ) h (fun _ => 0) η := by
  set D := deltaJ t₀ δ with hD
  have hu : UniqueDiffOn ℝ D := uniqueDiffOn_deltaJ t₀ hδ
  have hcl : D ⊆ closure (interior D) := subset_closure_interior_deltaJ t₀ hδ
  have hU2 : ContDiffOn ℝ 2 (partialU D h) D := Calc.contDiffOn_partialU hu hh
  have hV2 : ContDiffOn ℝ 2 (partialV D h) D := Calc.contDiffOn_partialV hu hh
  have hV0 : ∀ t, ((0 : ℝ), t) ∈ D → partialV D h (0, t) = 0 := fun t ht =>
    centre_tangent_zero hδ (hh.differentiableOn (by norm_num)) (fun t' ht' => (h0 t' ht').1) ht
  have hVU0 : ∀ t, ((0 : ℝ), t) ∈ D → partialV D (partialU D h) (0, t) = 0 := fun t ht =>
    centre_tangent_zero hδ (hU2.differentiableOn two_ne_zero) (fun t' ht' => (h0 t' ht').2.1) ht
  have hUV0 : ∀ t, ((0 : ℝ), t) ∈ D → partialU D (partialV D h) (0, t) = 0 := fun t ht => by
    rw [← Calc.partialV_partialU_comm hu hcl (hh.of_le (by norm_num)) ht]
    exact hVU0 t ht
  have hVV0 : ∀ t, ((0 : ℝ), t) ∈ D → partialV D (partialV D h) (0, t) = 0 := fun t ht =>
    centre_tangent_zero hδ (hV2.differentiableOn two_ne_zero) hV0 ht
  refine jetDist_succ_of_vanish hδ hδ2 (hh.of_le (by norm_num)) (fun t ht => (h0 t ht).1) ?_ ?_
  · refine jetDist2_of_top hδ hδ2 hU2 (fun t ht => ⟨(h0 t ht).2.1, (h0 t ht).2.2⟩) ?_
    intro p hp d₁ d₂
    simpa [pd] using htop p hp d₁ d₂ true
  · refine jetDist2_of_top hδ hδ2 hV2 (fun t ht => ⟨hV0 t ht, hUV0 t ht⟩) ?_
    intro p hp d₁ d₂
    simpa [pd] using htop p hp d₁ d₂ false

/--: for two triples in `C³ × C² × C²(Δ_J)` with the Γ-conditions
of the ball, top-order bounds `η` on the differences (every ordered partial of order 3 for `Δr`,
of order 2 for `Δω, Δφ`) give the whole `C³ × C² × C²` distance `η`, when `δ ≤ 2`. -/
theorem tripleDist_of_top {Λ t₀ δ η : ℝ} {F : ℝ → ℝ} (hδ : 0 < δ) (hδ2 : δ ≤ 2) {X Y : Triple}
    (hX : ContDiffOn ℝ 3 X.1 (deltaJ t₀ δ) ∧ ContDiffOn ℝ 2 X.2.1 (deltaJ t₀ δ) ∧
      ContDiffOn ℝ 2 X.2.2 (deltaJ t₀ δ))
    (hY : ContDiffOn ℝ 3 Y.1 (deltaJ t₀ δ) ∧ ContDiffOn ℝ 2 Y.2.1 (deltaJ t₀ δ) ∧
      ContDiffOn ℝ 2 Y.2.2 (deltaJ t₀ δ))
    (hGX : BallGamma Λ t₀ δ F X) (hGY : BallGamma Λ t₀ δ F Y)
    (h1 : ∀ p ∈ deltaJ t₀ δ, ∀ d₁ d₂ d₃ : Bool,
      |pd (deltaJ t₀ δ) d₁ (pd (deltaJ t₀ δ) d₂ (pd (deltaJ t₀ δ) d₃
        (fun q => X.1 q - Y.1 q))) p| ≤ η)
    (h2 : ∀ p ∈ deltaJ t₀ δ, ∀ d₁ d₂ : Bool,
      |pd (deltaJ t₀ δ) d₁ (pd (deltaJ t₀ δ) d₂ (fun q => X.2.1 q - Y.2.1 q)) p| ≤ η)
    (h3 : ∀ p ∈ deltaJ t₀ δ, ∀ d₁ d₂ : Bool,
      |pd (deltaJ t₀ δ) d₁ (pd (deltaJ t₀ δ) d₂ (fun q => X.2.2 q - Y.2.2 q)) p| ≤ η) :
    TripleDist (deltaJ t₀ δ) X Y η := by
  have hu : UniqueDiffOn ℝ (deltaJ t₀ δ) := uniqueDiffOn_deltaJ t₀ hδ
  obtain ⟨hXr, hXw, hXf⟩ := hX
  obtain ⟨hYr, hYw, hYf⟩ := hY
  have dXr := hXr.differentiableOn (by norm_num)
  have dYr := hYr.differentiableOn (by norm_num)
  have dXw := hXw.differentiableOn (by norm_num)
  have dYw := hYw.differentiableOn (by norm_num)
  have dXf := hXf.differentiableOn (by norm_num)
  have dYf := hYf.differentiableOn (by norm_num)
  have dXr1 := (Calc.contDiffOn_partialU (n := 2) hu hXr).differentiableOn (by norm_num)
  have dYr1 := (Calc.contDiffOn_partialU (n := 2) hu hYr).differentiableOn (by norm_num)
  refine ⟨jetDist_of_sub hu hXr hYr (jetDist3_of_top hδ hδ2 (hXr.sub hYr) (fun t ht => ?_) h1),
    jetDist_of_sub hu hXw hYw (jetDist2_of_top hδ hδ2 (hXw.sub hYw) (fun t ht => ?_) h2),
    jetDist_of_sub hu hXf hYf (jetDist2_of_top hδ hδ2 (hXf.sub hYf) (fun t ht => ?_) h3)⟩
  · have gX := hGX t ht
    have gY := hGY t ht
    have e1 := partialU_sub hu dXr dYr ht
    have e2 : partialU (deltaJ t₀ δ) (partialU (deltaJ t₀ δ) (fun q => X.1 q - Y.1 q)) (0, t) =
        partialU (deltaJ t₀ δ) (partialU (deltaJ t₀ δ) X.1) (0, t) - partialU (deltaJ t₀ δ) (partialU (deltaJ t₀ δ) Y.1) (0, t) := by
      rw [Calc.partialU_congr (partialU_sub hu dXr dYr) ht]
      exact partialU_sub hu dXr1 dYr1 ht
    refine ⟨by simp [gX.1, gY.1], ?_, ?_⟩
    · rw [e1]; simp only [gX.2.1, gY.2.1, sub_self]
    · rw [e2, gX.2.2.1, gY.2.2.1, sub_self]
  · have gX := hGX t ht
    have gY := hGY t ht
    refine ⟨by simp [gX.2.2.2.2.1, gY.2.2.2.2.1], ?_⟩
    rw [partialU_sub hu dXw dYw ht]
    simp only [gX.2.2.2.2.2.1, gY.2.2.2.2.2.1, sub_self]
  · have gX := hGX t ht
    have gY := hGY t ht
    refine ⟨by simp [gX.2.2.2.2.2.2.2.1, gY.2.2.2.2.2.2.2.1], ?_⟩
    rw [partialU_sub hu dXf dYf ht]
    simp only [gX.2.2.2.2.2.2.2.2.1, gY.2.2.2.2.2.2.2.2.1, sub_self]

end CriticalCollapse.GtCt14
