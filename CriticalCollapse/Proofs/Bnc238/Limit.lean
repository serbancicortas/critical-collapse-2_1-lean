module

public import CriticalCollapse.Proofs.Bnc238.VClass

/-!
# BNC09-00#corrector: "`D_h → Y`, i.e. `∂_t X = Y`"

If the difference quotients `D_h = (X_h − X)/h` converge to `Y` at every point of `Δ_J` (along
the `h` for which `X_h` is defined there: `h > 0` near the bottom, `h < 0` near the top), then
`∂_t X = Y` on `Δ_J`; at the apex, where no `h ≠ 0` is admissible, the identity holds by continuous
extension (L.132).
-/

@[expose] public section

namespace CriticalCollapse.Bnc238

open Set Filter Topology Loc4 Loc4b GtCt14

/-- The `t`-derivative within `Δ_J` of a `C¹(Δ_J)` field is identified by the limit of its
admissible `t`-difference quotients; at the apex by continuity. -/
theorem partialV_eq_of_slopeLimit {t₀ δ : ℝ} (hδ : 0 < δ) {f g : ℝ × ℝ → ℝ}
    (hf : ContDiffOn ℝ 1 f (deltaJ t₀ δ)) (hg : ContinuousOn g (deltaJ t₀ δ))
    (hlim : ∀ p ∈ deltaJ t₀ δ, ∀ ε > 0, ∃ η > 0, ∀ h : ℝ, h ≠ 0 → |h| < η →
      p + ((0 : ℝ), h) ∈ deltaJ t₀ δ → |(f (p + ((0 : ℝ), h)) - f p) / h - g p| ≤ ε) :
    EqOn (partialV (deltaJ t₀ δ) f) g (deltaJ t₀ δ) := by
  have hu := uniqueDiffOn_deltaJ t₀ hδ
  -- one-sided identification along an admissible direction `σ = ±1`
  have side : ∀ p ∈ deltaJ t₀ δ, ∀ σ : ℝ, (σ = 1 ∨ σ = -1) → ∀ s₀ : ℝ, 0 < s₀ →
      (∀ s ∈ Icc (0 : ℝ) s₀, p + ((0 : ℝ), σ * s) ∈ deltaJ t₀ δ) →
      partialV (deltaJ t₀ δ) f p = g p := by
    intro p hp σ hσ s₀ hs₀ hseg
    have hσ0 : σ ≠ 0 := by rcases hσ with rfl | rfl <;> norm_num
    have habsσ : |σ| = 1 := by rcases hσ with rfl | rfl <;> norm_num
    set L := fderivWithin ℝ f (deltaJ t₀ δ) p with hL
    have hF : HasFDerivWithinAt f L (deltaJ t₀ δ) p :=
      (hf.differentiableOn one_ne_zero p hp).hasFDerivWithinAt
    set γ : ℝ → ℝ × ℝ := fun s => p + ((0 : ℝ), σ * s) with hγdef
    have hγ : HasDerivAt γ ((0 : ℝ), σ) 0 := by
      have := ((hasDerivAt_const (0 : ℝ) (0 : ℝ)).prodMk
        ((hasDerivAt_id (0 : ℝ)).const_mul σ)).const_add p
      simpa [γ] using this
    have hγ0 : γ 0 = p := by simp [γ]
    have hF' : HasFDerivWithinAt f L (deltaJ t₀ δ) (γ 0) := by rw [hγ0]; exact hF
    have hc : HasDerivWithinAt (f ∘ γ) (L ((0 : ℝ), σ)) (Ioc 0 s₀) 0 :=
      hF'.comp_hasDerivWithinAt 0 hγ.hasDerivWithinAt (fun s hs => hseg s ⟨hs.1.le, hs.2⟩)
    have t1 := (hasDerivWithinAt_iff_tendsto_slope' (by simp)).1 hc
    have t2 : Tendsto (slope (f ∘ γ) 0) (𝓝[Ioc 0 s₀] 0) (𝓝 (σ * g p)) := by
      rw [Metric.tendsto_nhdsWithin_nhds]
      intro ε hε
      obtain ⟨η, hη, H⟩ := hlim p hp (ε / 2) (by linarith)
      refine ⟨η, hη, fun {s} hs hds => ?_⟩
      have hs0 : 0 < s := hs.1
      have habs : |σ * s| = s := by rw [abs_mul, habsσ, one_mul, abs_of_pos hs0]
      have hne : σ * s ≠ 0 := mul_ne_zero hσ0 hs0.ne'
      have hds' : |σ * s| < η := by
        rw [habs]
        rw [Real.dist_eq, sub_zero, abs_of_pos hs0] at hds
        exact hds
      have Hs := H (σ * s) hne hds' (hseg s ⟨hs0.le, hs.2⟩)
      rw [slope_def_field, Real.dist_eq]
      have e0 : (f ∘ γ) 0 = f p := by simp [Function.comp, hγ0]
      have e1 : (f ∘ γ) s = f (p + ((0 : ℝ), σ * s)) := rfl
      rw [e0, e1, sub_zero]
      have key : (f (p + ((0 : ℝ), σ * s)) - f p) / s - σ * g p =
          σ * ((f (p + ((0 : ℝ), σ * s)) - f p) / (σ * s) - g p) := by
        field_simp
      rw [key, abs_mul, habsσ, one_mul]
      linarith
    have := left_nhdsWithin_Ioc_neBot hs₀
    have e := tendsto_nhds_unique t1 t2
    have lin : L ((0 : ℝ), σ) = σ * L ((0 : ℝ), 1) := by
      have : ((0 : ℝ), σ) = σ • ((0 : ℝ), (1 : ℝ)) := by simp
      rw [this, L.map_smul, smul_eq_mul]
    have h2 : σ * partialV (deltaJ t₀ δ) f p = σ * g p := by
      rw [← e, lin]
      rfl
    exact mul_left_cancel₀ hσ0 h2
  -- every point but the apex has an admissible direction
  set apex : ℝ × ℝ := (δ / 2, t₀ + δ / 2) with hapex
  have hmain : EqOn (partialV (deltaJ t₀ δ) f) g (deltaJ t₀ δ \ {apex}) := by
    rintro ⟨ρ, t⟩ ⟨hp, hpa⟩
    obtain ⟨h1, h2, h3, h4⟩ := hp
    simp only at h1 h2 h3 h4
    by_cases hup : t < t₀ + δ - ρ
    · refine side (ρ, t) ⟨h1, h2, h3, h4⟩ 1 (Or.inl rfl) (t₀ + δ - ρ - t) (by linarith) ?_
      intro s hs
      refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [Prod.mk_add_mk, add_zero, one_mul] <;>
        linarith [hs.1, hs.2]
    · by_cases hdn : t₀ + ρ < t
      · refine side (ρ, t) ⟨h1, h2, h3, h4⟩ (-1) (Or.inr rfl) (t - t₀ - ρ) (by linarith) ?_
        intro s hs
        refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [Prod.mk_add_mk, add_zero, neg_one_mul] <;>
          linarith [hs.1, hs.2]
      · exfalso
        apply hpa
        have hρ : ρ = δ / 2 := by linarith
        have ht : t = t₀ + δ / 2 := by linarith
        rw [mem_singleton_iff, hapex, hρ, ht]
  -- the apex is not an interior point
  have hint : interior (deltaJ t₀ δ) ⊆ deltaJ t₀ δ \ {apex} := by
    intro q hq
    refine ⟨interior_subset hq, fun hqa => ?_⟩
    rw [mem_singleton_iff] at hqa
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 (mem_interior_iff_mem_nhds.1 hq)
    have hmem : (q.1 + ε / 2, q.2) ∈ Metric.ball q ε := by
      rw [Metric.mem_ball, Prod.dist_eq]
      simp only [Real.dist_eq, add_sub_cancel_left, sub_self, abs_zero]
      rw [abs_of_pos (half_pos hε)]
      simp only [max_lt_iff]
      exact ⟨by linarith, hε⟩
    have h2 : q.1 + ε / 2 ≤ δ / 2 := (hball hmem).2.1
    have hq1 : q.1 = δ / 2 := by rw [hqa]
    linarith
  have hts : deltaJ t₀ δ ⊆ closure (deltaJ t₀ δ \ {apex}) :=
    (subset_closure_interior_deltaJ t₀ hδ).trans (closure_mono hint)
  have hcont : ContinuousOn (partialV (deltaJ t₀ δ) f) (deltaJ t₀ δ) :=
    (Calc.contDiffOn_partialV hu (n := 0) (by simpa using hf)).continuousOn
  exact hmain.of_subset_closure hcont hg sdiff_subset hts

/-- Graph node BNC09-00#corrector ("D_h → Y …, i.e. `∂_t X = Y`
(continuous extension at the apex)"): for `X ∈ C³ × C² × C²(Δ_J)` and continuous `Y`, if the
difference quotients `D_h` converge to `Y` at every point of `Δ_J` along the admissible `h`
(those with `(ρ, t+h) ∈ Δ_J`), then `∂_t X = Y` on `Δ_J`, the apex included. -/
theorem bnc0900_dtX_eq_of_tendsto {t₀ δ : ℝ} (hδ : 0 < δ) {X Y : Triple}
    (hX : ContDiffOn ℝ 3 X.1 (deltaJ t₀ δ) ∧ ContDiffOn ℝ 2 X.2.1 (deltaJ t₀ δ) ∧
      ContDiffOn ℝ 2 X.2.2 (deltaJ t₀ δ))
    (hY : ContinuousOn Y.1 (deltaJ t₀ δ) ∧ ContinuousOn Y.2.1 (deltaJ t₀ δ) ∧
      ContinuousOn Y.2.2 (deltaJ t₀ δ))
    (hlim : ∀ p ∈ deltaJ t₀ δ, ∀ ε > 0, ∃ η > 0, ∀ h : ℝ, h ≠ 0 → |h| < η →
      p + ((0 : ℝ), h) ∈ deltaJ t₀ δ →
      |(bnc0900Dh h X).1 p - Y.1 p| ≤ ε ∧ |(bnc0900Dh h X).2.1 p - Y.2.1 p| ≤ ε ∧
        |(bnc0900Dh h X).2.2 p - Y.2.2 p| ≤ ε) :
    EqOn (partialV (deltaJ t₀ δ) X.1) Y.1 (deltaJ t₀ δ) ∧
      EqOn (partialV (deltaJ t₀ δ) X.2.1) Y.2.1 (deltaJ t₀ δ) ∧
      EqOn (partialV (deltaJ t₀ δ) X.2.2) Y.2.2 (deltaJ t₀ δ) := by
  refine ⟨partialV_eq_of_slopeLimit hδ (hX.1.of_le (by norm_num)) hY.1 ?_,
    partialV_eq_of_slopeLimit hδ (hX.2.1.of_le (by norm_num)) hY.2.1 ?_,
    partialV_eq_of_slopeLimit hδ (hX.2.2.of_le (by norm_num)) hY.2.2 ?_⟩
  · intro p hp ε hε
    obtain ⟨η, hη, H⟩ := hlim p hp ε hε
    exact ⟨η, hη, fun h hh hη' hm => (H h hh hη' hm).1⟩
  · intro p hp ε hε
    obtain ⟨η, hη, H⟩ := hlim p hp ε hε
    exact ⟨η, hη, fun h hh hη' hm => (H h hh hη' hm).2.1⟩
  · intro p hp ε hε
    obtain ⟨η, hη, H⟩ := hlim p hp ε hε
    exact ⟨η, hη, fun h hh hη' hm => (H h hh hη' hm).2.2⟩

end CriticalCollapse.Bnc238
