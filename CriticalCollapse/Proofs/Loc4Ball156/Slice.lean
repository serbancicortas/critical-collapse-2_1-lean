module

public import CriticalCollapse.Proofs.LocBnc149.BallCore

/-!
For LOC4-BALL, radial slice (Taylor-type) bounds on `Delta_J` turn the ball's
Gamma-values and top-order bounds into the pointwise table of LOC4 section 2.2.
-/

@[expose] public section

namespace CriticalCollapse.Loc4Ball156

open Set Abel Loc4 Loc4b CentreExt SmallSet2.Unique CriticalCollapse.GtCt14

/-- Radial slice bound: if `|∂_ρ g - c'| ≤ K ρ^n` on `Δ_J` and `g = c` on `Γ`, then
`|g - c - c' ρ| ≤ K ρ^{n+1}/(n+1)`. -/
theorem slice_bound {t₀ δ : ℝ} {g : ℝ × ℝ → ℝ}
    (hg : DifferentiableOn ℝ g (deltaJ t₀ δ)) {c c' K : ℝ} (n : ℕ)
    (h0 : ∀ t, ((0 : ℝ), t) ∈ deltaJ t₀ δ → g (0, t) = c)
    (hb : ∀ q ∈ deltaJ t₀ δ, |partialU (deltaJ t₀ δ) g q - c'| ≤ K * q.1 ^ n)
    {p : ℝ × ℝ} (hp : p ∈ deltaJ t₀ δ) :
    |g p - c - c' * p.1| ≤ K * p.1 ^ (n + 1) / ((n : ℝ) + 1) := by
  set D := deltaJ t₀ δ with hD
  have hline : ∀ s ∈ Icc 0 p.1, ((s, p.2) : ℝ × ℝ) ∈ D := by
    intro s hs
    exact ⟨hs.1, hs.2.trans hp.2.1, by linarith [hs.2, hp.2.2.1], by linarith [hs.2, hp.2.2.2]⟩
  have hq0 : ((0 : ℝ), p.2) ∈ D := hline 0 ⟨le_rfl, hp.1⟩
  have hd : ∀ x ∈ Icc 0 p.1, HasDerivWithinAt (fun s => g (s, p.2) - c - c' * s)
      (partialU D g (x, p.2) - c') (Icc 0 p.1) x := by
    intro x hx
    have h1 := LocPos.hasDerivWithinAt_sliceU (I := Icc 0 p.1) (hg _ (hline x hx)) hline
    have h2 : HasDerivWithinAt (fun s : ℝ => c' * s) c' (Icc 0 p.1) x := by
      simpa using (hasDerivWithinAt_id x (Icc 0 p.1)).const_mul c'
    exact (h1.sub_const c).sub h2
  have hcont : ContinuousOn (fun s => g (s, p.2) - c - c' * s) (Icc 0 p.1) :=
    fun x hx => (hd x hx).continuousWithinAt
  have hBd : ∀ x : ℝ, HasDerivAt (fun s : ℝ => K * s ^ (n + 1) / ((n : ℝ) + 1))
      (K * x ^ n) x := by
    intro x
    have := ((hasDerivAt_pow (n + 1) x).const_mul K).div_const ((n : ℝ) + 1)
    have h2 : K * ((↑(n + 1) : ℝ) * x ^ (n + 1 - 1)) / ((n : ℝ) + 1) = K * x ^ n := by
      push_cast; field_simp
    rw [h2] at this
    exact this
  have key := image_norm_le_of_norm_deriv_right_le_deriv_boundary (a := 0) (b := p.1)
    (f := fun s => g (s, p.2) - c - c' * s)
    (f' := fun x => partialU D g (x, p.2) - c') hcont
    (fun x hx => (hd x ⟨hx.1, hx.2.le⟩).mono_of_mem_nhdsWithin (Icc_mem_nhdsGE_of_mem hx))
    (B := fun s => K * s ^ (n + 1) / ((n : ℝ) + 1)) (B' := fun x => K * x ^ n)
    (by simp [h0 p.2 hq0]) hBd
    (fun x hx => by
      simpa [Real.norm_eq_abs] using hb _ (hline x ⟨hx.1, hx.2.le⟩))
    (x := p.1) ⟨hp.1, le_rfl⟩
  simpa [Real.norm_eq_abs] using key



open Loc4b in
theorem contDiffOn_pd {t₀ δ : ℝ} (hδ : 0 < δ) {n : ℕ} {f : ℝ × ℝ → ℝ}
    (hf : ContDiffOn ℝ (n + 1 : ℕ) f (deltaJ t₀ δ)) (d : Bool) :
    ContDiffOn ℝ n (pd (deltaJ t₀ δ) d f) (deltaJ t₀ δ) := by
  cases d
  · exact contDiffOn_dirD (e := (0, 1)) (uniqueDiffOn_deltaJ t₀ hδ) hf
  · exact contDiffOn_dirD (e := (1, 0)) (uniqueDiffOn_deltaJ t₀ hδ) hf

theorem pd_sub {t₀ δ : ℝ} (hδ : 0 < δ) {u v : ℝ × ℝ → ℝ}
    (hu : DifferentiableOn ℝ u (deltaJ t₀ δ)) (hv : DifferentiableOn ℝ v (deltaJ t₀ δ))
    (d : Bool) :
    EqOn (pd (deltaJ t₀ δ) d (fun q => u q - v q))
      (fun q => pd (deltaJ t₀ δ) d u q - pd (deltaJ t₀ δ) d v q) (deltaJ t₀ δ) := by
  cases d
  · exact partialV_sub (uniqueDiffOn_deltaJ t₀ hδ) hu hv
  · exact partialU_sub (uniqueDiffOn_deltaJ t₀ hδ) hu hv

theorem pd_congr {t₀ δ : ℝ} {u v : ℝ × ℝ → ℝ} (h : EqOn u v (deltaJ t₀ δ)) (d : Bool) :
    EqOn (pd (deltaJ t₀ δ) d u) (pd (deltaJ t₀ δ) d v) (deltaJ t₀ δ) := by
  cases d
  · exact partialV_congr h
  · exact partialU_congr h

/-- tangential derivative of a function constant on `Γ` vanishes on `Γ`. -/
theorem pdT_centre {t₀ δ : ℝ} (hδ : 0 < δ) {f : ℝ × ℝ → ℝ}
    (hf : ContDiffOn ℝ 1 f (deltaJ t₀ δ)) {c : ℝ}
    (hc : ∀ t, ((0 : ℝ), t) ∈ deltaJ t₀ δ → f (0, t) = c) :
    ∀ t, ((0 : ℝ), t) ∈ deltaJ t₀ δ → pd (deltaJ t₀ δ) false f (0, t) = 0 := by
  intro t ht
  exact gtCt14Uniqueness_centreConstant hδ hf hc ht

/-- A `C²` field vanishing to first order on `Γ` with bounded second jets. -/
theorem vanishing_jet_bounds {t₀ δ : ℝ} (hδ : 0 < δ) {g : ℝ × ℝ → ℝ}
    (hg : ContDiffOn ℝ 2 g (deltaJ t₀ δ)) {K : ℝ}
    (h0 : ∀ t, ((0 : ℝ), t) ∈ deltaJ t₀ δ → g (0, t) = 0)
    (h1 : ∀ t, ((0 : ℝ), t) ∈ deltaJ t₀ δ → partialU (deltaJ t₀ δ) g (0, t) = 0)
    (h2 : ∀ q ∈ deltaJ t₀ δ, ∀ d₁ d₂ : Bool,
      |pd (deltaJ t₀ δ) d₁ (pd (deltaJ t₀ δ) d₂ g) q| ≤ K) :
    (∀ p ∈ deltaJ t₀ δ, ∀ d : Bool, |pd (deltaJ t₀ δ) d g p| ≤ K * p.1) ∧
      (∀ p ∈ deltaJ t₀ δ, |g p| ≤ K * p.1 ^ 2 / 2) := by
  have g1 : ∀ d : Bool, ContDiffOn ℝ 1 (pd (deltaJ t₀ δ) d g) (deltaJ t₀ δ) :=
    fun d => contDiffOn_pd hδ (n := 1) hg d
  have first : ∀ p ∈ deltaJ t₀ δ, ∀ d : Bool, |pd (deltaJ t₀ δ) d g p| ≤ K * p.1 := by
    intro p hp d
    have := slice_bound (g := pd (deltaJ t₀ δ) d g) (c := 0) (c' := 0) (K := K)
      ((g1 d).differentiableOn one_ne_zero) 0
      (by
        intro t ht
        cases d
        · exact pdT_centre hδ (hg.of_le (by norm_num)) h0 t ht
        · exact h1 t ht)
      (fun q hq => by simpa [pd] using h2 q hq true d) hp
    simpa using this
  refine ⟨first, fun p hp => ?_⟩
  have := slice_bound (g := g) (c := 0) (c' := 0) (K := K)
    (hg.differentiableOn (by norm_num)) 1 h0
    (fun q hq => by simpa [pd] using first q hq true) hp
  norm_num at this
  linarith

end CriticalCollapse.Loc4Ball156
