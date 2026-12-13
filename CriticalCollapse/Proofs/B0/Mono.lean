module

public import Mathlib
public import CriticalCollapse.Model.PartialU
public import CriticalCollapse.Model.PartialV
public import CriticalCollapse.Proofs.DoubleNull.Calculus
public import CriticalCollapse.Proofs.B0.Regions

@[expose] public section

/-!
# B0-MONO#open-near-centre: the openness step of the continuity argument

Graph node B0-MONO#open-near-centre, a step of B0-MONO (L.408–L.422). The standing hypotheses are those of B0-MONO
(L.408): a `C²` solution of (wave r) on `𝒟 = {u_in ≤ u ≤ v < 0}` with `Λ < 0`, `Ω² > 0`, and
`r = 0`, `∂_v r = ½` on `Γ`. Partials are the frozen within-domain carriers `partialU 𝒟`,
`partialV 𝒟`; (wave r) is written as in `IsDoubleNullSolution`: `2 ∂_u∂_v r = Λ Ω² r`.
The modulus of continuity of `∂_v r` on the compact set `𝒟_{v̄+δ₀}` is derived from `r ∈ C²`.
-/

namespace CriticalCollapse
namespace B0

open Set

/--: `𝒟_v̄ := 𝒟 ∩ {v ≤ v̄}`. -/
def b0Dle (uIn vbar : ℝ) : Set (ℝ × ℝ) := b0D uIn ∩ {p | p.2 ≤ vbar}

/--: `A := {v̄ ∈ [u_in, 0) : r ≥ 0 on 𝒟_v̄}`. -/
def b0MonoA (uIn : ℝ) (r : ℝ × ℝ → ℝ) : Set ℝ :=
  {vbar | vbar ∈ Ico uIn 0 ∧ ∀ p ∈ b0Dle uIn vbar, 0 ≤ r p}

/-! ### Elementary facts about `𝒟` -/

lemma convex_b0D (uIn : ℝ) : Convex ℝ (b0D uIn) := by
  intro x hx y hy a b ha hb hab
  obtain ⟨hx1, hx2, hx3⟩ := hx
  obtain ⟨hy1, hy2, hy3⟩ := hy
  refine ⟨?_, ?_, ?_⟩ <;>
    simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  · nlinarith
  · nlinarith
  · rcases eq_or_lt_of_le ha with h | h
    · subst h; simp at hab; subst hab; simpa using hy3
    · nlinarith

lemma uniqueDiffOn_b0D {uIn : ℝ} (huIn : uIn < 0) : UniqueDiffOn ℝ (b0D uIn) := by
  apply uniqueDiffOn_convex (convex_b0D uIn)
  refine ⟨(uIn / 2, uIn / 4), ?_⟩
  have hopen : IsOpen {p : ℝ × ℝ | uIn < p.1 ∧ p.1 < p.2 ∧ p.2 < 0} :=
    (isOpen_lt continuous_const continuous_fst).inter
      ((isOpen_lt continuous_fst continuous_snd).inter (isOpen_lt continuous_snd continuous_const))
  have hsub : {p : ℝ × ℝ | uIn < p.1 ∧ p.1 < p.2 ∧ p.2 < 0} ⊆ b0D uIn :=
    fun p hp => ⟨hp.1.le, hp.2.1.le, hp.2.2⟩
  apply interior_maximal hsub hopen
  refine ⟨?_, ?_, ?_⟩ <;> simp <;> linarith

lemma isCompact_b0Dle {uIn c : ℝ} (hc : c < 0) : IsCompact (b0Dle uIn c) := by
  have heq : b0Dle uIn c =
      {p : ℝ × ℝ | uIn ≤ p.1} ∩ {p : ℝ × ℝ | p.1 ≤ p.2} ∩ {p : ℝ × ℝ | p.2 ≤ c} := by
    ext p
    constructor
    · rintro ⟨⟨h1, h2, _⟩, h4⟩
      exact ⟨⟨h1, h2⟩, h4⟩
    · rintro ⟨⟨h1, h2⟩, h4⟩
      exact ⟨⟨h1, h2, lt_of_le_of_lt h4 hc⟩, h4⟩
  have hcl : IsClosed (b0Dle uIn c) := by
    rw [heq]
    exact ((isClosed_le continuous_const continuous_fst).inter
      (isClosed_le continuous_fst continuous_snd)).inter
      (isClosed_le continuous_snd continuous_const)
  apply (isCompact_Icc.prod isCompact_Icc).of_isClosed_subset hcl
  rintro p ⟨⟨h1, h2, _⟩, h4⟩
  exact ⟨⟨h1, le_trans h2 h4⟩, ⟨le_trans h1 h2, h4⟩⟩

/-- The `v`-slice of `f` through `(a, t)` has derivative `partialV S f (a, t)`. -/
lemma hasDerivWithinAt_vslice {S : Set (ℝ × ℝ)} {f : ℝ × ℝ → ℝ} {a t : ℝ} {I : Set ℝ}
    (hf : DifferentiableWithinAt ℝ f S (a, t)) (hmaps : MapsTo (fun s : ℝ => (a, s)) I S) :
    HasDerivWithinAt (fun s => f (a, s)) (partialV S f (a, t)) I t := by
  have hl : HasDerivWithinAt (fun s : ℝ => (a, s)) ((0 : ℝ), (1 : ℝ)) I t :=
    (hasDerivWithinAt_const t I a).prodMk (hasDerivWithinAt_id t I)
  exact hf.hasFDerivWithinAt.comp_hasDerivWithinAt t hl hmaps

/-- The `u`-slice of `f` through `(s₀, b)` has derivative `partialU S f (s₀, b)`. -/
lemma hasDerivWithinAt_uslice {S : Set (ℝ × ℝ)} {f : ℝ × ℝ → ℝ} {s0 b : ℝ} {I : Set ℝ}
    (hf : DifferentiableWithinAt ℝ f S (s0, b)) (hmaps : MapsTo (fun s : ℝ => (s, b)) I S) :
    HasDerivWithinAt (fun s => f (s, b)) (partialU S f (s0, b)) I s0 := by
  have hl : HasDerivWithinAt (fun s : ℝ => (s, b)) ((1 : ℝ), (0 : ℝ)) I s0 :=
    (hasDerivWithinAt_id s0 I).prodMk (hasDerivWithinAt_const s0 I b)
  exact hf.hasFDerivWithinAt.comp_hasDerivWithinAt s0 hl hmaps

/-! ### Step 3 of B0-MONO: consequences on `𝒟_v̄` for `v̄ ∈ A` -/

section Mono

variable {uIn Λ : ℝ} {Ω2 r : ℝ × ℝ → ℝ}

/-- (step 3 of B0-MONO, used by case (4a)): if `r ≥ 0` on `𝒟_v̄`, then
`∂_v r ≥ ½` on `𝒟_v̄`, by integrating (wave r) along the ingoing segment
`{(u', v) : u ≤ u' ≤ v}` from the centre. -/
lemma b0Mono_step3 (huIn : uIn < 0) (hΛ : Λ < 0) (hr : ContDiffOn ℝ 2 r (b0D uIn))
    (hΩ : ∀ p ∈ b0D uIn, 0 < Ω2 p)
    (hwave : ∀ p ∈ b0D uIn, 2 * partialU (b0D uIn) (partialV (b0D uIn) r) p = Λ * Ω2 p * r p)
    (hΓv : ∀ u ∈ Ico uIn 0, partialV (b0D uIn) r (u, u) = 1 / 2)
    {vbar : ℝ} (hA : ∀ p ∈ b0Dle uIn vbar, 0 ≤ r p) {u v : ℝ} (hp : (u, v) ∈ b0Dle uIn vbar) :
    1 / 2 ≤ partialV (b0D uIn) r (u, v) := by
  obtain ⟨⟨h1, h2, h3⟩, h4⟩ := hp
  have hD := uniqueDiffOn_b0D huIn
  set g := partialV (b0D uIn) r with hg
  have hgc : ContinuousOn g (b0D uIn) :=
    (DoubleNull.contDiffOn_partialV (n := 1) (hr.of_le (by norm_num)) hD).continuousOn
  have hmaps : MapsTo (fun s : ℝ => (s, v)) (Icc u v) (b0D uIn) :=
    fun s hs => ⟨le_trans h1 hs.1, hs.2, h3⟩
  have hanti : AntitoneOn (fun s => g (s, v)) (Icc u v) := by
    apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc u v)
      (hgc.comp (by fun_prop) hmaps)
      (f' := fun s => partialU (b0D uIn) g (s, v))
    · intro x hx
      rw [interior_Icc] at hx ⊢
      have hxD : (x, v) ∈ b0D uIn := hmaps (Ioo_subset_Icc_self hx)
      exact hasDerivWithinAt_uslice (DoubleNull.differentiableWithinAt_partialV hr hD hxD)
        (hmaps.mono_left Ioo_subset_Icc_self)
    · intro x hx
      rw [interior_Icc] at hx
      have hxD : (x, v) ∈ b0D uIn := hmaps (Ioo_subset_Icc_self hx)
      have hr0 : 0 ≤ r (x, v) := hA (x, v) ⟨hxD, h4⟩
      have hw := hwave (x, v) hxD
      have hΩ0 := hΩ (x, v) hxD
      show partialU (b0D uIn) g (x, v) ≤ 0
      nlinarith [mul_nonneg hΩ0.le hr0]
  have := hanti ⟨le_refl u, h2⟩ ⟨h2, le_refl v⟩ h2
  have hvv : g (v, v) = 1 / 2 := hΓv v ⟨le_trans h1 h2, h3⟩
  simp only at this
  linarith

/-- Graph node B0-MONO#open-near-centre: under the
hypotheses of B0-MONO (`r ∈ C²(𝒟)`, (wave r) `2∂_u∂_v r = ΛΩ²r` on `𝒟`, `Λ < 0`, `Ω² > 0`,
`r = 0` and `∂_v r = ½` on `Γ`), for `v̄ ∈ A` and `δ₀ > 0` with `v̄ + δ₀ < 0` there is
`0 < δ ≤ δ₀` with `∂_v r ≥ ¼` on `𝒟_{v̄+δ}` and `r ≥ 0` there (indeed `r ≥ (v-u)/4`), so
`v̄ + δ ∈ A`. Case (4a) `u ≤ v̄` compares with `(u, v̄) ∈ 𝒟_v̄` (step 3); case (4b) `v̄ < u`
compares with the centre point `(u, u)`, where `∂_v r = ½` by the centre normalization. -/
theorem b0MonoOpenNearCentre (hΛ : Λ < 0) (hr : ContDiffOn ℝ 2 r (b0D uIn))
    (hΩ : ∀ p ∈ b0D uIn, 0 < Ω2 p)
    (hwave : ∀ p ∈ b0D uIn, 2 * partialU (b0D uIn) (partialV (b0D uIn) r) p = Λ * Ω2 p * r p)
    (hΓr : ∀ u ∈ Ico uIn 0, r (u, u) = 0)
    (hΓv : ∀ u ∈ Ico uIn 0, partialV (b0D uIn) r (u, u) = 1 / 2)
    {vbar δ0 : ℝ} (hA : vbar ∈ b0MonoA uIn r) (hδ0 : 0 < δ0) (hδ0' : vbar + δ0 < 0) :
    ∃ δ, 0 < δ ∧ δ ≤ δ0 ∧
      (∀ p ∈ b0Dle uIn (vbar + δ), 1 / 4 ≤ partialV (b0D uIn) r p) ∧
      (∀ p ∈ b0Dle uIn (vbar + δ), (p.2 - p.1) / 4 ≤ r p ∧ 0 ≤ r p) ∧
      vbar + δ ∈ b0MonoA uIn r := by
  obtain ⟨⟨hv1, hv2⟩, hA0⟩ := hA
  have huIn : uIn < 0 := lt_of_le_of_lt hv1 hv2
  have hD := uniqueDiffOn_b0D huIn
  set g := partialV (b0D uIn) r with hg
  have hgc : ContinuousOn g (b0D uIn) :=
    (DoubleNull.contDiffOn_partialV (n := 1) (hr.of_le (by norm_num)) hD).continuousOn
  -- the modulus of continuity of `∂_v r` on the compact set `𝒟_{v̄+δ₀}`
  have hK := isCompact_b0Dle (uIn := uIn) hδ0'
  have hKD : b0Dle uIn (vbar + δ0) ⊆ b0D uIn := inter_subset_left
  have huc := hK.uniformContinuousOn_of_continuous (hgc.mono hKD)
  rw [Metric.uniformContinuousOn_iff] at huc
  obtain ⟨η, hη, hmod⟩ := huc (1 / 4) (by norm_num)
  set δ := min δ0 (η / 2) with hδ
  have hδpos : 0 < δ := lt_min hδ0 (by linarith)
  have hδle : δ ≤ δ0 := min_le_left _ _
  have hδη : δ < η := lt_of_le_of_lt (min_le_right _ _) (by linarith)
  -- `∂_v r ≥ ¼` on `𝒟_{v̄+δ}`
  have hquarter : ∀ p ∈ b0Dle uIn (vbar + δ), 1 / 4 ≤ g p := by
    rintro ⟨u, v⟩ ⟨⟨h1, h2, h3⟩, h4⟩
    simp only at h1 h2 h3
    have h4' : v ≤ vbar + δ := h4
    have hpK : (u, v) ∈ b0Dle uIn (vbar + δ0) := ⟨⟨h1, h2, h3⟩, (show v ≤ vbar + δ0 by linarith)⟩
    rcases le_or_gt v vbar with hvle | hvgt
    · -- `(u, v) ∈ 𝒟_v̄`: step 3
      have := b0Mono_step3 huIn hΛ hr hΩ hwave hΓv hA0 ⟨⟨h1, h2, h3⟩, hvle⟩
      linarith
    · rcases le_or_gt u vbar with hule | hugt
      · -- case (4a): compare with `(u, v̄) ∈ 𝒟_v̄`
        have hq : (u, vbar) ∈ b0Dle uIn vbar := ⟨⟨h1, hule, hv2⟩, (show vbar ≤ vbar from le_refl _)⟩
        have hgq := b0Mono_step3 huIn hΛ hr hΩ hwave hΓv hA0 hq
        have hqK : (u, vbar) ∈ b0Dle uIn (vbar + δ0) :=
          ⟨⟨h1, hule, hv2⟩, (show vbar ≤ vbar + δ0 by linarith)⟩
        have hdist : dist (u, v) (u, vbar) < η := by
          rw [Prod.dist_eq]
          simp only [dist_self, Real.dist_eq]
          rw [abs_of_pos (by linarith), max_lt_iff]
          constructor <;> linarith
        have := hmod _ hpK _ hqK hdist
        rw [Real.dist_eq] at this
        have := (abs_lt.mp this).1
        linarith
      · -- case (4b): compare with the centre point `(u, u)`
        have hgq : g (u, u) = 1 / 2 := hΓv u ⟨h1, lt_of_le_of_lt h2 h3⟩
        have hqK : (u, u) ∈ b0Dle uIn (vbar + δ0) :=
          ⟨⟨h1, le_refl u, lt_of_le_of_lt h2 h3⟩, (show u ≤ vbar + δ0 by linarith)⟩
        have hdist : dist (u, v) (u, u) < η := by
          rw [Prod.dist_eq]
          simp only [dist_self, Real.dist_eq]
          rw [abs_of_nonneg (by linarith), max_lt_iff]
          constructor <;> linarith
        have := hmod _ hpK _ hqK hdist
        rw [Real.dist_eq] at this
        have := (abs_lt.mp this).1
        linarith
  -- `r ≥ (v - u)/4 ≥ 0` on `𝒟_{v̄+δ}`, integrating along the outgoing segment `{u} × [u, v]`
  have hrpos : ∀ p ∈ b0Dle uIn (vbar + δ), (p.2 - p.1) / 4 ≤ r p ∧ 0 ≤ r p := by
    rintro ⟨u, v⟩ ⟨⟨h1, h2, h3⟩, h4⟩
    simp only at h1 h2 h3 ⊢
    have h4' : v ≤ vbar + δ := h4
    have hmaps : MapsTo (fun s : ℝ => (u, s)) (Icc u v) (b0D uIn) :=
      fun s hs => ⟨h1, hs.1, lt_of_le_of_lt hs.2 h3⟩
    have hmono : MonotoneOn (fun s => r (u, s) - s / 4) (Icc u v) := by
      apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc u v)
        (((hr.continuousOn).comp (by fun_prop) hmaps).sub (by fun_prop))
        (f' := fun s => g (u, s) - 1 / 4)
      · intro x hx
        rw [interior_Icc] at hx ⊢
        have hxD : (u, x) ∈ b0D uIn := hmaps (Ioo_subset_Icc_self hx)
        have h1' := hasDerivWithinAt_vslice
          ((hr.differentiableOn (by norm_num)) _ hxD) (hmaps.mono_left Ioo_subset_Icc_self)
        exact h1'.sub ((hasDerivWithinAt_id x _).div_const 4)
      · intro x hx
        rw [interior_Icc] at hx
        have := hquarter (u, x)
          ⟨hmaps (Ioo_subset_Icc_self hx), (show x ≤ vbar + δ by linarith [hx.2])⟩
        show 0 ≤ g (u, x) - 1 / 4
        linarith
    have := hmono ⟨le_refl u, h2⟩ ⟨h2, le_refl v⟩ h2
    have hru : r (u, u) = 0 := hΓr u ⟨h1, lt_of_le_of_lt h2 h3⟩
    simp only [hru] at this
    constructor <;> linarith
  refine ⟨δ, hδpos, hδle, hquarter, hrpos, ⟨⟨by linarith, by linarith⟩, fun p hp => (hrpos p hp).2⟩⟩

end Mono

end B0
end CriticalCollapse
