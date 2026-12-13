module

public import CriticalCollapse.Proofs.Bnc238.Carriers
public import CriticalCollapse.Proofs.ReadyC178.NearCongr

/-!
# BNC09-00#corrector: the corrector `Z_h` lies in the class `𝒱`

Source: L.119–130 (BNC09-00 step 4, "Corrector"):
on `Γ`, `Z_h = D_h − Y − (0, 0, A[G_h])` has r-component vanishing to order 2 (both `D_h r` and
`Y_r` do), ω-component with value and first derivatives `0`, and φ-component with value
`D_hF − F′ − G_h = 0` and `∂_ρ`-value `0`; so `Z_h ∈ 𝒱`.

Here `X = (r, ω, φ)` is any member of the GT-CT-14 solution class `classUJ Λ F t₀ δ` (the source
`X = Σ(F)`; GT-CT-14 uniqueness makes the class a singleton on `Δ_I`), `Y ∈ 𝔅′`, and the
corrector is considered on `Δ_{I₁}` for any `I₁ ⊆ I` with `I₁ + h ⊆ I` (in particular
`I₁ = I′ = I ∩ (I − h)`). The fixed-point property of `Y` is not needed for this clause.

The within-domain calculus used: translation and restriction of within-domain partials
(`pd_shift`, `pd_subset`), and vanishing of `∂_t` along `Γ` of a field constant on `Γ`.
-/

@[expose] public section

namespace CriticalCollapse.Bnc238

open Set Loc4 Loc4b GtCt14

section Calculus

variable {D D' : Set (ℝ × ℝ)}

/-- Within-domain partials commute with translation: `∂(f(·+a))` on `D′` is `(∂f)(·+a)` when
`D′ + a ⊆ D`. -/
theorem pd_shift (hu' : UniqueDiffOn ℝ D') {a : ℝ × ℝ} (hmap : ∀ q ∈ D', q + a ∈ D)
    {f : ℝ × ℝ → ℝ} (hf : DifferentiableOn ℝ f D) (b : Bool) {p : ℝ × ℝ} (hp : p ∈ D') :
    pd D' b (fun q => f (q + a)) p = pd D b f (p + a) := by
  have hF := (hf _ (hmap p hp)).hasFDerivWithinAt
  have hT : HasFDerivWithinAt (fun q : ℝ × ℝ => q + a) (ContinuousLinearMap.id ℝ (ℝ × ℝ)) D' p :=
    ((hasFDerivAt_id p).add_const a).hasFDerivWithinAt
  have hc := (hF.comp p hT (fun q hq => hmap q hq)).fderivWithin (hu' p hp)
  simp only [Function.comp_def, ContinuousLinearMap.comp_id] at hc
  cases b <;> simp [pd, partialU, partialV, hc]

/-- Within-domain partials on a smaller set with unique derivatives agree. -/
theorem pd_subset (hsub : D' ⊆ D) (hu' : UniqueDiffOn ℝ D') {f : ℝ × ℝ → ℝ}
    (hf : DifferentiableOn ℝ f D) (b : Bool) {p : ℝ × ℝ} (hp : p ∈ D') :
    pd D' b f p = pd D b f p := by
  have h := fderivWithin_subset hsub (hu' p hp) (hf p (hsub hp))
  cases b <;> simp [pd, partialU, partialV, h]

/-- First-order partials of a difference quotient `(f(·+a) − f)/h − y` on `D′`. -/
theorem pd_quot (hsub : D' ⊆ D) (hu' : UniqueDiffOn ℝ D') {a : ℝ × ℝ}
    (hmap : ∀ q ∈ D', q + a ∈ D) {f y : ℝ × ℝ → ℝ} (hf : DifferentiableOn ℝ f D)
    (hy : DifferentiableOn ℝ y D) (h : ℝ) (b : Bool) {p : ℝ × ℝ} (hp : p ∈ D') :
    pd D' b (fun q => (f (q + a) - f q) / h - y q) p =
      (pd D b f (p + a) - pd D b f p) / h - pd D b y p := by
  have hfa : DifferentiableOn ℝ (fun q => f (q + a)) D' :=
    hf.comp (differentiableOn_id.add_const a) (fun q hq => hmap q hq)
  have hf' := hf.mono hsub
  have hy' := hy.mono hsub
  have e : (fun q => (f (q + a) - f q) / h - y q) =
      fun q => h⁻¹ * (f (q + a) - f q) - y q := by
    funext q; ring
  have d1 : DifferentiableOn ℝ (fun q => f (q + a) - f q) D' := hfa.sub hf'
  rw [e, pd_sub hu' b (d1.const_mul _) hy' hp]
  beta_reduce
  rw [pd_const_mul hu' (f := fun q => f (q + a) - f q) d1 h⁻¹ b hp]
  beta_reduce
  rw [pd_sub hu' b hfa hf' hp]
  beta_reduce
  rw [pd_shift hu' hmap hf b hp, pd_subset hsub hu' hf b hp, pd_subset hsub hu' hy b hp]
  ring

/-- Second-order partials of a difference quotient `(f(·+a) − f)/h − y` on `D′`. -/
theorem pd2_quot (hsub : D' ⊆ D) (hu : UniqueDiffOn ℝ D) (hu' : UniqueDiffOn ℝ D')
    {a : ℝ × ℝ} (hmap : ∀ q ∈ D', q + a ∈ D) {f y : ℝ × ℝ → ℝ} (hf : ContDiffOn ℝ 2 f D)
    (hy : ContDiffOn ℝ 2 y D) (h : ℝ) (b₁ b₂ : Bool) {p : ℝ × ℝ} (hp : p ∈ D') :
    pd D' b₁ (pd D' b₂ (fun q => (f (q + a) - f q) / h - y q)) p =
      (pd D b₁ (pd D b₂ f) (p + a) - pd D b₁ (pd D b₂ f) p) / h - pd D b₁ (pd D b₂ y) p := by
  have e : EqOn (pd D' b₂ (fun q => (f (q + a) - f q) / h - y q))
      (fun q => (pd D b₂ f (q + a) - pd D b₂ f q) / h - pd D b₂ y q) D' := fun q hq =>
    pd_quot hsub hu' hmap (hf.differentiableOn two_ne_zero) (hy.differentiableOn two_ne_zero)
      h b₂ hq
  rw [pd_congr b₁ e hp]
  have hf1 : ContDiffOn ℝ 1 (pd D b₂ f) D := pd_contDiffOn hu (n := 1) (by exact_mod_cast hf) b₂
  have hy1 : ContDiffOn ℝ 1 (pd D b₂ y) D := pd_contDiffOn hu (n := 1) (by exact_mod_cast hy) b₂
  exact pd_quot hsub hu' hmap (hf1.differentiableOn one_ne_zero)
    (hy1.differentiableOn one_ne_zero) h b₁ hp

end Calculus

theorem mem_deltaJ_gamma {t₀ δ t : ℝ} (hδ : 0 < δ) (ht : t ∈ Icc t₀ (t₀ + δ)) :
    ((0 : ℝ), t) ∈ deltaJ t₀ δ :=
  ⟨le_rfl, by linarith, by simpa using ht.1, by simpa using ht.2⟩

theorem gamma_of_mem_deltaJ {t₀ δ t : ℝ} (ht : ((0 : ℝ), t) ∈ deltaJ t₀ δ) :
    t ∈ Icc t₀ (t₀ + δ) := by
  obtain ⟨-, -, h1, h2⟩ := ht
  exact ⟨by simpa using h1, by simpa using h2⟩

/-- `∂_t` along `Γ` of a field that is constant on `Γ ∩ Δ_J` vanishes (within `Δ_J`). -/
theorem partialV_gamma_eq_zero {t₀ δ : ℝ} (hδ : 0 < δ) {g : ℝ × ℝ → ℝ}
    (hg : DifferentiableOn ℝ g (deltaJ t₀ δ)) {c : ℝ}
    (hc : ∀ s ∈ Icc t₀ (t₀ + δ), g (0, s) = c) {t : ℝ} (ht : t ∈ Icc t₀ (t₀ + δ)) :
    partialV (deltaJ t₀ δ) g (0, t) = 0 := by
  have hγ : HasDerivAt (fun s : ℝ => ((0 : ℝ), s)) ((0 : ℝ), (1 : ℝ)) t :=
    (hasDerivAt_const t (0 : ℝ)).prodMk (hasDerivAt_id t)
  have h1 := (hg _ (mem_deltaJ_gamma hδ ht)).hasFDerivWithinAt.comp_hasDerivWithinAt t
    hγ.hasDerivWithinAt (s := Icc t₀ (t₀ + δ)) (fun s hs => mem_deltaJ_gamma hδ hs)
  have h2 : HasDerivWithinAt (fun s => g ((0 : ℝ), s)) 0 (Icc t₀ (t₀ + δ)) t :=
    (hasDerivWithinAt_const t _ c).congr (fun s hs => hc s hs) (hc t ht)
  have := (uniqueDiffOn_Icc (by linarith) t ht).eq_deriv _ h1 h2
  simpa [partialV] using this

/-- The Γ-jets of a GT-CT-14 class solution ( centre data, and the
consequences used at): `r = 0`, `∂_ρ r = 1`, `∂_t r = 0`, all second partials of
`r` vanish; `ω = ∂_ρ ω = ∂_t ω = 0`; `φ = F`, `∂_ρ φ = 0` on `Γ ∩ Δ_J`. -/
theorem classUJ_gamma_jets {Λ t₀ δ : ℝ} (hδ : 0 < δ) {F : ℝ → ℝ} {X : Triple}
    (hX : X ∈ classUJ Λ F t₀ δ) {t : ℝ} (ht : t ∈ Icc t₀ (t₀ + δ)) :
    (X.1 (0, t) = 0 ∧ partialU (deltaJ t₀ δ) X.1 (0, t) = 1 ∧
      partialV (deltaJ t₀ δ) X.1 (0, t) = 0 ∧
      partialU (deltaJ t₀ δ) (partialU (deltaJ t₀ δ) X.1) (0, t) = 0 ∧
      partialU (deltaJ t₀ δ) (partialV (deltaJ t₀ δ) X.1) (0, t) = 0 ∧
      partialV (deltaJ t₀ δ) (partialU (deltaJ t₀ δ) X.1) (0, t) = 0 ∧
      partialV (deltaJ t₀ δ) (partialV (deltaJ t₀ δ) X.1) (0, t) = 0) ∧
    (X.2.1 (0, t) = 0 ∧ partialU (deltaJ t₀ δ) X.2.1 (0, t) = 0 ∧
      partialV (deltaJ t₀ δ) X.2.1 (0, t) = 0) ∧
    (X.2.2 (0, t) = F t ∧ partialU (deltaJ t₀ δ) X.2.2 (0, t) = 0) := by
  set D := deltaJ t₀ δ with hD
  obtain ⟨hr, hω, hφ, -, -, hwr, -, hc⟩ := hX
  have hu : UniqueDiffOn ℝ D := uniqueDiffOn_deltaJ t₀ hδ
  have hgam : ∀ s ∈ Icc t₀ (t₀ + δ), ((0 : ℝ), s) ∈ D ∩ centreGamma := fun s hs =>
    ⟨mem_deltaJ_gamma hδ hs, rfl⟩
  have c := fun s hs => hc _ (hgam s hs)
  have hrU : ContDiffOn ℝ 2 (partialU D X.1) D := Calc.contDiffOn_partialU hu hr
  have hrV : ContDiffOn ℝ 2 (partialV D X.1) D := Calc.contDiffOn_partialV hu hr
  have hrd : DifferentiableOn ℝ X.1 D := hr.differentiableOn (by norm_num)
  have hV : ∀ s ∈ Icc t₀ (t₀ + δ), partialV D X.1 (0, s) = 0 := fun s hs =>
    partialV_gamma_eq_zero hδ hrd (c := 0) (fun s' hs' => (c s' hs').1) hs
  have hVU : partialV D (partialU D X.1) (0, t) = 0 :=
    partialV_gamma_eq_zero hδ (hrU.differentiableOn (by norm_num)) (c := 1)
      (fun s' hs' => (c s' hs').2.1) ht
  have hVV : partialV D (partialV D X.1) (0, t) = 0 :=
    partialV_gamma_eq_zero hδ (hrV.differentiableOn (by norm_num)) (c := 0) hV ht
  have hUV : partialU D (partialV D X.1) (0, t) = 0 := by
    rw [← Calc.partialV_partialU_comm hu (subset_closure_interior_deltaJ t₀ hδ)
      (hr.of_le (by norm_num)) (mem_deltaJ_gamma hδ ht)]
    exact hVU
  have hUU : partialU D (partialU D X.1) (0, t) = 0 := by
    have := hwr _ (mem_deltaJ_gamma hδ ht)
    rw [(c t ht).1, mul_zero, hVV, sub_zero] at this
    exact this
  refine ⟨⟨(c t ht).1, (c t ht).2.1, hV t ht, hUU, hUV, hVU, hVV⟩,
    ⟨(c t ht).2.2.1, (c t ht).2.2.2.1, ?_⟩, ⟨(c t ht).2.2.2.2.1, (c t ht).2.2.2.2.2⟩⟩
  exact partialV_gamma_eq_zero hδ (hω.differentiableOn (by norm_num)) (c := 0)
    (fun s' hs' => (c s' hs').2.2.1) ht

end CriticalCollapse.Bnc238
