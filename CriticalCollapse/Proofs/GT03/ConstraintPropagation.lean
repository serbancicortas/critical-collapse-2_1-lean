module

public import Mathlib
public import CriticalCollapse.Model.IsDoubleNullSolution
public import CriticalCollapse.Proofs.DoubleNull.Calculus

@[expose] public section

/-!
# Graph node GT-03: constraint propagation

 §2.1, GT-03, L.147-162 (the commented-out formulas at paper
L.798-799 of `source/amendments/main-2026-12-04.tex`), under graph amendment
(reviewed in).

If `r ∈ C³` and `ω = log Ω²`, `φ ∈ C²` satisfy the three wave equations (wave φ), (wave r),
(wave Ω) on `D`, then `∂_u E_v = 0` and `∂_v E_u = 0`, where
`E_u = ∂_u² r − ∂_u ω ∂_u r + r (∂_u φ)²` and `E_v` likewise (GENERAL-THEORY L.66-67).

The carrier is the unfrozen wave-system predicate `IsDoubleNullWaveSystem`: the
Raychaudhuri equations (Ray u), (Ray v) are *not* assumed, since consumers use GT-03 to derive
them. `IsDoubleNullSolution` implies it (`IsDoubleNullWaveSystem.of_isDoubleNullSolution`).
-/

namespace CriticalCollapse
namespace GT03

open Set Filter DoubleNull

/-- The wave system of (GT-03 hypotheses, L.149;
equations arXiv v1 L.820-826): `D` has unique derivatives, `r` is `C³`, `Ω²` is `C²` and positive
(so `ω = log Ω²` is `C²`), `φ` is `C²` within `D`, and the first three pointwise clauses of the
frozen `IsDoubleNullSolution`, verbatim — (wave φ), (wave r), (wave Ω) — hold at every point of
`D`. `Λ` is any real. The Raychaudhuri constraints (Ray u), (Ray v) are deliberately absent. -/
structure IsDoubleNullWaveSystem (Λ : ℝ) (D : Set (ℝ × ℝ)) (Ω2 r φ : ℝ × ℝ → ℝ) : Prop where
  uniqueDiffOn : UniqueDiffOn ℝ D
  contDiffOn_r : ContDiffOn ℝ 3 r D
  contDiffOn_Ω2 : ContDiffOn ℝ 2 Ω2 D
  Ω2_pos : ∀ p ∈ D, 0 < Ω2 p
  contDiffOn_φ : ContDiffOn ℝ 2 φ D
  wave : ∀ p ∈ D,
    2 * r p * partialU D (partialV D φ) p =
        -(partialU D r p * partialV D φ p) - partialV D r p * partialU D φ p ∧
    2 * partialU D (partialV D r) p = Λ * Ω2 p * r p ∧
    2 * partialU D (partialV D (fun q => Real.log (Ω2 q))) p =
        -2 * partialU D φ p * partialV D φ p + Λ * Ω2 p

/-- The constraint expression `E_u = ∂_u² r − ∂_u ω ∂_u r + r (∂_u φ)²`, `ω = log Ω²`
( L.66; `Ω⁻² E_u = 0` is (Ray u), arXiv v1 L.827). -/
noncomputable def constraintU (D : Set (ℝ × ℝ)) (Ω2 r φ : ℝ × ℝ → ℝ) (q : ℝ × ℝ) : ℝ :=
  partialU D (partialU D r) q - partialU D (fun x => Real.log (Ω2 x)) q * partialU D r q +
    r q * partialU D φ q ^ 2

/-- The constraint expression `E_v = ∂_v² r − ∂_v ω ∂_v r + r (∂_v φ)²`, `ω = log Ω²`
( L.67; `Ω⁻² E_v = 0` is (Ray v), arXiv v1 L.828). -/
noncomputable def constraintV (D : Set (ℝ × ℝ)) (Ω2 r φ : ℝ × ℝ → ℝ) (q : ℝ × ℝ) : ℝ :=
  partialV D (partialV D r) q - partialV D (fun x => Real.log (Ω2 x)) q * partialV D r q +
    r q * partialV D φ q ^ 2

/-- A full double-null solution (frozen `IsDoubleNullSolution`, `k ≥ 2`) is a wave system in the
sense of, so consumers holding the full carrier can use GT-03. -/
lemma IsDoubleNullWaveSystem.of_isDoubleNullSolution {k : ℕ} {Λ : ℝ} {D : Set (ℝ × ℝ)}
    {Ω2 r φ : ℝ × ℝ → ℝ} (h : IsDoubleNullSolution k Λ D Ω2 r φ) :
    IsDoubleNullWaveSystem Λ D Ω2 r φ := by
  obtain ⟨hk, hD, hΩ, hr, hφ, hpos, hw⟩ := h
  have h2 : (2 : WithTop ℕ∞) ≤ (k : WithTop ℕ∞) := by exact_mod_cast hk
  have h3 : (3 : WithTop ℕ∞) ≤ ((k + 1 : ℕ) : WithTop ℕ∞) := by exact_mod_cast (by omega)
  exact ⟨hD, hr.of_le h3, hΩ.of_le h2, hpos, hφ.of_le h2,
    fun p hp => ⟨(hw p hp).1, (hw p hp).2.1, (hw p hp).2.2.1⟩⟩

variable {D : Set (ℝ × ℝ)} {p : ℝ × ℝ}

/-- A `C¹` function within `D` that vanishes on `interior D` has zero derivative within `D` at
every point of `D` accumulated by interior points (continuity of the within-derivative). -/
lemma fderivWithin_eq_zero_of_eqOn_interior {f : ℝ × ℝ → ℝ} (hD : UniqueDiffOn ℝ D)
    (hf : ContDiffOn ℝ 1 f D) (h0 : EqOn f 0 (interior D)) (hp : p ∈ D)
    (hpi : p ∈ closure (interior D)) : fderivWithin ℝ f D p = 0 := by
  have hc : ContinuousOn (fderivWithin ℝ f D) (D ∩ closure (interior D)) :=
    (hf.continuousOn_fderivWithin hD le_rfl).mono inter_subset_left
  have hz : EqOn (fderivWithin ℝ f D) 0 (interior D) := by
    intro q hq
    have hDq : D ∈ nhds q := mem_interior_iff_mem_nhds.1 hq
    have hfq : f =ᶠ[nhds q] (fun _ => (0 : ℝ)) :=
      eventuallyEq_of_mem (isOpen_interior.mem_nhds hq) (fun x hx => by simpa using h0 hx)
    rw [fderivWithin_of_mem_nhds hDq, hfq.fderiv_eq]
    simp
  exact EqOn.of_subset_closure hz hc continuousOn_const
    (subset_inter interior_subset subset_closure) inter_subset_right ⟨hp, hpi⟩

/-- Two `C¹` functions within `D` that agree on `interior D` have the same `∂_u` within `D` at
every point of `D` accumulated by interior points. -/
lemma partialU_eq_of_eqOn_interior {f g : ℝ × ℝ → ℝ} (hD : UniqueDiffOn ℝ D)
    (hf : ContDiffOn ℝ 1 f D) (hg : ContDiffOn ℝ 1 g D) (h : EqOn f g (interior D))
    (hp : p ∈ D) (hpi : p ∈ closure (interior D)) : partialU D f p = partialU D g p := by
  have h0 := fderivWithin_eq_zero_of_eqOn_interior hD (hf.sub hg)
    (fun q hq => by simp [h hq]) hp hpi
  have hs := partialU_sub (hD p hp) (hf.differentiableOn one_ne_zero p hp)
    (hg.differentiableOn one_ne_zero p hp)
  have hz : partialU D (fun q => f q - g q) p = 0 := by
    simp only [partialU]; rw [h0]; simp
  linarith

/-- `∂_u` of a constant multiple. -/
lemma partialU_const_mul (c : ℝ) {g : ℝ × ℝ → ℝ} (hD : UniqueDiffWithinAt ℝ D p)
    (hg : DifferentiableWithinAt ℝ g D p) :
    partialU D (fun q => c * g q) p = c * partialU D g p := by
  simp [partialU, fderivWithin_const_mul hD hg]

/-- `∂_v` of a constant multiple. -/
lemma partialV_const_mul (c : ℝ) {g : ℝ × ℝ → ℝ} (hD : UniqueDiffWithinAt ℝ D p)
    (hg : DifferentiableWithinAt ℝ g D p) :
    partialV D (fun q => c * g q) p = c * partialV D g p := by
  simp [partialV, fderivWithin_const_mul hD hg]

/-- Chain rule for `ω = log Ω²`: `∂_u ω = (Ω²)⁻¹ ∂_u Ω²` where `Ω² ≠ 0`. -/
lemma partialU_log {f : ℝ × ℝ → ℝ} (hD : UniqueDiffWithinAt ℝ D p)
    (hf : DifferentiableWithinAt ℝ f D p) (hne : f p ≠ 0) :
    partialU D (fun q => Real.log (f q)) p = (f p)⁻¹ * partialU D f p := by
  simp [partialU, fderivWithin.log hf hne hD]

/-- Chain rule for `ω = log Ω²`: `∂_v ω = (Ω²)⁻¹ ∂_v Ω²` where `Ω² ≠ 0`. -/
lemma partialV_log {f : ℝ × ℝ → ℝ} (hD : UniqueDiffWithinAt ℝ D p)
    (hf : DifferentiableWithinAt ℝ f D p) (hne : f p ≠ 0) :
    partialV D (fun q => Real.log (f q)) p = (f p)⁻¹ * partialV D f p := by
  simp [partialV, fderivWithin.log hf hne hD]


/-- Graph node GT-03, first half ( L.149-158): for a wave
system on `D` and `p ∈ D` accumulated by interior points of `D`, `∂_u E_v = 0` at `p`. -/
theorem gt03_partialU_constraintV {Λ : ℝ} {Ω2 r φ : ℝ × ℝ → ℝ}
    (h : IsDoubleNullWaveSystem Λ D Ω2 r φ) (hp : p ∈ D) (hpi : p ∈ closure (interior D)) :
    partialU D (constraintV D Ω2 r φ) p = 0 := by
  have hD := h.uniqueDiffOn
  have hDp := hD p hp
  have hne : Ω2 p ≠ 0 := (h.Ω2_pos p hp).ne'
  have hω : ContDiffOn ℝ 2 (fun q => Real.log (Ω2 q)) D :=
    h.contDiffOn_Ω2.log (fun q hq => (h.Ω2_pos q hq).ne')
  have hr2 : ContDiffOn ℝ 2 r D := h.contDiffOn_r.of_le (by norm_num)
  have hrV : ContDiffOn ℝ 2 (partialV D r) D := contDiffOn_partialV (n := 2) h.contDiffOn_r hD
  have dΩ : DifferentiableWithinAt ℝ Ω2 D p :=
    differentiableWithinAt_of_contDiffOn h.contDiffOn_Ω2 (by norm_num) hp
  have dr : DifferentiableWithinAt ℝ r D p :=
    differentiableWithinAt_of_contDiffOn hr2 (by norm_num) hp
  have d1 := differentiableWithinAt_partialV hrV hD hp
  have d2 := differentiableWithinAt_partialV hω hD hp
  have d3 : DifferentiableWithinAt ℝ (partialV D r) D p :=
    differentiableWithinAt_of_contDiffOn hrV (by norm_num) hp
  have d5 := differentiableWithinAt_partialV h.contDiffOn_φ hD hp
  -- the three wave equations at `p`, and (wave r) on `D`
  obtain ⟨eΦ, eR, eW⟩ := h.wave p hp
  have hwr : EqOn (partialU D (partialV D r)) (fun q => Λ / 2 * (Ω2 q * r q)) D := by
    intro q hq
    have := (h.wave q hq).2.1
    simp only; linarith
  -- the single mixed-partial swap, on `∂_v r`
  have e1 : partialU D (partialV D (partialV D r)) p = Λ / 2 * (partialV D Ω2 p * r p +
      Ω2 p * partialV D r p) := by
    rw [partialU_partialV_comm hrV hD hp hpi, partialV_congr hwr hp,
      partialV_const_mul _ hDp (by fun_prop), partialV_mul hDp dΩ dr]
  have ew := partialV_log hDp dΩ hne
  have hE : constraintV D Ω2 r φ = fun q => (partialV D (partialV D r) q -
      partialV D (fun x => Real.log (Ω2 x)) q * partialV D r q) + r q * partialV D φ q ^ 2 :=
    rfl
  rw [hE, partialU_add hDp (by fun_prop) (by fun_prop), partialU_sub hDp d1 (by fun_prop),
    partialU_mul hDp d2 d3, partialU_mul hDp dr (by fun_prop), partialU_sq hDp d5, e1, ew]
  have hinv : (Ω2 p)⁻¹ * Ω2 p = 1 := inv_mul_cancel₀ hne
  linear_combination (-(partialV D r p) / 2) * eW
    + (-((Ω2 p)⁻¹ * partialV D Ω2 p) / 2) * eR + partialV D φ p * eΦ
    + (-(Λ * r p * partialV D Ω2 p) / 2) * hinv

/-- Graph node GT-03, second half ("`∂_v E_u = 0` is symmetric",
L.160): for a wave system on `D` and `p ∈ D` accumulated by interior points of `D`,
`∂_v E_u = 0` at `p`. The frozen equations are written with `∂_u ∂_v`, so the mirror computation
swaps mixed partials at `p` and identifies `∂_u (∂_v ∂_u r)` with `∂_u (∂_u ∂_v r)` at `p` via
`partialU_eq_of_eqOn_interior` (the same closure-interior clause, no new hypothesis). -/
theorem gt03_partialV_constraintU {Λ : ℝ} {Ω2 r φ : ℝ × ℝ → ℝ}
    (h : IsDoubleNullWaveSystem Λ D Ω2 r φ) (hp : p ∈ D) (hpi : p ∈ closure (interior D)) :
    partialV D (constraintU D Ω2 r φ) p = 0 := by
  have hD := h.uniqueDiffOn
  have hDp := hD p hp
  have hne : Ω2 p ≠ 0 := (h.Ω2_pos p hp).ne'
  have hω : ContDiffOn ℝ 2 (fun q => Real.log (Ω2 q)) D :=
    h.contDiffOn_Ω2.log (fun q hq => (h.Ω2_pos q hq).ne')
  have hr2 : ContDiffOn ℝ 2 r D := h.contDiffOn_r.of_le (by norm_num)
  have hrU : ContDiffOn ℝ 2 (partialU D r) D := contDiffOn_partialU (n := 2) h.contDiffOn_r hD
  have hrV : ContDiffOn ℝ 2 (partialV D r) D := contDiffOn_partialV (n := 2) h.contDiffOn_r hD
  have dΩ : DifferentiableWithinAt ℝ Ω2 D p :=
    differentiableWithinAt_of_contDiffOn h.contDiffOn_Ω2 (by norm_num) hp
  have dr : DifferentiableWithinAt ℝ r D p :=
    differentiableWithinAt_of_contDiffOn hr2 (by norm_num) hp
  have d1 := differentiableWithinAt_partialU hrU hD hp
  have d2 := differentiableWithinAt_partialU hω hD hp
  have d3 : DifferentiableWithinAt ℝ (partialU D r) D p :=
    differentiableWithinAt_of_contDiffOn hrU (by norm_num) hp
  have d5 := differentiableWithinAt_partialU h.contDiffOn_φ hD hp
  obtain ⟨eΦ, eR, eW⟩ := h.wave p hp
  have hwr : EqOn (partialU D (partialV D r)) (fun q => Λ / 2 * (Ω2 q * r q)) D := by
    intro q hq
    have := (h.wave q hq).2.1
    simp only; linarith
  -- `∂_v ∂_u r = ∂_u ∂_v r` on `interior D`, both `C¹` within `D`
  have hint : EqOn (partialV D (partialU D r)) (partialU D (partialV D r)) (interior D) :=
    fun q hq => (partialU_partialV_comm hr2 hD (interior_subset hq) (subset_closure hq)).symm
  have e1 : partialV D (partialU D (partialU D r)) p = Λ / 2 * (partialU D Ω2 p * r p +
      Ω2 p * partialU D r p) := by
    rw [← partialU_partialV_comm hrU hD hp hpi,
      partialU_eq_of_eqOn_interior hD (contDiffOn_partialV (n := 1) hrU hD)
        (contDiffOn_partialU (n := 1) hrV hD) hint hp hpi,
      partialU_congr hwr hp, partialU_const_mul _ hDp (by fun_prop), partialU_mul hDp dΩ dr]
  have sW := partialU_partialV_comm hω hD hp hpi
  have sR := partialU_partialV_comm hr2 hD hp hpi
  have sΦ := partialU_partialV_comm h.contDiffOn_φ hD hp hpi
  have ew := partialU_log hDp dΩ hne
  have hE : constraintU D Ω2 r φ = fun q => (partialU D (partialU D r) q -
      partialU D (fun x => Real.log (Ω2 x)) q * partialU D r q) + r q * partialU D φ q ^ 2 :=
    rfl
  rw [hE, partialV_add hDp (by fun_prop) (by fun_prop), partialV_sub hDp d1 (by fun_prop),
    partialV_mul hDp d2 d3, partialV_mul hDp dr (by fun_prop), partialV_sq hDp d5, e1, ew,
    ← sW, ← sR, ← sΦ]
  have hinv : (Ω2 p)⁻¹ * Ω2 p = 1 := inv_mul_cancel₀ hne
  linear_combination (-(partialU D r p) / 2) * eW
    + (-((Ω2 p)⁻¹ * partialU D Ω2 p) / 2) * eR + partialU D φ p * eΦ
    + (-(Λ * r p * partialU D Ω2 p) / 2) * hinv

/-- Graph node GT-03 ( L.147-162, under): if
`r ∈ C³`, `ω = log Ω²` and `φ ∈ C²` satisfy (wave φ), (wave r), (wave Ω) on `D` (unique
derivatives within `D`), then at every `p ∈ D` accumulated by interior points of `D`,
`∂_u E_v = 0` and `∂_v E_u = 0`. `Λ` is any real; (Ray u), (Ray v) are not assumed. -/
theorem gt03_constraintPropagation {Λ : ℝ} {Ω2 r φ : ℝ × ℝ → ℝ}
    (h : IsDoubleNullWaveSystem Λ D Ω2 r φ) (hp : p ∈ D) (hpi : p ∈ closure (interior D)) :
    partialU D (constraintV D Ω2 r φ) p = 0 ∧ partialV D (constraintU D Ω2 r φ) p = 0 :=
  ⟨gt03_partialU_constraintV h hp hpi, gt03_partialV_constraintU h hp hpi⟩

/-- `E_v` is differentiable within `D` at every point of `D` for a wave system. -/
lemma differentiableWithinAt_constraintV {Λ : ℝ} {Ω2 r φ : ℝ × ℝ → ℝ}
    (h : IsDoubleNullWaveSystem Λ D Ω2 r φ) (hp : p ∈ D) :
    DifferentiableWithinAt ℝ (constraintV D Ω2 r φ) D p := by
  have hD := h.uniqueDiffOn
  have hω : ContDiffOn ℝ 2 (fun q => Real.log (Ω2 q)) D :=
    h.contDiffOn_Ω2.log (fun q hq => (h.Ω2_pos q hq).ne')
  have hr2 : ContDiffOn ℝ 2 r D := h.contDiffOn_r.of_le (by norm_num)
  have hrV : ContDiffOn ℝ 2 (partialV D r) D := contDiffOn_partialV (n := 2) h.contDiffOn_r hD
  have dr : DifferentiableWithinAt ℝ r D p :=
    differentiableWithinAt_of_contDiffOn hr2 (by norm_num) hp
  have d1 := differentiableWithinAt_partialV hrV hD hp
  have d2 := differentiableWithinAt_partialV hω hD hp
  have d3 : DifferentiableWithinAt ℝ (partialV D r) D p :=
    differentiableWithinAt_of_contDiffOn hrV (by norm_num) hp
  have d5 := differentiableWithinAt_partialV h.contDiffOn_φ hD hp
  unfold constraintV
  fun_prop

/-- `E_u` is differentiable within `D` at every point of `D` for a wave system. -/
lemma differentiableWithinAt_constraintU {Λ : ℝ} {Ω2 r φ : ℝ × ℝ → ℝ}
    (h : IsDoubleNullWaveSystem Λ D Ω2 r φ) (hp : p ∈ D) :
    DifferentiableWithinAt ℝ (constraintU D Ω2 r φ) D p := by
  have hD := h.uniqueDiffOn
  have hω : ContDiffOn ℝ 2 (fun q => Real.log (Ω2 q)) D :=
    h.contDiffOn_Ω2.log (fun q hq => (h.Ω2_pos q hq).ne')
  have hr2 : ContDiffOn ℝ 2 r D := h.contDiffOn_r.of_le (by norm_num)
  have hrU : ContDiffOn ℝ 2 (partialU D r) D := contDiffOn_partialU (n := 2) h.contDiffOn_r hD
  have dr : DifferentiableWithinAt ℝ r D p :=
    differentiableWithinAt_of_contDiffOn hr2 (by norm_num) hp
  have d1 := differentiableWithinAt_partialU hrU hD hp
  have d2 := differentiableWithinAt_partialU hω hD hp
  have d3 : DifferentiableWithinAt ℝ (partialU D r) D p :=
    differentiableWithinAt_of_contDiffOn hrU (by norm_num) hp
  have d5 := differentiableWithinAt_partialU h.contDiffOn_φ hD hp
  unfold constraintU
  fun_prop

/-- Graph node GT-03, equivalent renormalized form ( L.149;
arXiv v1 L.857-858): with `C_v = Ω⁻² E_v` and `C_u = Ω⁻² E_u`,
`∂_u C_v = ∂_u log Ω⁻² · C_v` and `∂_v C_u = ∂_v log Ω⁻² · C_u` at every `p ∈ D`
accumulated by interior points of `D`. -/
theorem gt03_constraintPropagation_renormalized {Λ : ℝ} {Ω2 r φ : ℝ × ℝ → ℝ}
    (h : IsDoubleNullWaveSystem Λ D Ω2 r φ) (hp : p ∈ D) (hpi : p ∈ closure (interior D)) :
    partialU D (fun q => (Ω2 q)⁻¹ * constraintV D Ω2 r φ q) p =
        partialU D (fun q => Real.log ((Ω2 q)⁻¹)) p * ((Ω2 p)⁻¹ * constraintV D Ω2 r φ p) ∧
      partialV D (fun q => (Ω2 q)⁻¹ * constraintU D Ω2 r φ q) p =
        partialV D (fun q => Real.log ((Ω2 q)⁻¹)) p * ((Ω2 p)⁻¹ * constraintU D Ω2 r φ p) := by
  have hDp := h.uniqueDiffOn p hp
  have hne : Ω2 p ≠ 0 := (h.Ω2_pos p hp).ne'
  have dΩ : DifferentiableWithinAt ℝ Ω2 D p :=
    differentiableWithinAt_of_contDiffOn h.contDiffOn_Ω2 (by norm_num) hp
  have dI : DifferentiableWithinAt ℝ (fun q => (Ω2 q)⁻¹) D p := dΩ.inv hne
  have hIne : (Ω2 p)⁻¹ ≠ 0 := inv_ne_zero hne
  obtain ⟨hV, hU⟩ := gt03_constraintPropagation h hp hpi
  constructor
  · rw [partialU_mul hDp dI (differentiableWithinAt_constraintV h hp), hV,
      partialU_log (f := fun q => (Ω2 q)⁻¹) hDp dI hIne]
    field_simp
    ring
  · rw [partialV_mul hDp dI (differentiableWithinAt_constraintU h hp), hU,
      partialV_log (f := fun q => (Ω2 q)⁻¹) hDp dI hIne]
    field_simp
    ring

end GT03
end CriticalCollapse
