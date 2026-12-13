module

public import Mathlib
public import CriticalCollapse.Model.PartialU
public import CriticalCollapse.Model.PartialV

@[expose] public section

/-!
# Calculus of the within-domain null partials

Elementary rules for the frozen carriers `partialU D` and `partialV D` (Fréchet derivatives within
`D`, evaluated on `(1,0)` and `(0,1)`): sum, product and square rules, regularity of a partial of a
`C^{n+1}` function, and symmetry of mixed partials at points accumulated by interior points of `D`.
These results support graph nodes GT-02, GT-32 and GT-33#c-class-bootstrap.
-/

namespace CriticalCollapse
namespace DoubleNull

open Set

variable {D : Set (ℝ × ℝ)} {f g : ℝ × ℝ → ℝ} {p : ℝ × ℝ}

/-- A derivative within `D` computes `partialU`. -/
lemma partialU_eq_of_hasFDerivWithinAt {L : ℝ × ℝ →L[ℝ] ℝ} (h : HasFDerivWithinAt f L D p)
    (hD : UniqueDiffWithinAt ℝ D p) : partialU D f p = L (1, 0) := by
  simp [partialU, h.fderivWithin hD]

/-- A derivative within `D` computes `partialV`. -/
lemma partialV_eq_of_hasFDerivWithinAt {L : ℝ × ℝ →L[ℝ] ℝ} (h : HasFDerivWithinAt f L D p)
    (hD : UniqueDiffWithinAt ℝ D p) : partialV D f p = L (0, 1) := by
  simp [partialV, h.fderivWithin hD]

/-- `partialU` only sees the values on `D`. -/
lemma partialU_congr (h : EqOn f g D) (hp : p ∈ D) : partialU D f p = partialU D g p := by
  simp [partialU, fderivWithin_congr h (h hp)]

/-- `partialV` only sees the values on `D`. -/
lemma partialV_congr (h : EqOn f g D) (hp : p ∈ D) : partialV D f p = partialV D g p := by
  simp [partialV, fderivWithin_congr h (h hp)]

lemma partialU_add (hD : UniqueDiffWithinAt ℝ D p) (hf : DifferentiableWithinAt ℝ f D p)
    (hg : DifferentiableWithinAt ℝ g D p) :
    partialU D (fun q => f q + g q) p = partialU D f p + partialU D g p := by
  simp [partialU, fderivWithin_fun_add hD hf hg]

lemma partialV_add (hD : UniqueDiffWithinAt ℝ D p) (hf : DifferentiableWithinAt ℝ f D p)
    (hg : DifferentiableWithinAt ℝ g D p) :
    partialV D (fun q => f q + g q) p = partialV D f p + partialV D g p := by
  simp [partialV, fderivWithin_fun_add hD hf hg]

lemma partialU_sub (hD : UniqueDiffWithinAt ℝ D p) (hf : DifferentiableWithinAt ℝ f D p)
    (hg : DifferentiableWithinAt ℝ g D p) :
    partialU D (fun q => f q - g q) p = partialU D f p - partialU D g p := by
  simp [partialU, fderivWithin_fun_sub hD hf hg]

lemma partialV_sub (hD : UniqueDiffWithinAt ℝ D p) (hf : DifferentiableWithinAt ℝ f D p)
    (hg : DifferentiableWithinAt ℝ g D p) :
    partialV D (fun q => f q - g q) p = partialV D f p - partialV D g p := by
  simp [partialV, fderivWithin_fun_sub hD hf hg]

lemma partialU_mul (hD : UniqueDiffWithinAt ℝ D p) (hf : DifferentiableWithinAt ℝ f D p)
    (hg : DifferentiableWithinAt ℝ g D p) :
    partialU D (fun q => f q * g q) p = partialU D f p * g p + f p * partialU D g p := by
  simp [partialU, fderivWithin_fun_mul hD hf hg]; ring

lemma partialV_mul (hD : UniqueDiffWithinAt ℝ D p) (hf : DifferentiableWithinAt ℝ f D p)
    (hg : DifferentiableWithinAt ℝ g D p) :
    partialV D (fun q => f q * g q) p = partialV D f p * g p + f p * partialV D g p := by
  simp [partialV, fderivWithin_fun_mul hD hf hg]; ring

lemma partialU_sq (hD : UniqueDiffWithinAt ℝ D p) (hf : DifferentiableWithinAt ℝ f D p) :
    partialU D (fun q => f q ^ 2) p = 2 * f p * partialU D f p := by
  have := partialU_mul hD hf hf
  simp only [← pow_two] at this
  rw [this]; ring

lemma partialV_sq (hD : UniqueDiffWithinAt ℝ D p) (hf : DifferentiableWithinAt ℝ f D p) :
    partialV D (fun q => f q ^ 2) p = 2 * f p * partialV D f p := by
  have := partialV_mul hD hf hf
  simp only [← pow_two] at this
  rw [this]; ring

/-- A partial `∂_u` of a `C^{n+1}` function on a set with unique derivatives is `C^n`. -/
lemma contDiffOn_partialU {n : ℕ∞} (hf : ContDiffOn ℝ (n + 1) f D) (hD : UniqueDiffOn ℝ D) :
    ContDiffOn ℝ n (partialU D f) D := by
  have h1 : ContDiffOn ℝ n (fderivWithin ℝ f D) D := hf.fderivWithin hD (by simp)
  exact h1.clm_apply contDiffOn_const

/-- A partial `∂_v` of a `C^{n+1}` function on a set with unique derivatives is `C^n`. -/
lemma contDiffOn_partialV {n : ℕ∞} (hf : ContDiffOn ℝ (n + 1) f D) (hD : UniqueDiffOn ℝ D) :
    ContDiffOn ℝ n (partialV D f) D := by
  have h1 : ContDiffOn ℝ n (fderivWithin ℝ f D) D := hf.fderivWithin hD (by simp)
  exact h1.clm_apply contDiffOn_const

/-- A `C^2` function within `D` has `partialU D (partialV D f) p` equal to the second
derivative within `D` on `((1,0),(0,1))`. -/
lemma partialU_partialV_eq_snd (hf : ContDiffOn ℝ 2 f D) (hD : UniqueDiffOn ℝ D) (hp : p ∈ D) :
    partialU D (partialV D f) p = fderivWithin ℝ (fderivWithin ℝ f D) D p (1, 0) (0, 1) := by
  have h1 : ContDiffOn ℝ 1 (fderivWithin ℝ f D) D := hf.fderivWithin hD (by norm_num)
  have hd : DifferentiableWithinAt ℝ (fderivWithin ℝ f D) D p :=
    (h1.differentiableOn (by norm_num)) p hp
  have := fderivWithin_clm_apply (hD p hp) hd
    (differentiableWithinAt_const (c := ((0 : ℝ), (1 : ℝ))))
  have e : partialV D f = fun y => fderivWithin ℝ f D y (0, 1) := rfl
  simp only [partialU, e]
  rw [this]
  simp

/-- A `C^2` function within `D` has `partialV D (partialU D f) p` equal to the second
derivative within `D` on `((0,1),(1,0))`. -/
lemma partialV_partialU_eq_snd (hf : ContDiffOn ℝ 2 f D) (hD : UniqueDiffOn ℝ D) (hp : p ∈ D) :
    partialV D (partialU D f) p = fderivWithin ℝ (fderivWithin ℝ f D) D p (0, 1) (1, 0) := by
  have h1 : ContDiffOn ℝ 1 (fderivWithin ℝ f D) D := hf.fderivWithin hD (by norm_num)
  have hd : DifferentiableWithinAt ℝ (fderivWithin ℝ f D) D p :=
    (h1.differentiableOn (by norm_num)) p hp
  have := fderivWithin_clm_apply (hD p hp) hd
    (differentiableWithinAt_const (c := ((1 : ℝ), (0 : ℝ))))
  have e : partialU D f = fun y => fderivWithin ℝ f D y (1, 0) := rfl
  simp only [partialV, e]
  rw [this]
  simp

/-- Symmetry of mixed within-domain partials of a `C^2` function at a point of `D` that is
accumulated by interior points of `D` (Schwarz–Clairaut, one-sided at the boundary). -/
lemma partialU_partialV_comm (hf : ContDiffOn ℝ 2 f D) (hD : UniqueDiffOn ℝ D) (hp : p ∈ D)
    (hpi : p ∈ closure (interior D)) :
    partialU D (partialV D f) p = partialV D (partialU D f) p := by
  rw [partialU_partialV_eq_snd hf hD hp, partialV_partialU_eq_snd hf hD hp]
  exact (hf p hp).isSymmSndFDerivWithinAt (by simp) hD hpi hp _ _

/-- Differentiability within `D` of a partial of a `C^2` function. -/
lemma differentiableWithinAt_partialU (hf : ContDiffOn ℝ 2 f D) (hD : UniqueDiffOn ℝ D)
    (hp : p ∈ D) : DifferentiableWithinAt ℝ (partialU D f) D p :=
  ((contDiffOn_partialU (n := 1) (hf.of_le (by norm_num)) hD).differentiableOn (by norm_num)) p hp

/-- Differentiability within `D` of a partial of a `C^2` function. -/
lemma differentiableWithinAt_partialV (hf : ContDiffOn ℝ 2 f D) (hD : UniqueDiffOn ℝ D)
    (hp : p ∈ D) : DifferentiableWithinAt ℝ (partialV D f) D p :=
  ((contDiffOn_partialV (n := 1) (hf.of_le (by norm_num)) hD).differentiableOn (by norm_num)) p hp

lemma differentiableWithinAt_of_contDiffOn {n : WithTop ℕ∞} (hf : ContDiffOn ℝ n f D)
    (hn : n ≠ 0) (hp : p ∈ D) : DifferentiableWithinAt ℝ f D p :=
  (hf.differentiableOn hn) p hp

end DoubleNull
end CriticalCollapse
