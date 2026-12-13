module

public import Mathlib
public import CriticalCollapse.Model.IsDoubleNullSolution
public import CriticalCollapse.Proofs.DoubleNull.Calculus
public import CriticalCollapse.Proofs.Goursat.GT17

@[expose] public section

/-!
# Restriction of double-null solutions, and the `IsC1WaveSolution` bridge on `Q ⊆ D`

Consumer bridge requested by (note 4): a double-null solution on a domain `D`
(`IsDoubleNullSolution`, frozen carrier) restricts to any subset `Q ⊆ D` with unique
derivatives, and on a nondegenerate closed rectangle `Q ⊆ D` it is a `C¹` solution of the
reduced wave system (`Goursat.IsC1WaveSolution`) with `A = ∂_u X`, `B = ∂_v X` taken within `D`.
-/

namespace CriticalCollapse
namespace Model2

open Set DoubleNull

variable {D Q : Set (ℝ × ℝ)} {p : ℝ × ℝ}

/-- `∂_u` within a subset `Q ⊆ D` with unique derivatives agrees with `∂_u` within `D`. -/
lemma partialU_subset {f : ℝ × ℝ → ℝ} (hQD : Q ⊆ D) (hQ : UniqueDiffOn ℝ Q) (hp : p ∈ Q)
    (hf : DifferentiableWithinAt ℝ f D p) : partialU Q f p = partialU D f p := by
  simp only [partialU, fderivWithin_subset hQD (hQ p hp) hf]

/-- `∂_v` within a subset `Q ⊆ D` with unique derivatives agrees with `∂_v` within `D`. -/
lemma partialV_subset {f : ℝ × ℝ → ℝ} (hQD : Q ⊆ D) (hQ : UniqueDiffOn ℝ Q) (hp : p ∈ Q)
    (hf : DifferentiableWithinAt ℝ f D p) : partialV Q f p = partialV D f p := by
  simp only [partialV, fderivWithin_subset hQD (hQ p hp) hf]

/-- Restriction: a `C^k` double-null solution on `D` is one on every `Q ⊆ D` with unique
derivatives. -/
theorem isDoubleNullSolution_mono {k : ℕ} {Λ : ℝ} {Ω2 r φ : ℝ × ℝ → ℝ}
    (h : IsDoubleNullSolution k Λ D Ω2 r φ) (hQD : Q ⊆ D) (hQ : UniqueDiffOn ℝ Q) :
    IsDoubleNullSolution k Λ Q Ω2 r φ := by
  obtain ⟨hk, hU, hΩc, hrc, hφc, hΩpos, heq⟩ := h
  have hk2 : (2 : WithTop ℕ∞) ≤ (k : WithTop ℕ∞) := by exact_mod_cast hk
  have hk2' : (2 : WithTop ℕ∞) ≤ ((k + 1 : ℕ) : WithTop ℕ∞) := by
    exact_mod_cast (show 2 ≤ k + 1 by omega)
  have hΩ2 : ContDiffOn ℝ 2 Ω2 D := hΩc.of_le hk2
  have hr2 : ContDiffOn ℝ 2 r D := hrc.of_le hk2'
  have hφ2 : ContDiffOn ℝ 2 φ D := hφc.of_le hk2
  have hω2 : ContDiffOn ℝ 2 (fun q => Real.log (Ω2 q)) D :=
    hΩ2.log (fun q hq => (hΩpos q hq).ne')
  have hd : ∀ {f : ℝ × ℝ → ℝ}, ContDiffOn ℝ 2 f D → ∀ q ∈ D, DifferentiableWithinAt ℝ f D q :=
    fun hf q hq => differentiableWithinAt_of_contDiffOn hf (by norm_num) hq
  -- first partials agree on `Q`
  have eU : ∀ {f : ℝ × ℝ → ℝ}, ContDiffOn ℝ 2 f D → EqOn (partialU Q f) (partialU D f) Q :=
    fun hf q hq => partialU_subset hQD hQ hq (hd hf q (hQD hq))
  have eV : ∀ {f : ℝ × ℝ → ℝ}, ContDiffOn ℝ 2 f D → EqOn (partialV Q f) (partialV D f) Q :=
    fun hf q hq => partialV_subset hQD hQ hq (hd hf q (hQD hq))
  -- mixed partials agree on `Q`
  have eUV : ∀ {f : ℝ × ℝ → ℝ}, ContDiffOn ℝ 2 f D → ∀ q ∈ Q,
      partialU Q (partialV Q f) q = partialU D (partialV D f) q := by
    intro f hf q hq
    rw [partialU_congr (eV hf) hq]
    exact partialU_subset hQD hQ hq (differentiableWithinAt_partialV hf hU (hQD hq))
  -- the Raychaudhuri fluxes
  have hΩinv : ContDiffOn ℝ 1 (fun q => (Ω2 q)⁻¹) D :=
    (hΩ2.of_le (by norm_num)).inv (fun q hq => (hΩpos q hq).ne')
  have hfluxU : ContDiffOn ℝ 1 (fun q => (Ω2 q)⁻¹ * partialU D r q) D :=
    hΩinv.mul (contDiffOn_partialU (n := 1) (hr2.of_le (by norm_num)) hU)
  have hfluxV : ContDiffOn ℝ 1 (fun q => (Ω2 q)⁻¹ * partialV D r q) D :=
    hΩinv.mul (contDiffOn_partialV (n := 1) (hr2.of_le (by norm_num)) hU)
  refine ⟨hk, hQ, hΩc.mono hQD, hrc.mono hQD, hφc.mono hQD, fun q hq => hΩpos q (hQD hq), ?_⟩
  intro q hq
  obtain ⟨e1, e2, e3, e4, e5⟩ := heq q (hQD hq)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [eUV hφ2 q hq, eU hr2 hq, eV hφ2 hq, eV hr2 hq, eU hφ2 hq]; exact e1
  · rw [eUV hr2 q hq]; exact e2
  · rw [eUV hω2 q hq, eU hφ2 hq, eV hφ2 hq]; exact e3
  · have hc : EqOn (fun q => (Ω2 q)⁻¹ * partialU Q r q) (fun q => (Ω2 q)⁻¹ * partialU D r q) Q :=
      fun q' hq' => by simp only [eU hr2 hq']
    rw [partialU_congr hc hq, partialU_subset hQD hQ hq
      (differentiableWithinAt_of_contDiffOn hfluxU (by norm_num) (hQD hq)), eU hφ2 hq]
    exact e4
  · have hc : EqOn (fun q => (Ω2 q)⁻¹ * partialV Q r q) (fun q => (Ω2 q)⁻¹ * partialV D r q) Q :=
      fun q' hq' => by simp only [eV hr2 hq']
    rw [partialV_congr hc hq, partialV_subset hQD hQ hq
      (differentiableWithinAt_of_contDiffOn hfluxV (by norm_num) (hQD hq)), eV hφ2 hq]
    exact e5

/-- `IsC1WaveSolution` only depends on `A`, `B` through their values on `Q`. -/
lemma isC1WaveSolution_congr {Λ u₀ u₁ v₀ v₁ : ℝ} {X A B A' B' : ℝ × ℝ → ℝ × ℝ × ℝ}
    (h : Goursat.IsC1WaveSolution Λ u₀ u₁ v₀ v₁ X A B)
    (hA : EqOn A A' (uIcc u₀ u₁ ×ˢ uIcc v₀ v₁)) (hB : EqOn B B' (uIcc u₀ u₁ ×ˢ uIcc v₀ v₁)) :
    Goursat.IsC1WaveSolution Λ u₀ u₁ v₀ v₁ X A' B' := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  refine ⟨h1, h2.congr hA.symm, h3.congr hB.symm, fun p hp => ?_, fun p hp => ?_, fun p hp => ?_⟩
  · rw [← hA hp]; exact h4 p hp
  · rw [← hB hp]; exact h5 p hp
  · rw [← hA hp, ← hB hp]
    refine (h6 p hp).congr (fun t ht => ?_) ?_
    · exact (hA (show (p.1, t) ∈ uIcc u₀ u₁ ×ˢ uIcc v₀ v₁ from ⟨hp.1, ht⟩)).symm
    · exact (hA hp).symm

/-- Bridge ( note 4): a `C^k` double-null solution `(Ω², r, φ)` on `D` (frozen
`IsDoubleNullSolution`), restricted to a nondegenerate closed rectangle
`Q = uIcc u₀ u₁ ×ˢ uIcc v₀ v₁ ⊆ D` on which `r ≥ r₀ > 0`, is a `C¹` solution of the reduced wave
system on `Q` with `X = (r, log Ω², φ)`, `A = ∂_u X` and `B = ∂_v X`, the partials taken within
`D` (frozen `partialU D`, `partialV D`). -/
theorem isC1WaveSolution_of_doubleNull_subset {k : ℕ} {Λ r₀ u₀ u₁ v₀ v₁ : ℝ}
    {Ω2 r φ : ℝ × ℝ → ℝ} (hr₀ : 0 < r₀) (hu : u₀ ≠ u₁) (hv : v₀ ≠ v₁)
    (h : IsDoubleNullSolution k Λ D Ω2 r φ) (hQD : uIcc u₀ u₁ ×ˢ uIcc v₀ v₁ ⊆ D)
    (hr : ∀ p ∈ uIcc u₀ u₁ ×ˢ uIcc v₀ v₁, r₀ ≤ r p) :
    Goursat.IsC1WaveSolution Λ u₀ u₁ v₀ v₁ (fun p => (r p, Real.log (Ω2 p), φ p))
      (fun p => (partialU D r p, partialU D (fun q => Real.log (Ω2 q)) p, partialU D φ p))
      (fun p => (partialV D r p, partialV D (fun q => Real.log (Ω2 q)) p, partialV D φ p)) := by
  have hQ : UniqueDiffOn ℝ (uIcc u₀ u₁ ×ˢ uIcc v₀ v₁) :=
    (Goursat.uniqueDiffOn_uIcc_of_ne hu).prod (Goursat.uniqueDiffOn_uIcc_of_ne hv)
  have hres := isDoubleNullSolution_mono h hQD hQ
  have hW := Goursat.isC1WaveSolution_of_doubleNull hr₀ hu hv hres hr
  obtain ⟨hk, hU, hΩc, hrc, hφc, hΩpos, -⟩ := h
  have hk1 : (1 : WithTop ℕ∞) ≤ (k : WithTop ℕ∞) := by exact_mod_cast (show 1 ≤ k by omega)
  have hk1' : (1 : WithTop ℕ∞) ≤ ((k + 1 : ℕ) : WithTop ℕ∞) := by
    exact_mod_cast (show 1 ≤ k + 1 by omega)
  have hω : ContDiffOn ℝ k (fun q => Real.log (Ω2 q)) D :=
    hΩc.log (fun q hq => (hΩpos q hq).ne')
  have dr : ∀ q ∈ D, DifferentiableWithinAt ℝ r D q :=
    fun q hq => differentiableWithinAt_of_contDiffOn (hrc.of_le hk1') (by norm_num) hq
  have dω : ∀ q ∈ D, DifferentiableWithinAt ℝ (fun q => Real.log (Ω2 q)) D q :=
    fun q hq => differentiableWithinAt_of_contDiffOn (hω.of_le hk1) (by norm_num) hq
  have dφ : ∀ q ∈ D, DifferentiableWithinAt ℝ φ D q :=
    fun q hq => differentiableWithinAt_of_contDiffOn (hφc.of_le hk1) (by norm_num) hq
  refine isC1WaveSolution_congr hW (fun q hq => ?_) (fun q hq => ?_)
  · simp only [partialU_subset hQD hQ hq (dr q (hQD hq)),
      partialU_subset hQD hQ hq (dω q (hQD hq)), partialU_subset hQD hQ hq (dφ q (hQD hq))]
  · simp only [partialV_subset hQD hQ hq (dr q (hQD hq)),
      partialV_subset hQD hQ hq (dω q (hQD hq)), partialV_subset hQD hQ hq (dφ q (hQD hq))]

end Model2
end CriticalCollapse
