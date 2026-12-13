module

public import Mathlib
public import CriticalCollapse.Model.IsDoubleNullSolution
public import CriticalCollapse.Model.HawkingMass
public import CriticalCollapse.Model.CenterLine
public import CriticalCollapse.Model.IsDevelopment

@[expose] public section

/-!
# Display and definition nodes of the double-null model

Source displays of the paper (`source/amendments/main-2026-12-04.tex` L.737-823) and of WCC2
(the cited companion paper [WCC2], L.526-552), stated in the frozen carriers (in the quotient model,
a solution is `(Ω², r, φ)` on a domain `D ⊆ ℝ²` of double-null coordinates, and
`∂_u`, `∂_v` are the frozen `partialU D`, `partialV D`), together with the equivalence lemmas
identifying each display with the frozen definition that realizes it.
-/

namespace CriticalCollapse
namespace Model2

open Set

/-- The five double-null equations at a point `p`, written as in the source displays
(arXiv v1 L.823-829 `(wave equation phi)`-`(Ray v)`; WCC2 L.526-532), with `Ω⁻² = (Ω²)⁻¹`:
`2r ∂_u∂_v φ = -∂_u r ∂_v φ - ∂_v r ∂_u φ`, `2 ∂_u∂_v r = Λ Ω² r`,
`2 ∂_u∂_v log Ω² = -2 ∂_u φ ∂_v φ + Λ Ω²`, `∂_u(Ω⁻² ∂_u r) = -Ω⁻² r (∂_u φ)²`,
`∂_v(Ω⁻² ∂_v r) = -Ω⁻² r (∂_v φ)²`. -/
def DoubleNullSystemAt (Λ : ℝ) (D : Set (ℝ × ℝ)) (Ω2 r φ : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : Prop :=
  2 * r p * partialU D (partialV D φ) p =
      -partialU D r p * partialV D φ p - partialV D r p * partialU D φ p ∧
  2 * partialU D (partialV D r) p = Λ * Ω2 p * r p ∧
  2 * partialU D (partialV D (fun q => Real.log (Ω2 q))) p =
      -2 * partialU D φ p * partialV D φ p + Λ * Ω2 p ∧
  partialU D (fun q => (Ω2 q)⁻¹ * partialU D r q) p = -(Ω2 p)⁻¹ * r p * (partialU D φ p) ^ 2 ∧
  partialV D (fun q => (Ω2 q)⁻¹ * partialV D r q) p = -(Ω2 p)⁻¹ * r p * (partialV D φ p) ^ 2

/-- The display system agrees pointwise with the equation clause of the frozen
`IsDoubleNullSolution`. -/
lemma doubleNullSystemAt_iff {Λ : ℝ} {D : Set (ℝ × ℝ)} {Ω2 r φ : ℝ × ℝ → ℝ} {p : ℝ × ℝ} :
    DoubleNullSystemAt Λ D Ω2 r φ p ↔
      (2 * r p * partialU D (partialV D φ) p =
          -(partialU D r p * partialV D φ p) - partialV D r p * partialU D φ p ∧
        2 * partialU D (partialV D r) p = Λ * Ω2 p * r p ∧
        2 * partialU D (partialV D (fun q => Real.log (Ω2 q))) p =
          -2 * partialU D φ p * partialV D φ p + Λ * Ω2 p ∧
        partialU D (fun q => (Ω2 q)⁻¹ * partialU D r q) p =
          -((Ω2 p)⁻¹ * r p * partialU D φ p ^ 2) ∧
        partialV D (fun q => (Ω2 q)⁻¹ * partialV D r q) p =
          -((Ω2 p)⁻¹ * r p * partialV D φ p ^ 2)) := by
  unfold DoubleNullSystemAt
  simp only [neg_mul]

/-- **Graph node P:double-null-system** (`main-2026-12-04.tex` L.750-770): in the double-null
model (`g = -Ω² du dv + r² dθ²`) a `C^k` solution is exactly a positive
`C^k` lapse `Ω²`, `r ∈ C^{k+1}`, `φ ∈ C^k` on a domain with unique derivatives satisfying the
five displayed equations at every point; this is the frozen `IsDoubleNullSolution`. -/
theorem pDoubleNullSystem_iff {k : ℕ} {Λ : ℝ} {D : Set (ℝ × ℝ)} {Ω2 r φ : ℝ × ℝ → ℝ} :
    IsDoubleNullSolution k Λ D Ω2 r φ ↔
      2 ≤ k ∧ UniqueDiffOn ℝ D ∧ ContDiffOn ℝ k Ω2 D ∧ ContDiffOn ℝ (k + 1 : ℕ) r D ∧
        ContDiffOn ℝ k φ D ∧ (∀ p ∈ D, 0 < Ω2 p) ∧
        ∀ p ∈ D, DoubleNullSystemAt Λ D Ω2 r φ p := by
  unfold IsDoubleNullSolution
  simp only [doubleNullSystemAt_iff]

/-- **Graph node W2:double-null-equations** (`wcc.tex` L.526-532): the WCC2 display is the same
five-equation system; a `C^k` double-null solution in the frozen sense is exactly a solution of
the display system with the frozen regularity. -/
theorem w2DoubleNullEquations_iff {k : ℕ} {Λ : ℝ} {D : Set (ℝ × ℝ)} {Ω2 r φ : ℝ × ℝ → ℝ} :
    IsDoubleNullSolution k Λ D Ω2 r φ ↔
      2 ≤ k ∧ UniqueDiffOn ℝ D ∧ ContDiffOn ℝ k Ω2 D ∧ ContDiffOn ℝ (k + 1 : ℕ) r D ∧
        ContDiffOn ℝ k φ D ∧ (∀ p ∈ D, 0 < Ω2 p) ∧
        ∀ p ∈ D, DoubleNullSystemAt Λ D Ω2 r φ p :=
  pDoubleNullSystem_iff

/-- `C^k` circularly symmetric solution (paper Definition L.737-744), in the quotient model
in double-null coordinates on `D`: the quotient metric `ḡ = -Ω² du dv` is a `C^k` Lorentzian
metric (`Ω² ∈ C^k`, `Ω² > 0`), `r ∈ C^{k+1}`, `φ ∈ C^k`, `k ≥ 2`, and `(ḡ, r, φ)` satisfy the
Einstein-scalar system, which in double-null coordinates is the display system (L.764-770).
The smooth-manifold-with-boundary clause is carried by the coordinate domain `D` (with unique
derivatives, so that within-domain derivatives are the classical ones up to the boundary). -/
def IsCkCircSymmSolution (k : ℕ) (Λ : ℝ) (D : Set (ℝ × ℝ)) (Ω2 r φ : ℝ × ℝ → ℝ) : Prop :=
  2 ≤ k ∧ UniqueDiffOn ℝ D ∧
  (ContDiffOn ℝ k Ω2 D ∧ ∀ p ∈ D, 0 < Ω2 p) ∧
  ContDiffOn ℝ (k + 1 : ℕ) r D ∧ ContDiffOn ℝ k φ D ∧
  ∀ p ∈ D, DoubleNullSystemAt Λ D Ω2 r φ p

/-- **Graph node P:L737-definition** (`main-2026-12-04.tex` L.737-744): in the double-null
quotient model, a `C^k` circularly symmetric solution is exactly the frozen
`IsDoubleNullSolution k`. -/
theorem pL737Definition_iff {k : ℕ} {Λ : ℝ} {D : Set (ℝ × ℝ)} {Ω2 r φ : ℝ × ℝ → ℝ} :
    IsCkCircSymmSolution k Λ D Ω2 r φ ↔ IsDoubleNullSolution k Λ D Ω2 r φ := by
  rw [pDoubleNullSystem_iff]
  unfold IsCkCircSymmSolution
  constructor
  · rintro ⟨h1, h2, ⟨h3, h4⟩, h5, h6, h7⟩
    exact ⟨h1, h2, h3, h5, h6, h4, h7⟩
  · rintro ⟨h1, h2, h3, h5, h6, h4, h7⟩
    exact ⟨h1, h2, ⟨h3, h4⟩, h5, h6, h7⟩

/-- The Hawking mass as displayed (arXiv v1 L.832-834 `(Hawking mass double null)`, WCC2 L.535-537):
`m = 4 Ω⁻² ∂_u r ∂_v r - Λ r² + 1`. -/
noncomputable def hawkingMassDisplay (Λ : ℝ) (D : Set (ℝ × ℝ)) (Ω2 r : ℝ × ℝ → ℝ)
    (p : ℝ × ℝ) : ℝ :=
  4 * partialU D r p * partialV D r p / Ω2 p - Λ * r p ^ 2 + 1

/-- **Graph node W2:hawking-mass-double-null** (`wcc.tex` L.535-538), part 1: the displayed
Hawking mass is the frozen `hawkingMass`. -/
theorem w2HawkingMassDoubleNull_eq (Λ : ℝ) (D : Set (ℝ × ℝ)) (Ω2 r : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    hawkingMassDisplay Λ D Ω2 r p = hawkingMass Λ D Ω2 r p := by
  unfold hawkingMassDisplay hawkingMass
  rw [div_eq_mul_inv]; ring

/-- **Graph node W2:hawking-mass-double-null** (`wcc.tex` L.538), part 2: the imposed boundary
condition `m|_Γ = 0` is the regular-centre clause of the frozen `IsDevelopment` (centre
`Γ = D ∩ {u = v}`). -/
theorem w2HawkingMassDoubleNull_centre {k : ℕ} {Λ rIn : ℝ} {φd : ℝ → ℝ} {D : Set (ℝ × ℝ)}
    {Ω2 r φ : ℝ × ℝ → ℝ} (h : IsDevelopment k Λ rIn φd D Ω2 r φ) :
    ∀ p ∈ D, p ∈ centerLine → hawkingMassDisplay Λ D Ω2 r p = 0 := by
  intro p hp hc
  rw [w2HawkingMassDoubleNull_eq]
  exact h.2.2.2.2.2.2.2.1 p hp hc

/-- Renormalized outgoing derivative of the scalar field, `θ = √r ∂_v φ / ∂_v r` (arXiv v1 L.841-844
`(definition of theta)`; WCC2 L.546-548). Meaningful where `∂_v r ≠ 0` (the source's implicit
hypothesis); Lean's `x / 0 = 0` convention applies elsewhere. -/
noncomputable def renormDvPhi (D : Set (ℝ × ℝ)) (r φ : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  Real.sqrt (r p) * partialV D φ p / partialV D r p

/-- Renormalized lapse `γ = Ω² / ∂_v r` (arXiv v1 L.845-848 `(definition of gamma)`; WCC2
L.550-552). Meaningful where `∂_v r ≠ 0`. -/
noncomputable def renormLapse (D : Set (ℝ × ℝ)) (Ω2 r : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  Ω2 p / partialV D r p

/-- **Graph node P:def-theta-gamma** (`main-2026-12-04.tex` L.782-789): where `∂_v r ≠ 0`,
`θ` and `γ` are the unique numbers with `θ ∂_v r = √r ∂_v φ` and `γ ∂_v r = Ω²`. -/
theorem pDefThetaGamma (D : Set (ℝ × ℝ)) (Ω2 r φ : ℝ × ℝ → ℝ) {p : ℝ × ℝ}
    (hv : partialV D r p ≠ 0) :
    renormDvPhi D r φ p = Real.sqrt (r p) * partialV D φ p / partialV D r p ∧
    renormLapse D Ω2 r p = Ω2 p / partialV D r p ∧
    renormDvPhi D r φ p * partialV D r p = Real.sqrt (r p) * partialV D φ p ∧
    renormLapse D Ω2 r p * partialV D r p = Ω2 p := by
  refine ⟨rfl, rfl, ?_, ?_⟩
  · unfold renormDvPhi; field_simp
  · unfold renormLapse; field_simp

/-- **Graph node W2:definition-of-theta** (`wcc.tex` L.546-548): `θ := √r ∂_v φ / ∂_v r`. -/
theorem w2DefinitionOfTheta (D : Set (ℝ × ℝ)) (r φ : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    renormDvPhi D r φ p = Real.sqrt (r p) * partialV D φ p / partialV D r p := rfl

/-- **Graph node W2:definition-of-gamma** (`wcc.tex` L.550-552): `γ := Ω² / ∂_v r`. -/
theorem w2DefinitionOfGamma (D : Set (ℝ × ℝ)) (Ω2 r : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    renormLapse D Ω2 r p = Ω2 p / partialV D r p := rfl

/-- Centre-normalized double-null gauge (paper Definition L.807-811): the centre
`Γ = {p ∈ D | r p = 0}` is `D ∩ {u = v}`, and `∂_v r(u, u) = 1/2` on it. -/
def IsCenterNormalized (D : Set (ℝ × ℝ)) (r : ℝ × ℝ → ℝ) : Prop :=
  {p | p ∈ D ∧ r p = 0} = D ∩ centerLine ∧
  ∀ u : ℝ, (u, u) ∈ D → partialV D r (u, u) = 1 / 2

/-- A smooth function `φΓ` represents initial data at the centre (paper Definition L.813-818,
`(regularity at center for phi)`, `(regularity at center for Omega)`), in a centre-normalized
gauge: at every centre point `(u, u) ∈ D`, `φΓ` is smooth at `u`, `φ(u,u) = φΓ(u)`,
`∂_u φ(u,u) = ∂_v φ(u,u) = φΓ'(u)/2`, `Ω²(u,u) = 1` and `∂_u Ω²(u,u) = ∂_v Ω²(u,u) = 0`. -/
def HasCenterData (D : Set (ℝ × ℝ)) (Ω2 φ : ℝ × ℝ → ℝ) (φΓ : ℝ → ℝ) : Prop :=
  ∀ u : ℝ, (u, u) ∈ D →
    ContDiffAt ℝ (⊤ : ℕ∞) φΓ u ∧
    φ (u, u) = φΓ u ∧
    partialU D φ (u, u) = 1 / 2 * deriv φΓ u ∧ partialV D φ (u, u) = 1 / 2 * deriv φΓ u ∧
    Ω2 (u, u) = 1 ∧ partialU D Ω2 (u, u) = 0 ∧ partialV D Ω2 (u, u) = 0

/-- **Graph node P:data-at-center-definition** (`main-2026-12-04.tex` L.807-823), against the
frozen definitions: for a development (`IsDevelopment`), the clause `Γ = {u = v}` of centre
normalization is the regular-centre clause, so the gauge is centre-normalized iff
`∂_v r(u,u) = 1/2` at every centre point of `D`. -/
theorem pDataAtCenterDefinition_iff {k : ℕ} {Λ rIn : ℝ} {φd : ℝ → ℝ} {D : Set (ℝ × ℝ)}
    {Ω2 r φ : ℝ × ℝ → ℝ} (h : IsDevelopment k Λ rIn φd D Ω2 r φ) :
    IsCenterNormalized D r ↔ ∀ u : ℝ, (u, u) ∈ D → partialV D r (u, u) = 1 / 2 := by
  have hΓ : {p | p ∈ D ∧ r p = 0} = D ∩ centerLine := by
    ext p
    constructor
    · rintro ⟨hp, h0⟩; exact ⟨hp, ((h.2.2.2.2.2.2.1 p hp).2.1 h0)⟩
    · rintro ⟨hp, hc⟩; exact ⟨hp, ((h.2.2.2.2.2.2.1 p hp).2.2 hc)⟩
  unfold IsCenterNormalized
  exact ⟨fun h' => h'.2, fun h' => ⟨hΓ, h'⟩⟩

end Model2
end CriticalCollapse
