module

public import Mathlib
public import CriticalCollapse.Model.PartialU
public import CriticalCollapse.Model.PartialV

@[expose] public section

namespace CriticalCollapse.Ready141

open Set MeasureTheory

/-- The model-gauge cone `C = {0} × [0,2R]` from C3-FUTURE-CENTRE
§2.1 L.124-L.141. -/
def c3Cone (R : ℝ) : Set (ℝ × ℝ) := {0} ×ˢ Icc 0 (2 * R)

/-- Iterated within-domain `u` derivative used for the finite tuple, with the
ambient solution domain retained at every order. -/
noncomputable def c3UJet (D : Set (ℝ × ℝ)) (j : ℕ)
    (f : ℝ × ℝ → ℝ) : ℝ × ℝ → ℝ := Nat.iterate (partialU D) j f

/-- The finite list of source jets for the polynomial `S_j`: first the
`u`-jets of `r`, then their `v`-derivatives, followed by the `u`-jets of
`phi` of order below `j` and their `v`-derivatives. -/
noncomputable def c3JetInputs (D : Set (ℝ × ℝ)) (j : ℕ) (v : ℝ)
    (r phi : ℝ × ℝ → ℝ) : Fin (4 * j + 2) → ℝ := fun i =>
  if _h₁ : i.val < j + 1 then
    c3UJet D i.val r (0, v)
  else if _h₂ : i.val < 2 * (j + 1) then
    partialV D (c3UJet D (i.val - (j + 1)) r) (0, v)
  else if _h₃ : i.val < 3 * j + 2 then
    c3UJet D (i.val - 2 * (j + 1)) phi (0, v)
  else
    partialV D (c3UJet D (i.val - (3 * j + 2)) phi) (0, v)

/-- The mixed jets of a cone trace are the stated within-domain `v`
derivatives of the trace, C3-FUTURE-CENTRE §2.1 L.140-L.141. -/
noncomputable def c3MixedTrace (D : Set (ℝ × ℝ)) (a j : ℕ)
    (f : ℝ × ℝ → ℝ) : ℝ × ℝ → ℝ :=
  Nat.iterate (partialV D) a (c3UJet D j f)

/-- Graph node C3-TRANS#tuple (C3-FUTURE-CENTRE §2.1 L.124-L.141).
This Lean carrier packages the cone trace hierarchy (T0)-(T5) in the
model gauge; `source j v` denotes the source term `S_j` in (T5), which the
source characterizes as a polynomial in the listed lower transverse jets. -/
structure C3TransverseTuple (D : Set (ℝ × ℝ)) (Λ R : ℝ)
    (Ω2 r omega phi : ℝ × ℝ → ℝ) : Type where
  lambda_neg : Λ < 0
  cone_domain : c3Cone R ⊆ D
  radius_gauge : ∀ v ∈ Icc 0 (2 * R), r (0, v) = v / 2
  vertex_lapse : Ω2 (0, 0) = 1
  rayV : ∀ v ∈ Icc 0 (2 * R),
    partialV D omega (0, v) = v * (partialV D phi (0, v)) ^ 2 ∧
      omega (0, 0) = 0
  rayR : ∀ v ∈ Icc 0 (2 * R),
    partialU D r (0, v) = -1 / 2 + Λ / 4 *
      ∫ t in (0 : ℝ)..v, t * Ω2 (0, t) ∧
      partialU D r (0, v) ≤ -1 / 2
  scalarTransport :
    let G : ℝ → ℝ := fun v => -partialU D r (0, v) * partialV D phi (0, v)
    (∃ B : ℝ, ∀ v ∈ Icc 0 (2 * R),
      |partialU D phi (0, v)| ≤ B) ∧
    (∀ v ∈ Icc 0 (2 * R),
      partialU D phi (0, v) = ∫ x in (0 : ℝ)..1, G (v * x) * x ^ (-(1 / 2 : ℝ))) ∧
    (∀ h : ℝ → ℝ,
      (∀ v ∈ Icc 0 (2 * R),
        h v = ∫ x in (0 : ℝ)..1, G (v * x) * x ^ (-(1 / 2 : ℝ))) →
      ∀ v ∈ Icc 0 (2 * R), h v = partialU D phi (0, v))
  waveOmega : ∀ v ∈ Icc 0 (2 * R),
    partialV D (partialU D omega) (0, v) =
      -partialU D phi (0, v) * partialV D phi (0, v) + Λ / 2 * Ω2 (0, v) ∧
      partialU D omega (0, 0) = 0
  rayU : ∀ p ∈ D,
    c3UJet D 2 r p = partialU D omega p * partialU D r p -
      r p * (partialU D phi p) ^ 2
  source : ℕ → ℝ → ℝ
  sourcePolynomial : ∀ j : ℕ, (hj : 1 ≤ j) → (hj3 : j ≤ 3) →
    MvPolynomial (Fin (4 * j + 2)) ℝ
  source_isPolynomial : ∀ j : ℕ, (hj : 1 ≤ j) → (hj3 : j ≤ 3) →
    ∀ v ∈ Icc 0 (2 * R), source j v =
      MvPolynomial.eval (c3JetInputs D j v r phi) (sourcePolynomial j hj hj3)
  scalarHigher : ∀ j : ℕ, 1 ≤ j → j ≤ 3 → ∀ v ∈ Icc 0 (2 * R),
    2 * Real.sqrt (r (0, v)) *
      partialV D (fun p => Real.sqrt (r p) * c3UJet D j phi p) (0, v) =
        source j v
  omegaHigher : ∀ j : ℕ, 1 ≤ j → j ≤ 3 → ∀ v ∈ Icc 0 (2 * R),
    partialV D (c3UJet D j omega) (0, v) =
      -c3UJet D (j - 1) (fun p => partialU D phi p * partialV D phi p) (0, v) +
        Λ / 2 * c3UJet D (j - 1) Ω2 (0, v)
  radiusHigher : ∀ j : ℕ, 1 ≤ j → j ≤ 3 → ∀ p ∈ D,
    c3UJet D (j + 1) r p =
      c3UJet D (j - 1) (fun q =>
        partialU D omega q * partialU D r q - r q * (partialU D phi q) ^ 2) p

end CriticalCollapse.Ready141
