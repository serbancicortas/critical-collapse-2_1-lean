module

public import CriticalCollapse.Proofs.Ready141.C3Tuple

@[expose] public section

namespace CriticalCollapse.Defs162

open Set MeasureTheory Ready141

/-- The orders `j` for which the source defines `S_j`, C3-FUTURE-CENTRE
L.135–139: exactly `1 ≤ j ≤ 3`. -/
abbrev C3Order : Type := {j : ℕ // 1 ≤ j ∧ j ≤ 3}

/-- The fixed wave-scalar sources of C3-FUTURE-CENTRE L.135–139, in the
input ordering of `c3JetInputs`, defined only for the source orders
`1 ≤ j ≤ 3` (no value outside them). Leibniz expansion of
`2 r phi_uv + r_u phi_v + r_v phi_u = 0`, differentiated `j-1` times in u,
leaves `2 r phi_(v u^j) + r_v phi_(u^j)` on the left. The three right sides
below are that expansion for j = 1, 2, 3. -/
noncomputable def c3SourcePolynomial : (j : C3Order) → MvPolynomial (Fin (4 * j.val + 2)) ℝ
  | ⟨1, _⟩ => -MvPolynomial.X 1 * MvPolynomial.X 5
  | ⟨2, _⟩ => -3 * MvPolynomial.X 1 * MvPolynomial.X 9 -
      MvPolynomial.X 2 * MvPolynomial.X 8 - MvPolynomial.X 4 * MvPolynomial.X 7
  | ⟨3, _⟩ => -5 * MvPolynomial.X 1 * MvPolynomial.X 13 -
      4 * MvPolynomial.X 2 * MvPolynomial.X 12 -
      MvPolynomial.X 3 * MvPolynomial.X 11 -
      2 * MvPolynomial.X 5 * MvPolynomial.X 10 - MvPolynomial.X 6 * MvPolynomial.X 9

/-- The actual source S_j, C3-FUTURE-CENTRE L.135–139: evaluation of the
fixed differentiated wave polynomial on the lower cone jets, for the source
orders `1 ≤ j ≤ 3` only. -/
noncomputable def c3Source (D : Set (ℝ × ℝ)) (j : C3Order) (v : ℝ)
    (r phi : ℝ × ℝ → ℝ) : ℝ :=
  MvPolynomial.eval (c3JetInputs D j.val v r phi) (c3SourcePolynomial j)

/-- Graph node C3-TRANS#tuple (C3-FUTURE-CENTRE L.135–139):
the order-one fixed source is precisely the T2 wave source. -/
theorem c3Source_one (D : Set (ℝ × ℝ)) (v : ℝ) (r phi : ℝ × ℝ → ℝ) :
    c3Source D ⟨1, by omega⟩ v r phi =
      -c3UJet D 1 r (0,v) * partialV D (c3UJet D 0 phi) (0,v) := by
  simp [c3Source, c3SourcePolynomial, c3JetInputs]

/-- Graph node C3-TRANS#tuple (C3-FUTURE-CENTRE L.135–139):
the order-two fixed source is the once differentiated wave source. -/
theorem c3Source_two (D : Set (ℝ × ℝ)) (v : ℝ) (r phi : ℝ × ℝ → ℝ) :
    c3Source D ⟨2, by omega⟩ v r phi =
      -3 * c3UJet D 1 r (0,v) * partialV D (c3UJet D 1 phi) (0,v) -
      c3UJet D 2 r (0,v) * partialV D (c3UJet D 0 phi) (0,v) -
      partialV D (c3UJet D 1 r) (0,v) * c3UJet D 1 phi (0,v) := by
  simp [c3Source, c3SourcePolynomial, c3JetInputs]

/-- Graph node C3-TRANS#tuple (C3-FUTURE-CENTRE L.135–139):
the order-three fixed source is the twice differentiated wave source. -/
theorem c3Source_three (D : Set (ℝ × ℝ)) (v : ℝ) (r phi : ℝ × ℝ → ℝ) :
    c3Source D ⟨3, by omega⟩ v r phi =
      -5 * c3UJet D 1 r (0,v) * partialV D (c3UJet D 2 phi) (0,v) -
      4 * c3UJet D 2 r (0,v) * partialV D (c3UJet D 1 phi) (0,v) -
      c3UJet D 3 r (0,v) * partialV D (c3UJet D 0 phi) (0,v) -
      2 * partialV D (c3UJet D 1 r) (0,v) * c3UJet D 2 phi (0,v) -
      partialV D (c3UJet D 2 r) (0,v) * c3UJet D 1 phi (0,v) := by
  simp [c3Source, c3SourcePolynomial, c3JetInputs]

/-- C3-FUTURE-CENTRE L.135–139: the full Leibniz remainder after
moving `2 r phi_(v u^j) + r_v phi_(u^j)` to the left. The three sums come
from differentiating `r_u phi_v`, the non-leading terms of `2 r phi_uv`,
and the non-leading terms of `r_v phi_u`, respectively. -/
noncomputable def c3LeibnizSource (j : ℕ) (rU rVU phiU phiVU : ℕ → ℝ) : ℝ :=
  -(∑ i ∈ Finset.range j, (Nat.choose (j-1) i : ℝ)*rU (i+1)*phiVU (j-1-i)) -
  2*(∑ i ∈ Finset.range (j-1), (Nat.choose (j-1) (i+1) : ℝ)*rU (i+1)*phiVU (j-1-i)) -
  (∑ i ∈ Finset.range (j-1), (Nat.choose (j-1) (i+1) : ℝ)*rVU (i+1)*phiU (j-1-i))

/-- Graph node C3-TRANS#tuple (C3-FUTURE-CENTRE L.135–139): every
fixed polynomial in the public tuple is exactly the actual Leibniz remainder,
with the original within-domain jet functions as inputs. -/
theorem c3Source_eq_Leibniz (D : Set (ℝ × ℝ)) (v : ℝ) (r phi : ℝ × ℝ → ℝ)
    (j : C3Order) :
    c3Source D j v r phi = c3LeibnizSource j.val
      (fun i => c3UJet D i r (0,v))
      (fun i => partialV D (c3UJet D i r) (0,v))
      (fun i => c3UJet D i phi (0,v))
      (fun i => partialV D (c3UJet D i phi) (0,v)) := by
  obtain ⟨j, hj, hj3⟩ := j
  interval_cases j
  · rw [show (⟨1, hj, hj3⟩ : C3Order) = ⟨1, by omega⟩ from rfl, c3Source_one]
    simp [c3LeibnizSource]
  · rw [show (⟨2, hj, hj3⟩ : C3Order) = ⟨2, by omega⟩ from rfl, c3Source_two]
    simp [c3LeibnizSource, Finset.sum_range_succ]; ring
  · rw [show (⟨3, hj, hj3⟩ : C3Order) = ⟨3, by omega⟩ from rfl, c3Source_three]
    simp [c3LeibnizSource, Finset.sum_range_succ]; ring

/-- Graph node C3-TRANS#tuple (C3-FUTURE-CENTRE §2.1 L.124-L.141).
The source-defined cone trace hierarchy (T0)-(T5) in the model gauge,
with the fixed Leibniz-expanded source `c3Source`. All equations are on C. -/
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
  rayU : ∀ v ∈ Icc 0 (2 * R),
    c3UJet D 2 r (0, v) = partialU D omega (0, v) * partialU D r (0, v) -
      r (0, v) * (partialU D phi (0, v)) ^ 2
  scalarHigher : ∀ (j : ℕ) (hj : 1 ≤ j) (hj3 : j ≤ 3), ∀ v ∈ Icc 0 (2 * R),
    2 * Real.sqrt (r (0, v)) *
      partialV D (fun p => Real.sqrt (r p) * c3UJet D j phi p) (0, v) =
        c3Source D ⟨j, hj, hj3⟩ v r phi
  omegaHigher : ∀ j : ℕ, 1 ≤ j → j ≤ 3 → ∀ v ∈ Icc 0 (2 * R),
    partialV D (c3UJet D j omega) (0, v) =
      -c3UJet D (j - 1) (fun p => partialU D phi p * partialV D phi p) (0, v) +
        Λ / 2 * c3UJet D (j - 1) Ω2 (0, v)
  radiusHigher : ∀ j : ℕ, 1 ≤ j → j ≤ 3 → ∀ v ∈ Icc 0 (2 * R),
    c3UJet D (j + 1) r (0, v) =
      c3UJet D (j - 1) (fun q =>
        partialU D omega q * partialU D r q - r q * (partialU D phi q) ^ 2) (0, v)


end CriticalCollapse.Defs162
