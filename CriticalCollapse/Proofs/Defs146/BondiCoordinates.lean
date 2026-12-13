module

public import CriticalCollapse.Proofs.Gt36R.Amended

@[expose] public section

namespace CriticalCollapse.Defs146

open Set

/-- Graph node P:bondi-coordinates, arXiv v1 L.919–921: the change
of coordinates from (u,v) to (u,r(u,v)). -/
def bondiCoordinates (r : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ × ℝ := (p.1, r p)

namespace Bondi

/-- Paper L.866–870: gamma = 2 exp(nu + lambda) in Bondi coordinates. -/
noncomputable def gamma (ν ell : ℝ × ℝ → ℝ) (q : ℝ × ℝ) : ℝ :=
  2 * Real.exp (ν q + ell q)

/-- Paper L.866–870: gammabar = exp(nu - lambda). -/
noncomputable def gammabar (ν ell : ℝ × ℝ → ℝ) (q : ℝ × ℝ) : ℝ :=
  Real.exp (ν q - ell q)

/-- Paper L.863–865: the Bondi metric evaluated on a tangent increment
(du,dr,dtheta). The radius is the second Bondi coordinate. -/
noncomputable def metric (ν ell : ℝ × ℝ → ℝ) (q : ℝ × ℝ)
    (du dr dtheta : ℝ) : ℝ :=
  -Real.exp (2 * ν q) * du ^ 2 - 2 * Real.exp (ν q + ell q) * du * dr +
    q.2 ^ 2 * dtheta ^ 2

/-- Paper L.873–875: the Hawking mass in Bondi coordinates. -/
noncomputable def mass (Λ : ℝ) (ν ell : ℝ × ℝ → ℝ) (q : ℝ × ℝ) : ℝ :=
  1 - 2 * gammabar ν ell q / gamma ν ell q - Λ * q.2 ^ 2

/-- Paper L.879–882: n = partial_u - gammabar/2 partial_r, represented
by its (u,r) coordinate components. -/
noncomputable def ingoingNull (ν ell : ℝ × ℝ → ℝ) (q : ℝ × ℝ) : ℝ × ℝ :=
  (1, -(1 / 2) * gammabar ν ell q)

/-- Paper L.877: the residual u-rescaling is fixed by nu=0 on the
zero-radius centre in the Bondi coordinate domain. -/
def centreNormalization (S : Set (ℝ × ℝ)) (ν : ℝ × ℝ → ℝ) : Prop :=
  ∀ q ∈ S, q.2 = 0 → ν q = 0

/-- Paper L.866–870: nu reconstructed from the double-null metric
relations gamma=Omega^2/r_v and gammabar=-2 r_u. This logarithmic body
is used on the real exponential ansatz sign domain, as in GT-36. -/
noncomputable def nuFromDoubleNull (D : Set (ℝ × ℝ))
    (Ω2 r : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  (Real.log ((Ω2 p / partialV D r p) / 2) + Real.log (-2 * partialU D r p)) / 2

/-- Paper L.866–870: lambda reconstructed from the same metric relations. -/
noncomputable def lambdaFromDoubleNull (D : Set (ℝ × ℝ))
    (Ω2 r : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  (Real.log ((Ω2 p / partialV D r p) / 2) - Real.log (-2 * partialU D r p)) / 2

/-- Paper L.860–866: a double-null field expressed in the new coordinates.
The inverse is the one-sided inverse on the qualified chart domain S;
GT-36 supplies its inverse laws and regularity on the image of S. -/
noncomputable def field (S : Set (ℝ × ℝ)) (r F : ℝ × ℝ → ℝ)
    (q : ℝ × ℝ) : ℝ := F (Function.invFunOn (bondiCoordinates r) S q)

/-- Paper L.866: nu as a field of (u,r). -/
noncomputable def nu (D S : Set (ℝ × ℝ)) (Ω2 r : ℝ × ℝ → ℝ) : ℝ × ℝ → ℝ :=
  field S r (nuFromDoubleNull D Ω2 r)

/-- Paper L.866: lambda as a field of (u,r). -/
noncomputable def lambda (D S : Set (ℝ × ℝ)) (Ω2 r : ℝ × ℝ → ℝ) : ℝ × ℝ → ℝ :=
  field S r (lambdaFromDoubleNull D Ω2 r)

/-- Paper L.866: the scalar field expressed in Bondi coordinates. -/
noncomputable def scalar (S : Set (ℝ × ℝ)) (r φ : ℝ × ℝ → ℝ) : ℝ × ℝ → ℝ :=
  field S r φ

/-- Graph node P:bondi-coordinates (arXiv v1 L.932–934): the two displayed
Bondi mass formulas agree for the defined exponential fields. -/
theorem mass_eq (Λ : ℝ) (ν ell : ℝ × ℝ → ℝ) (q : ℝ × ℝ) :
    mass Λ ν ell q = 1 - Real.exp (-2 * ell q) - Λ * q.2 ^ 2 := by
  have he : Real.exp (ν q - ell q) / Real.exp (ν q + ell q) =
      Real.exp (-2 * ell q) := by
    rw [← Real.exp_sub]
    congr 1
    ring
  unfold mass gammabar gamma
  rw [show 2 * Real.exp (ν q - ell q) / (2 * Real.exp (ν q + ell q)) =
      Real.exp (ν q - ell q) / Real.exp (ν q + ell q) by ring]
  rw [he]

/-- Graph node P:bondi-coordinates (arXiv v1 L.936): the source gauge and
zero centre mass give lambda=0, gamma=2 and gammabar=1 at the centre. -/
theorem centre_values {Λ : ℝ} {ν ell : ℝ × ℝ → ℝ} {q : ℝ × ℝ}
    (hr : q.2 = 0) (hν : ν q = 0) (hm : mass Λ ν ell q = 0) :
    ell q = 0 ∧ gamma ν ell q = 2 ∧ gammabar ν ell q = 1 := by
  rw [mass_eq, hr] at hm
  have he : Real.exp (-2 * ell q) = Real.exp 0 := by
    simpa using (show Real.exp (-2 * ell q) = 1 by nlinarith [hm])
  have hl : ell q = 0 := by
    have := Real.exp_injective he
    linarith
  exact ⟨hl, by simp [gamma, hν, hl], by simp [gammabar, hν, hl]⟩

/-- Graph node P:bondi-coordinates (arXiv v1 L.925–929): the source-facing
reconstruction has exactly the landed GT-36 metric relations. -/
theorem doubleNull_relations {D : Set (ℝ × ℝ)} {Ω2 r : ℝ × ℝ → ℝ}
    {p : ℝ × ℝ} (hγ : 0 < Gt36.bondiGamma D Ω2 r p)
    (hbar : 0 < Gt36.bondiGammabar D r p) :
    gamma (nuFromDoubleNull D Ω2 r) (lambdaFromDoubleNull D Ω2 r) p =
      Ω2 p / partialV D r p ∧
    gammabar (nuFromDoubleNull D Ω2 r) (lambdaFromDoubleNull D Ω2 r) p =
      -2 * partialU D r p := by
  obtain ⟨h₁, h₂⟩ := Gt36Q.Chart.gt36_metric_relations hγ hbar
  exact ⟨h₁.symm, h₂.symm⟩

/-- Paper L.881–882: the action of n on a Bondi field, using derivatives
within the stated Bondi domain. -/
noncomputable def ingoingNullAction (S : Set (ℝ × ℝ)) (ν ell F : ℝ × ℝ → ℝ)
    (q : ℝ × ℝ) : ℝ :=
  partialU S F q - (1/2) * gammabar ν ell q * partialV S F q

/-- Graph node P:bondi-coordinates (arXiv v1 L.938–941): the defined
outgoing coordinate direction is null for the defined Bondi metric. -/
theorem outgoing_null (ν ell : ℝ × ℝ → ℝ) (q : ℝ × ℝ) :
    metric ν ell q 0 1 0 = 0 := by
  simp [metric]

/-- Graph node P:bondi-coordinates (arXiv v1 L.938–941): the defined
ingoing vector is null for the defined Bondi metric. -/
theorem ingoing_null (ν ell : ℝ × ℝ → ℝ) (q : ℝ × ℝ) :
    metric ν ell q (ingoingNull ν ell q).1 (ingoingNull ν ell q).2 0 = 0 := by
  have he : Real.exp (ν q + ell q) * Real.exp (ν q - ell q) =
      Real.exp (2 * ν q) := by
    rw [← Real.exp_add]
    congr 1
    ring
  simp only [metric, ingoingNull, gammabar, one_pow, mul_one, zero_pow (by decide : 2 ≠ 0),
    mul_zero, add_zero]
  linear_combination he

end Bondi
end CriticalCollapse.Defs146
