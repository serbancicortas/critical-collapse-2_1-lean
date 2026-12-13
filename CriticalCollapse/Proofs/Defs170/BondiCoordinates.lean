module

public import CriticalCollapse.Proofs.Gt36R.Amended

@[expose] public section

namespace CriticalCollapse.Defs170

open Set

/-- Graph node P:bondi-coordinates, arXiv v1 L.919–921: the change
of coordinates from (u,v) to (u,r(u,v)). -/
def bondiCoordinates (r : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ × ℝ := (p.1, r p)

namespace Bondi

/-- A qualified Bondi chart (GT-36 chart clause; arXiv v1 L.919–921),
over the ambient domain `D` and lapse `Ω²`: a source set on which the map
`bondiCoordinates r` is a bijection onto its image, with the source conditions
`d_v r > 0` and `Ω² > 0` (standing double-null positivity) at every
chart point, so that gamma = Ω²/d_v r is positive and mass is well defined. The
injectivity witness is part of the object, so the inverse used to express fields
in the new coordinates is the unique preimage at every image point. -/
structure Chart (D : Set (ℝ × ℝ)) (Ω2 r : ℝ × ℝ → ℝ) where
  /-- The qualified chart source set. -/
  dom : Set (ℝ × ℝ)
  /-- `bondiCoordinates r` is a bijection of `dom` onto its image. -/
  bijOn : BijOn (bondiCoordinates r) dom (bondiCoordinates r '' dom)
  /-- The change of coordinates requires `d_v r > 0` on the chart. -/
  partialV_pos : ∀ p ∈ dom, 0 < partialV D r p
  /-- The standing positivity of the squared lapse on the chart. -/
  Ω2_pos : ∀ p ∈ dom, 0 < Ω2 p

/-- The Bondi domain: the image `bondiCoordinates r '' c.dom` of the qualified
chart. The source defines the Bondi fields only here (arXiv v1 L.919–925). -/
abbrev Dom {D : Set (ℝ × ℝ)} {Ω2 r : ℝ × ℝ → ℝ} (c : Chart D Ω2 r) : Type :=
  ↥(bondiCoordinates r '' c.dom)

/-- Paper L.866–870: gamma as the double-null quantity Omega^2/d_v r
(equation `gamma gamma bar in Bondi`, with gamma the primary unknown, L.869). -/
noncomputable def gammaFromDoubleNull (D : Set (ℝ × ℝ))
    (Ω2 r : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  Ω2 p / partialV D r p

/-- Paper L.866–870: gammabar = -2 d_u r. -/
noncomputable def gammabarFromDoubleNull (D : Set (ℝ × ℝ))
    (r : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  -2 * partialU D r p

/-- Paper L.866–870: nu reconstructed from the double-null metric
relations gamma=Omega^2/r_v and gammabar=-2 r_u. This logarithmic body
is meaningful only where gamma>0 and gammabar>0, which is the
carrier of the Bondi field `nu` below. -/
noncomputable def nuFromDoubleNull (D : Set (ℝ × ℝ))
    (Ω2 r : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  (Real.log (gammaFromDoubleNull D Ω2 r p / 2) +
    Real.log (gammabarFromDoubleNull D r p)) / 2

/-- Paper L.866–870: lambda reconstructed from the same metric relations. -/
noncomputable def lambdaFromDoubleNull (D : Set (ℝ × ℝ))
    (Ω2 r : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  (Real.log (gammaFromDoubleNull D Ω2 r p / 2) -
    Real.log (gammabarFromDoubleNull D r p)) / 2

/-- The sign domain of a qualified chart: the chart points where
gamma>0 and gammabar>0 (equivalently, d_u r<0 with Omega^2/d_v r>0), where
the real exponential metric representation of arXiv v1 L.922–929 holds. -/
def signSet {D : Set (ℝ × ℝ)} {Ω2 r : ℝ × ℝ → ℝ}
    (c : Chart D Ω2 r) : Set (ℝ × ℝ) :=
  {p | p ∈ c.dom ∧ 0 < gammaFromDoubleNull D Ω2 r p ∧
    0 < gammabarFromDoubleNull D r p}

/-- The carrier of the real exponential Bondi fields `nu` and `lambda`: the
Bondi-coordinate image of the sign domain. -/
abbrev SignDom {D : Set (ℝ × ℝ)} {Ω2 r : ℝ × ℝ → ℝ}
    (c : Chart D Ω2 r) : Type :=
  ↥(bondiCoordinates r '' signSet c)

/-- The sign domain sits inside the chart domain. -/
theorem signSet_subset {D : Set (ℝ × ℝ)} {Ω2 r : ℝ × ℝ → ℝ}
    (c : Chart D Ω2 r) : signSet c ⊆ c.dom := fun _ hp => hp.1

/-- Inclusion of the sign-domain carrier into the Bondi domain. -/
def SignDom.toDom {D : Set (ℝ × ℝ)} {Ω2 : ℝ × ℝ → ℝ} {r : ℝ × ℝ → ℝ}
    {c : Chart D Ω2 r} (q : SignDom c) : Dom c :=
  ⟨q.1, image_mono (signSet_subset c) q.2⟩

/-- Paper L.860–866: a double-null function expressed in the new coordinates.
The inverse is the one-sided inverse on the qualified chart `c`. -/
noncomputable def fieldAt {D : Set (ℝ × ℝ)} {Ω2 r : ℝ × ℝ → ℝ} (c : Chart D Ω2 r) (F : ℝ × ℝ → ℝ)
    (q : ℝ × ℝ) : ℝ :=
  F (Function.invFunOn (bondiCoordinates r) c.dom q)

/-- Paper L.860–866: a double-null field expressed in the new coordinates,
as a function on the Bondi domain of the chart `c` only. -/
noncomputable def field {D : Set (ℝ × ℝ)} {Ω2 r : ℝ × ℝ → ℝ} (c : Chart D Ω2 r) (F : ℝ × ℝ → ℝ)
    (q : Dom c) : ℝ :=
  fieldAt c F q.1

/-- The chart witness makes `invFunOn` the unique preimage: for every chart
point `p`, the transported field at `bondiCoordinates r p` is `F p`. -/
theorem fieldAt_chart {D : Set (ℝ × ℝ)} {Ω2 r : ℝ × ℝ → ℝ} (c : Chart D Ω2 r) (F : ℝ × ℝ → ℝ)
    {p : ℝ × ℝ} (hp : p ∈ c.dom) : fieldAt c F (bondiCoordinates r p) = F p := by
  have h : Function.invFunOn (bondiCoordinates r) c.dom (bondiCoordinates r p) = p :=
    c.bijOn.injOn.leftInvOn_invFunOn hp
  simp only [fieldAt, h]

/-- On a qualified chart, the denominator `d_v r` is nonzero at every chart
point. -/
theorem Chart.partialV_ne_zero {D : Set (ℝ × ℝ)} {Ω2 r : ℝ × ℝ → ℝ}
    (c : Chart D Ω2 r) {p : ℝ × ℝ} (hp : p ∈ c.dom) : partialV D r p ≠ 0 :=
  (c.partialV_pos p hp).ne'

/-- On a qualified chart, gamma = Ω²/d_v r is positive at every chart point. -/
theorem Chart.gammaFromDoubleNull_pos {D : Set (ℝ × ℝ)} {Ω2 r : ℝ × ℝ → ℝ}
    (c : Chart D Ω2 r) {p : ℝ × ℝ} (hp : p ∈ c.dom) :
    0 < gammaFromDoubleNull D Ω2 r p :=
  div_pos (c.Ω2_pos p hp) (c.partialV_pos p hp)

/-- Paper L.866–870: gamma as a field of (u,r) on the Bondi domain. -/
noncomputable def gamma {D : Set (ℝ × ℝ)} {Ω2 r : ℝ × ℝ → ℝ}
    (c : Chart D Ω2 r) : Dom c → ℝ :=
  field c (gammaFromDoubleNull D Ω2 r)

/-- Paper L.866–870: gammabar as a field of (u,r) on the Bondi domain. -/
noncomputable def gammabar {D : Set (ℝ × ℝ)} {Ω2 r : ℝ × ℝ → ℝ}
    (c : Chart D Ω2 r) : Dom c → ℝ :=
  field c (gammabarFromDoubleNull D r)

/-- On a qualified chart, the Bondi field gamma is positive at every point of
the Bondi domain, so the mass quotient has a nonzero denominator. -/
theorem gamma_pos {D : Set (ℝ × ℝ)} {Ω2 r : ℝ × ℝ → ℝ}
    (c : Chart D Ω2 r) (q : Dom c) : 0 < gamma c q := by
  obtain ⟨_, p, hp, hq⟩ := q
  subst hq
  simp only [gamma, field, fieldAt_chart c _ hp]
  exact c.gammaFromDoubleNull_pos hp

/-- Paper L.866: nu as a real field of (u,r) on the sign domain image. -/
noncomputable def nu {D : Set (ℝ × ℝ)} {Ω2 r : ℝ × ℝ → ℝ}
    (c : Chart D Ω2 r) (q : SignDom c) : ℝ :=
  fieldAt c (nuFromDoubleNull D Ω2 r) q.1

/-- Paper L.866: lambda as a real field of (u,r) on the sign domain image. -/
noncomputable def lambda {D : Set (ℝ × ℝ)} {Ω2 r : ℝ × ℝ → ℝ}
    (c : Chart D Ω2 r) (q : SignDom c) : ℝ :=
  fieldAt c (lambdaFromDoubleNull D Ω2 r) q.1

/-- Paper L.866: the scalar field expressed in Bondi coordinates, on the
Bondi domain. -/
noncomputable def scalar {D : Set (ℝ × ℝ)} {Ω2 r : ℝ × ℝ → ℝ} (c : Chart D Ω2 r) (φ : ℝ × ℝ → ℝ) :
    Dom c → ℝ :=
  field c φ

/-- Paper L.863–865: the Bondi metric evaluated on a tangent increment
(du,dr,dtheta), with the exponential coefficients on the sign domain.
The radius is the second Bondi coordinate. -/
noncomputable def metric {D : Set (ℝ × ℝ)} {Ω2 r : ℝ × ℝ → ℝ}
    (c : Chart D Ω2 r) (q : SignDom c) (du dr dtheta : ℝ) : ℝ :=
  -Real.exp (2 * nu c q) * du ^ 2 -
    2 * Real.exp (nu c q + lambda c q) * du * dr +
    q.1.2 ^ 2 * dtheta ^ 2

/-- Paper L.873–875: the Hawking mass in Bondi coordinates,
m = 1 - 2 gammabar/gamma - Lambda r^2, on the Bondi domain. -/
noncomputable def mass (Λ : ℝ) {D : Set (ℝ × ℝ)} {Ω2 r : ℝ × ℝ → ℝ}
    (c : Chart D Ω2 r) (q : Dom c) : ℝ :=
  1 - 2 * gammabar c q / gamma c q - Λ * q.1.2 ^ 2

/-- Paper L.879–882: n = partial_u - gammabar/2 partial_r, represented
by its (u,r) coordinate components. -/
noncomputable def ingoingNull {D : Set (ℝ × ℝ)} {Ω2 r : ℝ × ℝ → ℝ}
    (c : Chart D Ω2 r) (q : Dom c) : ℝ × ℝ :=
  (1, -(1 / 2) * gammabar c q)

/-- Paper L.877: the residual u-rescaling is fixed by nu=0 on the
zero-radius centre in the Bondi coordinate domain (where nu is defined). -/
def centreNormalization {D : Set (ℝ × ℝ)} {Ω2 r : ℝ × ℝ → ℝ}
    (c : Chart D Ω2 r) : Prop :=
  ∀ q : SignDom c, q.1.2 = 0 → nu c q = 0

/-- On the sign domain, gamma = 2 exp(nu+lambda) (arXiv v1 L.928). -/
theorem gamma_eq_exp {D : Set (ℝ × ℝ)} {Ω2 r : ℝ × ℝ → ℝ}
    (c : Chart D Ω2 r) (q : SignDom c) :
    gamma c q.toDom = 2 * Real.exp (nu c q + lambda c q) := by
  obtain ⟨_, p, hp, hq⟩ := q
  subst hq
  have hinv := fieldAt_chart c (gammaFromDoubleNull D Ω2 r) hp.1
  have := Gt36Q.Chart.gt36_metric_relations hp.2.1 hp.2.2
  simp only [gamma, field, SignDom.toDom, nu, lambda, hinv, fieldAt_chart c _ hp.1]
  exact this.1

/-- On the sign domain, gammabar = exp(nu-lambda) (arXiv v1 L.928). -/
theorem gammabar_eq_exp {D : Set (ℝ × ℝ)} {Ω2 r : ℝ × ℝ → ℝ}
    (c : Chart D Ω2 r) (q : SignDom c) :
    gammabar c q.toDom = Real.exp (nu c q - lambda c q) := by
  obtain ⟨_, p, hp, hq⟩ := q
  subst hq
  have := Gt36Q.Chart.gt36_metric_relations hp.2.1 hp.2.2
  simp only [gammabar, field, SignDom.toDom, nu, lambda, fieldAt_chart c _ hp.1]
  exact this.2

/-- Graph node P:bondi-coordinates (arXiv v1 L.932–934): the two displayed
Bondi mass formulas agree on the sign domain. -/
theorem mass_eq (Λ : ℝ) {D : Set (ℝ × ℝ)} {Ω2 r : ℝ × ℝ → ℝ}
    (c : Chart D Ω2 r) (q : SignDom c) :
    mass Λ c q.toDom =
      1 - Real.exp (-2 * lambda c q) - Λ * q.1.2 ^ 2 := by
  have he : Real.exp (nu c q - lambda c q) /
      Real.exp (nu c q + lambda c q) =
      Real.exp (-2 * lambda c q) := by
    rw [← Real.exp_sub]
    congr 1
    ring
  unfold mass
  rw [gamma_eq_exp, gammabar_eq_exp]
  rw [show 2 * Real.exp (nu c q - lambda c q) /
      (2 * Real.exp (nu c q + lambda c q)) =
      Real.exp (nu c q - lambda c q) /
      Real.exp (nu c q + lambda c q) by ring]
  rw [he]
  rfl

/-- Graph node P:bondi-coordinates (arXiv v1 L.936): the source gauge and
zero centre mass give lambda=0, gamma=2 and gammabar=1 at the centre. -/
theorem centre_values (Λ : ℝ) {D : Set (ℝ × ℝ)} {Ω2 r : ℝ × ℝ → ℝ}
    (c : Chart D Ω2 r) {q : SignDom c}
    (hr : q.1.2 = 0) (hν : nu c q = 0)
    (hm : mass Λ c q.toDom = 0) :
    lambda c q = 0 ∧ gamma c q.toDom = 2 ∧
      gammabar c q.toDom = 1 := by
  rw [mass_eq, hr] at hm
  have he : Real.exp (-2 * lambda c q) = Real.exp 0 := by
    simpa using (show Real.exp (-2 * lambda c q) = 1 by nlinarith [hm])
  have hl : lambda c q = 0 := by
    have := Real.exp_injective he
    linarith
  exact ⟨hl, by rw [gamma_eq_exp, hν, hl]; simp, by rw [gammabar_eq_exp, hν, hl]; simp⟩

/-- Graph node P:bondi-coordinates (arXiv v1 L.925–929): the source-facing
reconstruction has exactly the landed GT-36 metric relations, at points of the
 sign domain. -/
theorem doubleNull_relations {D : Set (ℝ × ℝ)} {Ω2 r : ℝ × ℝ → ℝ}
    {p : ℝ × ℝ} (hγ : 0 < gammaFromDoubleNull D Ω2 r p)
    (hbar : 0 < gammabarFromDoubleNull D r p) :
    2 * Real.exp (nuFromDoubleNull D Ω2 r p + lambdaFromDoubleNull D Ω2 r p) =
      Ω2 p / partialV D r p ∧
    Real.exp (nuFromDoubleNull D Ω2 r p - lambdaFromDoubleNull D Ω2 r p) =
      -2 * partialU D r p := by
  obtain ⟨h₁, h₂⟩ := Gt36Q.Chart.gt36_metric_relations hγ hbar
  exact ⟨h₁.symm, h₂.symm⟩

/-- Paper L.881–882: the action of n on a function F of the Bondi
coordinates, using derivatives within the stated Bondi domain `W` (they
depend only on F restricted to `W`). -/
noncomputable def ingoingNullAction {D : Set (ℝ × ℝ)} {Ω2 r : ℝ × ℝ → ℝ}
    (c : Chart D Ω2 r) (F : ℝ × ℝ → ℝ) (q : Dom c) : ℝ :=
  partialU (bondiCoordinates r '' c.dom) F q.1 -
    (1/2) * gammabar c q * partialV (bondiCoordinates r '' c.dom) F q.1

/-- Graph node P:bondi-coordinates (arXiv v1 L.938–941): the defined
outgoing coordinate direction is null for the defined Bondi metric. -/
theorem outgoing_null {D : Set (ℝ × ℝ)} {Ω2 r : ℝ × ℝ → ℝ}
    (c : Chart D Ω2 r) (q : SignDom c) : metric c q 0 1 0 = 0 := by
  simp [metric]

/-- Graph node P:bondi-coordinates (arXiv v1 L.938–941): the defined
ingoing vector is null for the defined Bondi metric on the sign domain. -/
theorem ingoing_null {D : Set (ℝ × ℝ)} {Ω2 r : ℝ × ℝ → ℝ}
    (c : Chart D Ω2 r) (q : SignDom c) :
    metric c q (ingoingNull c q.toDom).1 (ingoingNull c q.toDom).2 0 = 0 := by
  have he : Real.exp (nu c q + lambda c q) *
      Real.exp (nu c q - lambda c q) = Real.exp (2 * nu c q) := by
    rw [← Real.exp_add]
    congr 1
    ring
  simp only [metric, ingoingNull, gammabar_eq_exp, one_pow, mul_one,
    zero_pow (by decide : 2 ≠ 0), mul_zero, add_zero]
  linear_combination he

end Bondi
end CriticalCollapse.Defs170
