module

public import CriticalCollapse.Proofs.BondiConv2.Null
public import CriticalCollapse.Proofs.Gt36.BondiInverse
public import CriticalCollapse.Proofs.Ident.DvLogGamma
public import CriticalCollapse.Proofs.GT03.ConstraintPropagation
public import CriticalCollapse.Proofs.DoubleNull.GT02

@[expose] public section

namespace CriticalCollapse.BdBondi

open Set Gt36

/-- Pullback of the radial Bondi derivative to a double-null chart (u,w),
 and arXiv v1 L.955. Its source domain is the
nonvanishing-w-radius region; `bdBondi_radial_conversion` identifies it with
the frozen radial partial on the actual Bondi image. -/
noncomputable def radial (D : Set (ℝ × ℝ)) (r f : ℝ × ℝ → ℝ)
    (p : ℝ × ℝ) : ℝ := partialV D f p / partialV D r p

/-- Graph node BD-Bondi, (I4): the radial
pullback is the actual within-domain Bondi derivative. -/
theorem bdBondi_radial_conversion {D : Set (ℝ × ℝ)} {r F : ℝ × ℝ → ℝ}
    (hD : UniqueDiffOn ℝ D) {p : ℝ × ℝ} (hp : p ∈ D)
    (hr : DifferentiableWithinAt ℝ r D p)
    (hF : DifferentiableWithinAt ℝ F (bondiMap r '' D) (bondiMap r p))
    (hv : partialV D r p ≠ 0) :
    radial D r (fun q => F (bondiMap r q)) p =
      partialV (bondiMap r '' D) F (bondiMap r p) :=
  (gt36_conversion_identities hD hp hr hF hv).1.symm

/-- Graph node BD-Bondi, (I4):
the w derivative is the radial derivative times the w derivative of r. -/
theorem bdBondi_chain_rule {D : Set (ℝ × ℝ)} {r F : ℝ × ℝ → ℝ}
    (hD : UniqueDiffOn ℝ D) {p : ℝ × ℝ} (hp : p ∈ D)
    (hr : DifferentiableWithinAt ℝ r D p)
    (hF : DifferentiableWithinAt ℝ F (bondiMap r '' D) (bondiMap r p)) :
    partialV D (fun q => F (bondiMap r q)) p =
      partialV (bondiMap r '' D) F (bondiMap r p) * partialV D r p :=
  (gt36_chain_rule hD hp hr hF).2

/-- Graph node BD-Bondi, (I1):
radial log gamma equals r times the square of radial phi. -/
theorem bdBondi_logGamma {k : ℕ} {Λ : ℝ} {D : Set (ℝ × ℝ)}
    {Ω2 r φ : ℝ × ℝ → ℝ} (hsol : IsDoubleNullSolution k Λ D Ω2 r φ)
    {p : ℝ × ℝ} (hp : p ∈ D) (hv : partialV D r p ≠ 0) :
    radial D r (fun q => Real.log (bondiGamma D Ω2 r q)) p =
      r p * (radial D r φ p) ^ 2 := by
  have h := Ident.pDvLogGamma_fst hsol hp hv
  change partialV D (fun q => Real.log (bondiGamma D Ω2 r q)) p = _ at h
  unfold radial
  rw [h]
  field_simp

/-- Graph node BD-Bondi, first (I2):
the w derivative of gammabar is minus Lambda Omega_w squared times r.
The closure-interior condition is the within-domain mixed-partial typing;
it is discharged for developments by `bdBondi_gammabar_w_development`. -/
theorem bdBondi_gammabar_w {k : ℕ} {Λ : ℝ} {D : Set (ℝ × ℝ)}
    {Ω2 r φ : ℝ × ℝ → ℝ} (hsol : IsDoubleNullSolution k Λ D Ω2 r φ)
    {p : ℝ × ℝ} (hp : p ∈ D) (hi : p ∈ closure (interior D)) :
    partialV D (bondiGammabar D r) p = -Λ * Ω2 p * r p := by
  have hr : ContDiffOn ℝ 2 r D := hsol.2.2.2.1.of_le (by
    have hk := hsol.1; norm_cast at hk ⊢; omega)
  have hd := DoubleNull.differentiableWithinAt_partialU hr hsol.2.1 hp
  change partialV D (fun q => -2 * partialU D r q) p = _
  rw [GT03.partialV_const_mul (-2) (hsol.2.1 p hp) hd,
    ← DoubleNull.partialU_partialV_comm hr hsol.2.1 hp hi]
  have hw := (hsol.2.2.2.2.2.2 p hp).2.1
  linarith

/-- Graph node BD-Bondi, first (I2) on a frozen development
: no additional geometric hypothesis. -/
theorem bdBondi_gammabar_w_development {k : ℕ} {Λ R : ℝ} {φd : ℝ → ℝ}
    {D : Set (ℝ × ℝ)} {Ω2 r φ : ℝ × ℝ → ℝ}
    (hdev : IsDevelopment k Λ R φd D Ω2 r φ) {p : ℝ × ℝ} (hp : p ∈ D) :
    partialV D (bondiGammabar D r) p = -Λ * Ω2 p * r p :=
  bdBondi_gammabar_w hdev.2.2.2.2.2.1 hp
    (DoubleNull.mem_closure_interior_of_isDevelopment hdev hp)

/-- Graph node BD-Bondi, radial (I2):
radial gammabar equals minus Lambda gamma times r. -/
theorem bdBondi_gammabar_radial {k : ℕ} {Λ : ℝ} {D : Set (ℝ × ℝ)}
    {Ω2 r φ : ℝ × ℝ → ℝ} (hsol : IsDoubleNullSolution k Λ D Ω2 r φ)
    {p : ℝ × ℝ} (hp : p ∈ D) (hi : p ∈ closure (interior D)) :
    radial D r (bondiGammabar D r) p = -Λ * bondiGamma D Ω2 r p * r p := by
  unfold radial
  rw [bdBondi_gammabar_w hsol hp hi]
  simp only [bondiGamma, div_eq_mul_inv]
  ring

/-- Graph node BD-Bondi, (I3):
the w derivative of the pulled-back null scalar derivative obeys the wave equation,
on the source's nonzero-radius domain. -/
theorem bdBondi_nullPhi_w {k : ℕ} {Λ : ℝ} {D : Set (ℝ × ℝ)}
    {Ω2 r φ : ℝ × ℝ → ℝ} (hsol : IsDoubleNullSolution k Λ D Ω2 r φ)
    {p : ℝ × ℝ} (hp : p ∈ D) (hi : p ∈ closure (interior D)) (hr : r p ≠ 0) :
    partialV D (partialU D φ) p =
      -(partialU D r p * partialV D φ p + partialV D r p * partialU D φ p) /
        (2 * r p) := by
  have hφ : ContDiffOn ℝ 2 φ D := hsol.2.2.2.2.1.of_le (by exact_mod_cast hsol.1)
  rw [← DoubleNull.partialU_partialV_comm hφ hsol.2.1 hp hi]
  apply (eq_div_iff (mul_ne_zero (by norm_num) hr)).2
  have hw := (hsol.2.2.2.2.2.2 p hp).1
  linarith

/-- Graph node BD-Bondi, calculus for (I2):
radial differentiation preserves equality on the source domain. -/
theorem radial_congr {D : Set (ℝ × ℝ)} {r f g : ℝ × ℝ → ℝ}
    (h : EqOn f g D) {p : ℝ × ℝ} (hp : p ∈ D) :
    radial D r f p = radial D r g p := by
  unfold radial
  rw [Calc.partialV_congr h hp]

/-- Graph node BD-Bondi, calculus for (I2):
radial differentiation obeys the product rule within the source domain. -/
theorem radial_mul {D : Set (ℝ × ℝ)} {r f g : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (hD : UniqueDiffWithinAt ℝ D p)
    (hf : DifferentiableWithinAt ℝ f D p) (hg : DifferentiableWithinAt ℝ g D p) :
    radial D r (fun q => f q * g q) p =
      radial D r f p * g p + f p * radial D r g p := by
  unfold radial
  rw [DoubleNull.partialV_mul hD hf hg]
  ring

/-- Graph node BD-Bondi, calculus for (I2):
constant factors pass through the radial derivative. -/
theorem radial_const_mul {D : Set (ℝ × ℝ)} {r f : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (c : ℝ) (hD : UniqueDiffWithinAt ℝ D p)
    (hf : DifferentiableWithinAt ℝ f D p) :
    radial D r (fun q => c * f q) p = c * radial D r f p := by
  unfold radial
  rw [GT03.partialV_const_mul c hD hf]
  ring

/-- Graph node BD-Bondi, calculus for (I2):
radial differentiation preserves sums. -/
theorem radial_add {D : Set (ℝ × ℝ)} {r f g : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (hD : UniqueDiffWithinAt ℝ D p)
    (hf : DifferentiableWithinAt ℝ f D p) (hg : DifferentiableWithinAt ℝ g D p) :
    radial D r (fun q => f q + g q) p = radial D r f p + radial D r g p := by
  unfold radial
  rw [DoubleNull.partialV_add hD hf hg]
  ring

/-- Graph node BD-Bondi, second radial (I2):
twice-radial gammabar is minus Lambda times gamma plus r times radial gamma. -/
theorem bdBondi_gammabar_radial_two {k : ℕ} {Λ : ℝ} {D : Set (ℝ × ℝ)}
    {Ω2 r φ : ℝ × ℝ → ℝ} (hsol : IsDoubleNullSolution k Λ D Ω2 r φ)
    (hi : D ⊆ closure (interior D)) (hv : ∀ p ∈ D, partialV D r p ≠ 0)
    {p : ℝ × ℝ} (hp : p ∈ D) :
    radial D r (radial D r (bondiGammabar D r)) p =
      -Λ * (bondiGamma D Ω2 r p + r p * radial D r (bondiGamma D Ω2 r) p) := by
  have hr : ContDiffOn ℝ 2 r D := hsol.2.2.2.1.of_le (by
    have hk := hsol.1; norm_cast at hk ⊢; omega)
  have hΩ1 : ContDiffOn ℝ 1 Ω2 D := hsol.2.2.1.of_le (by
    exact_mod_cast (show 1 ≤ k by have := hsol.1; omega))
  have hγ1 : ContDiffOn ℝ 1 (bondiGamma D Ω2 r) D :=
    hΩ1.div (Calc.contDiffOn_partialV hsol.2.1 hr) hv
  have dγ : DifferentiableWithinAt ℝ (bondiGamma D Ω2 r) D p :=
    hγ1.differentiableOn one_ne_zero p hp
  have dr := hr.differentiableOn (by norm_num) p hp
  rw [radial_congr (fun q hq => bdBondi_gammabar_radial hsol hq (hi hq)) hp]
  have he : (fun q => -Λ * bondiGamma D Ω2 r q * r q) =
      (fun q => -Λ * (bondiGamma D Ω2 r q * r q)) := by funext q; ring
  rw [he, radial_const_mul (f := fun q => bondiGamma D Ω2 r q * r q) (-Λ)
    (hsol.2.1 p hp) (dγ.mul dr),
    radial_mul (hsol.2.1 p hp) dγ dr]
  have hrr : radial D r r p = 1 := div_self (hv p hp)
  rw [hrr]
  ring

/-- Graph node BD-Bondi, third radial (I2):
three-radial gammabar is minus Lambda times twice radial gamma plus r
 times twice-radial gamma. Only source-domain regularity is used. -/
theorem bdBondi_gammabar_radial_three {k : ℕ} {Λ : ℝ} {D : Set (ℝ × ℝ)}
    {Ω2 r φ : ℝ × ℝ → ℝ} (hsol : IsDoubleNullSolution k Λ D Ω2 r φ)
    (hi : D ⊆ closure (interior D)) (hv : ∀ p ∈ D, partialV D r p ≠ 0)
    {p : ℝ × ℝ} (hp : p ∈ D) :
    radial D r (radial D r (radial D r (bondiGammabar D r))) p =
      -Λ * (2 * radial D r (bondiGamma D Ω2 r) p +
        r p * radial D r (radial D r (bondiGamma D Ω2 r)) p) := by
  have hr3 : ContDiffOn ℝ 3 r D := hsol.2.2.2.1.of_le (by
    have hk := hsol.1; norm_cast at hk ⊢; omega)
  have hγ2 : ContDiffOn ℝ 2 (bondiGamma D Ω2 r) D :=
    (hsol.2.2.1.of_le (by exact_mod_cast hsol.1)).div
      (Calc.contDiffOn_partialV hsol.2.1 hr3) hv
  have hRγ1 : ContDiffOn ℝ 1 (radial D r (bondiGamma D Ω2 r)) D :=
    (Calc.contDiffOn_partialV hsol.2.1 hγ2).div
      ((Calc.contDiffOn_partialV hsol.2.1 hr3).of_le (by norm_num)) hv
  have dγ := hγ2.differentiableOn (by norm_num) p hp
  have dRγ := hRγ1.differentiableOn one_ne_zero p hp
  have dr := hr3.differentiableOn (by norm_num) p hp
  rw [radial_congr (fun q hq => bdBondi_gammabar_radial_two hsol hi hv hq) hp,
    radial_const_mul (f := fun q => bondiGamma D Ω2 r q +
      r q * radial D r (bondiGamma D Ω2 r) q) (-Λ) (hsol.2.1 p hp) (dγ.add (dr.mul dRγ)),
    radial_add (g := fun q => r q * radial D r (bondiGamma D Ω2 r) q)
      (hsol.2.1 p hp) dγ (dr.mul dRγ),
    radial_mul (hsol.2.1 p hp) dr dRγ]
  have hrr : radial D r r p = 1 := div_self (hv p hp)
  rw [hrr]
  ring

/-- Graph node BD-Bondi, actual-coordinate (I1):
the radial log-gamma identity on the actual Bondi image, using the defining
coordinate pullback relations and within-domain differentiability only. -/
theorem bdBondi_logGamma_bondi {k : ℕ} {Λ : ℝ} {D : Set (ℝ × ℝ)}
    {Ω2 r φ γ Φ : ℝ × ℝ → ℝ} (hs : IsDoubleNullSolution k Λ D Ω2 r φ)
    (hγ : EqOn (fun q => γ (bondiMap r q)) (bondiGamma D Ω2 r) D)
    (hΦ : EqOn (fun q => Φ (bondiMap r q)) φ D)
    {p : ℝ × ℝ} (hp : p ∈ D) (hv : partialV D r p ≠ 0)
    (dγ : DifferentiableWithinAt ℝ γ (bondiMap r '' D) (bondiMap r p))
    (dΦ : DifferentiableWithinAt ℝ Φ (bondiMap r '' D) (bondiMap r p)) :
    partialV (bondiMap r '' D) (fun q => Real.log (γ q)) (bondiMap r p) =
      r p * (partialV (bondiMap r '' D) Φ (bondiMap r p))^2 := by
  have dr : DifferentiableWithinAt ℝ r D p :=
    hs.2.2.2.1.differentiableOn (by norm_num) p hp
  have hn : γ (bondiMap r p) ≠ 0 := by
    have he : γ (bondiMap r p) = bondiGamma D Ω2 r p := hγ hp
    rw [he]
    exact div_ne_zero (hs.2.2.2.2.2.1 p hp).ne' hv
  have dl := dγ.log hn
  rw [← bdBondi_radial_conversion hs.2.1 hp dr dl hv,
    ← bdBondi_radial_conversion hs.2.1 hp dr dΦ hv,
    radial_congr (fun q hq => congrArg Real.log (hγ hq)) hp,
    radial_congr hΦ hp]
  exact bdBondi_logGamma hs hp hv

/-- Graph node BD-Bondi, actual-coordinate radial (I2)
: the frozen Bondi radial derivative of gammabar
is minus Lambda times gamma times radius. -/
theorem bdBondi_gammabar_bondi {k : ℕ} {Λ : ℝ} {D : Set (ℝ × ℝ)}
    {Ω2 r φ γ γbar : ℝ × ℝ → ℝ} (hs : IsDoubleNullSolution k Λ D Ω2 r φ)
    (hγ : EqOn (fun q => γ (bondiMap r q)) (bondiGamma D Ω2 r) D)
    (hb : EqOn (fun q => γbar (bondiMap r q)) (bondiGammabar D r) D)
    {p : ℝ × ℝ} (hp : p ∈ D) (hi : p ∈ closure (interior D))
    (hv : partialV D r p ≠ 0)
    (db : DifferentiableWithinAt ℝ γbar (bondiMap r '' D) (bondiMap r p)) :
    partialV (bondiMap r '' D) γbar (bondiMap r p) =
      -Λ * γ (bondiMap r p) * r p := by
  have dr : DifferentiableWithinAt ℝ r D p :=
    hs.2.2.2.1.differentiableOn (by norm_num) p hp
  have he : γ (bondiMap r p) = bondiGamma D Ω2 r p := hγ hp
  rw [← bdBondi_radial_conversion hs.2.1 hp dr db hv, radial_congr hb hp, he]
  exact bdBondi_gammabar_radial hs hp hi

/-- Graph node BD-Bondi, actual null-scalar (I3)
: conversion of the named Bondi null vector followed
by the scalar wave equation gives the asserted w derivative. -/
theorem bdBondi_nullPhi_bondi {k : ℕ} {Λ : ℝ} {D : Set (ℝ × ℝ)}
    {Ω2 r φ Φ : ℝ × ℝ → ℝ} (hs : IsDoubleNullSolution k Λ D Ω2 r φ)
    (hΦ : EqOn (fun q => Φ (bondiMap r q)) φ D)
    (dΦ : DifferentiableOn ℝ Φ (bondiMap r '' D))
    {p : ℝ × ℝ} (hp : p ∈ D) (hi : p ∈ closure (interior D)) (hr : r p ≠ 0) :
    partialV D (fun q => BondiConv2.bondiN (bondiMap r '' D)
      (bondiGammabar D r q) Φ (bondiMap r q)) p =
      -(partialU D r p * partialV D φ p + partialV D r p * partialU D φ p) /
        (2 * r p) := by
  have he : EqOn (fun q => BondiConv2.bondiN (bondiMap r '' D)
      (bondiGammabar D r q) Φ (bondiMap r q)) (partialU D φ) D := by
    intro q hq
    change BondiConv2.bondiN (bondiMap r '' D)
      (bondiGammabar D r q) Φ (bondiMap r q) = partialU D φ q
    rw [BondiConv2.bondiNConversion hs.2.1 hq
      (hs.2.2.2.1.differentiableOn (by norm_num) q hq)
      (dΦ _ (mem_image_of_mem _ hq)), Calc.partialU_congr hΦ hq]
  rw [Calc.partialV_congr he hp]
  exact bdBondi_nullPhi_w hs hp hi hr

/-- Graph node BD-Bondi: all differential
identities (I1)–(I3) in their invariant double-null pullback form.
The Bondi chart is the region where r_w is nonzero. The quotient in (I3)
is evaluated off the zero-radius centre. (I4) is `bdBondi_chain_rule`. -/
theorem bdBondi {k : ℕ} {Λ : ℝ} {D : Set (ℝ × ℝ)} {Ω2 r φ : ℝ × ℝ → ℝ}
    (hs : IsDoubleNullSolution k Λ D Ω2 r φ)
    (hi : D ⊆ closure (interior D)) (hv : ∀ p ∈ D, partialV D r p ≠ 0)
    {p : ℝ × ℝ} (hp : p ∈ D) (hr : r p ≠ 0) :
    radial D r (fun q => Real.log (bondiGamma D Ω2 r q)) p =
      r p * (radial D r φ p)^2 ∧
    partialV D (bondiGammabar D r) p = -Λ * Ω2 p * r p ∧
    radial D r (bondiGammabar D r) p = -Λ * bondiGamma D Ω2 r p * r p ∧
    radial D r (radial D r (bondiGammabar D r)) p =
      -Λ * (bondiGamma D Ω2 r p + r p * radial D r (bondiGamma D Ω2 r) p) ∧
    radial D r (radial D r (radial D r (bondiGammabar D r))) p =
      -Λ * (2 * radial D r (bondiGamma D Ω2 r) p +
        r p * radial D r (radial D r (bondiGamma D Ω2 r)) p) ∧
    partialV D (partialU D φ) p =
      -(partialU D r p * partialV D φ p + partialV D r p * partialU D φ p) /
        (2 * r p) :=
  ⟨bdBondi_logGamma hs hp (hv p hp), bdBondi_gammabar_w hs hp (hi hp),
    bdBondi_gammabar_radial hs hp (hi hp), bdBondi_gammabar_radial_two hs hi hv hp,
    bdBondi_gammabar_radial_three hs hi hv hp, bdBondi_nullPhi_w hs hp (hi hp) hr⟩

/-- Graph node BD-Bondi, within-image domain typing (arXiv v1 L.921–929):
the actual Bondi image has unique derivatives wherever the radial coordinate
change has nonzero w derivative. This follows from the landed GT-36 differential. -/
theorem bdBondi_image_uniqueDiff {D : Set (ℝ × ℝ)} {r : ℝ × ℝ → ℝ}
    (hD : UniqueDiffOn ℝ D) (hr : DifferentiableOn ℝ r D)
    (hv : ∀ p ∈ D, partialV D r p ≠ 0) : UniqueDiffOn ℝ (bondiMap r '' D) := by
  let e : (ℝ × ℝ) → (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ) := fun p =>
    if h : partialV D r p ≠ 0 then
      bondiDifferentialEquiv (partialU D r p) (partialV D r p) h
    else ContinuousLinearEquiv.refl ℝ (ℝ × ℝ)
  have he : ∀ p ∈ D, HasFDerivWithinAt (bondiMap r)
      (e p : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) D p := by
    intro p hp
    dsimp [e]
    rw [dite_eq_left (hv p hp)]
    change HasFDerivWithinAt (bondiMap r)
      (bondiDifferential (partialU D r p) (partialV D r p)) D p
    have hd := (hasFDerivWithinAt_fst (𝕜 := ℝ) (p := p) (s := D)).prodMk
      (hr p hp).hasFDerivWithinAt
    change HasFDerivWithinAt (bondiMap r) ((ContinuousLinearMap.fst ℝ ℝ ℝ).prod
      (fderivWithin ℝ r D p)) D p at hd
    rw [Calc.fderivWithin_eq_partials] at hd
    exact hd
  exact hD.image he (fun p _ => (e p).surjective.denseRange)

/-- Graph node BD-Bondi, higher actual-coordinate (I2)
: both higher gammabar radial identities hold
with frozen within-image derivatives. The named Bondi fields have their source
coordinate pullbacks and source-domain regularity. No third derivative of
gammabar is assumed: its third radial identity follows by differentiation
of the proved first radial equation and the C2 gamma field. -/
theorem bdBondi_gammabar_bondi_higher {k : ℕ} {Λ : ℝ} {D : Set (ℝ × ℝ)}
    {Ω2 r φ γ γbar : ℝ × ℝ → ℝ} (hs : IsDoubleNullSolution k Λ D Ω2 r φ)
    (hi : D ⊆ closure (interior D)) (hv : ∀ p ∈ D, partialV D r p ≠ 0)
    (hγ : EqOn (fun p => γ (bondiMap r p)) (bondiGamma D Ω2 r) D)
    (hb : EqOn (fun p => γbar (bondiMap r p)) (bondiGammabar D r) D)
    (hγ2 : ContDiffOn ℝ 2 γ (bondiMap r '' D))
    (db : DifferentiableOn ℝ γbar (bondiMap r '' D)) :
    ∀ q ∈ bondiMap r '' D,
      partialV (bondiMap r '' D) (partialV (bondiMap r '' D) γbar) q =
        -Λ * (γ q + q.2 * partialV (bondiMap r '' D) γ q) ∧
      partialV (bondiMap r '' D)
        (partialV (bondiMap r '' D) (partialV (bondiMap r '' D) γbar)) q =
        -Λ * (2 * partialV (bondiMap r '' D) γ q +
          q.2 * partialV (bondiMap r '' D) (partialV (bondiMap r '' D) γ) q) := by
  let B := bondiMap r '' D
  have hB := bdBondi_image_uniqueDiff hs.2.1
    (hs.2.2.2.1.differentiableOn (by norm_num)) hv
  have hfirst : EqOn (partialV B γbar) (fun q => -Λ * (γ q * q.2)) B := by
    rintro q ⟨p,hp,rfl⟩
    have he := bdBondi_gammabar_bondi hs hγ hb hp (hi hp) (hv p hp)
      (db _ (mem_image_of_mem _ hp))
    change partialV B γbar (bondiMap r p) = _ at he ⊢
    change partialV B γbar (bondiMap r p) = -Λ * γ (bondiMap r p) * r p at he
    change partialV B γbar (bondiMap r p) = -Λ * (γ (bondiMap r p) * r p)
    rw [he]
    ring
  have hsnd : ∀ q ∈ B, partialV B (fun q : ℝ × ℝ => q.2) q = 1 := by
    intro q hq
    have hd := (hasFDerivWithinAt_snd (𝕜 := ℝ) (p := q) (s := B)).fderivWithin (hB q hq)
    simp [partialV,hd]
  have hsecond : EqOn (partialV B (partialV B γbar))
      (fun q => -Λ * (γ q + q.2 * partialV B γ q)) B := by
    intro q hq
    change partialV B (partialV B γbar) q = -Λ * (γ q + q.2 * partialV B γ q)
    have dγ : DifferentiableWithinAt ℝ γ B q := hγ2.differentiableOn (by norm_num) q hq
    rw [Calc.partialV_congr hfirst hq,
      GT03.partialV_const_mul (g := fun q : ℝ × ℝ => γ q * q.2)
        (-Λ) (hB q hq) (dγ.mul differentiableWithinAt_snd),
      DoubleNull.partialV_mul (hB q hq) dγ differentiableWithinAt_snd,hsnd q hq]
    ring
  intro q hq
  refine ⟨hsecond hq, ?_⟩
  have dγ : DifferentiableWithinAt ℝ γ B q := hγ2.differentiableOn (by norm_num) q hq
  have dVγ := (Calc.contDiffOn_partialV hB hγ2).differentiableOn one_ne_zero q hq
  rw [Calc.partialV_congr hsecond hq,
    GT03.partialV_const_mul (g := fun q => γ q + q.2 * partialV B γ q)
      (-Λ) (hB q hq) (dγ.add (differentiableWithinAt_snd.mul dVγ)),
    DoubleNull.partialV_add (g := fun q => q.2 * partialV B γ q)
      (hB q hq) dγ (differentiableWithinAt_snd.mul dVγ),
    DoubleNull.partialV_mul (hB q hq) differentiableWithinAt_snd dVγ,hsnd q hq]
  ring

/-- Graph node BD-Bondi: all six
invariant identities on an actual frozen development, with the domain
commutation geometry discharged rather than added as a premise. -/
theorem bdBondi_development {k : ℕ} {Λ R : ℝ} {d : ℝ → ℝ} {D : Set (ℝ × ℝ)} {Ω2 r φ : ℝ × ℝ → ℝ}
    (hdev : IsDevelopment k Λ R d D Ω2 r φ) (hv : ∀ p ∈ D, partialV D r p ≠ 0)
    {p : ℝ × ℝ} (hp : p ∈ D) (hr : r p ≠ 0) :
    radial D r (fun q => Real.log (bondiGamma D Ω2 r q)) p =
      r p * (radial D r φ p)^2 ∧
    partialV D (bondiGammabar D r) p = -Λ * Ω2 p * r p ∧
    radial D r (bondiGammabar D r) p = -Λ * bondiGamma D Ω2 r p * r p ∧
    radial D r (radial D r (bondiGammabar D r)) p =
      -Λ * (bondiGamma D Ω2 r p + r p * radial D r (bondiGamma D Ω2 r) p) ∧
    radial D r (radial D r (radial D r (bondiGammabar D r))) p =
      -Λ * (2 * radial D r (bondiGamma D Ω2 r) p +
        r p * radial D r (radial D r (bondiGamma D Ω2 r)) p) ∧
    partialV D (partialU D φ) p =
      -(partialU D r p * partialV D φ p + partialV D r p * partialU D φ p) /
        (2 * r p) :=
  bdBondi hdev.2.2.2.2.2.1
    (fun _ hp => DoubleNull.mem_closure_interior_of_isDevelopment hdev hp) hv hp hr

/-- Graph node BD-Bondi: all six
invariant identities on an ordinary open double-null chart. The usual chart
domain supplies its own mixed-partial geometry. -/
theorem bdBondi_openChart {k : ℕ} {Λ : ℝ} {D : Set (ℝ × ℝ)} {Ω2 r φ : ℝ × ℝ → ℝ}
    (hs : IsDoubleNullSolution k Λ D Ω2 r φ)
    (hopen : IsOpen D) (hv : ∀ p ∈ D, partialV D r p ≠ 0)
    {p : ℝ × ℝ} (hp : p ∈ D) (hr : r p ≠ 0) :
    radial D r (fun q => Real.log (bondiGamma D Ω2 r q)) p =
      r p * (radial D r φ p)^2 ∧
    partialV D (bondiGammabar D r) p = -Λ * Ω2 p * r p ∧
    radial D r (bondiGammabar D r) p = -Λ * bondiGamma D Ω2 r p * r p ∧
    radial D r (radial D r (bondiGammabar D r)) p =
      -Λ * (bondiGamma D Ω2 r p + r p * radial D r (bondiGamma D Ω2 r) p) ∧
    radial D r (radial D r (radial D r (bondiGammabar D r))) p =
      -Λ * (2 * radial D r (bondiGamma D Ω2 r) p +
        r p * radial D r (radial D r (bondiGamma D Ω2 r)) p) ∧
    partialV D (partialU D φ) p =
      -(partialU D r p * partialV D φ p + partialV D r p * partialU D φ p) /
        (2 * r p) := by
  apply bdBondi hs _ hv hp hr
  intro q hq
  exact subset_closure (hopen.interior_eq.symm ▸ hq)

end CriticalCollapse.BdBondi
