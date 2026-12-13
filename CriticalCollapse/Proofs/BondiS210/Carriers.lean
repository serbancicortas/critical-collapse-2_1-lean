module

public import CriticalCollapse.Proofs.BondiS210.Geometry

@[expose] public section

namespace CriticalCollapse.BondiS210

open Set Mg155 Cont180

/-- the image `Φ(S)` of the Bondi chart
`Φ(u,v) = (u_B(u), r(u,v))`, the Bondi domain on which `∂_u`, `∂_r` are taken (within it). -/
noncomputable def bondiImage (D : Set (ℝ × ℝ)) (r : ℝ × ℝ → ℝ) (S : Set (ℝ × ℝ)) : Set (ℝ × ℝ) :=
  chartMap (uB D r) r '' S

/-- MASS-GAP L1107: a double-null function `F` written in Bondi coordinates, `F ∘ Φ⁻¹`, with `Φ⁻¹` the
set-theoretic inverse `invFunOn` of the Bondi chart on `S` (as in `mgBondiGauge`). -/
noncomputable def bondiPullback (D : Set (ℝ × ℝ)) (r : ℝ × ℝ → ℝ) (S : Set (ℝ × ℝ))
    (F : ℝ × ℝ → ℝ) : ℝ × ℝ → ℝ :=
  fun q => F (Function.invFunOn (chartMap (uB D r) r) (S) q)

/-- `X := ∂_r φ`, the Bondi radial partial of
`φ ∘ Φ⁻¹` within `Φ(S)`. -/
noncomputable def bondiX (D : Set (ℝ × ℝ)) (r φ : ℝ × ℝ → ℝ) (S : Set (ℝ × ℝ)) : ℝ × ℝ → ℝ :=
  partialV (bondiImage D r S) (bondiPullback D r S φ)

/-- `w := ∂_u φ`, the Bondi `∂_u` at fixed `r`. -/
noncomputable def bondiW (D : Set (ℝ × ℝ)) (r φ : ℝ × ℝ → ℝ) (S : Set (ℝ × ℝ)) : ℝ × ℝ → ℝ :=
  partialU (bondiImage D r S) (bondiPullback D r S φ)

/-- `γ = Ω²/(u_B' ∂_v r)` as a Bondi field. -/
noncomputable def bondiGam (D : Set (ℝ × ℝ)) (Ω2 r : ℝ × ℝ → ℝ) (S : Set (ℝ × ℝ)) : ℝ × ℝ → ℝ :=
  bondiPullback D r S (bondiGammaB D Ω2 r)

/-- `γ̄ = -2 ∂_u r / u_B'` as a Bondi field. -/
noncomputable def bondiGamBar (D : Set (ℝ × ℝ)) (r : ℝ × ℝ → ℝ) (S : Set (ℝ × ℝ)) : ℝ × ℝ → ℝ :=
  bondiPullback D r S (bondiGammabarB D r)

/-- `Y := nφ = w - (γ̄/2) X` with
`n = ∂_u - (γ̄/2) ∂_r`. -/
noncomputable def bondiY (D : Set (ℝ × ℝ)) (r φ : ℝ × ℝ → ℝ) (S : Set (ℝ × ℝ)) : ℝ × ℝ → ℝ :=
  fun q => bondiW D r φ S q - 1 / 2 * bondiGamBar D r S q * bondiX D r φ S q

end CriticalCollapse.BondiS210
