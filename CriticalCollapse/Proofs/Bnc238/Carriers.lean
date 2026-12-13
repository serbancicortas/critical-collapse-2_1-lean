module

public import CriticalCollapse.Proofs.Bnc238.DataQuotient

/-!
# BNC09-00#corrector: source carriers

Source: L.102–132 (BNC09-00, steps 1–4). This file defines the linearised
map `Ψ`, the affine set `𝔅′`, the shifted solution `X_h`, the
difference quotient `D_h` and the corrector `Z_h`, following the source lines cited in each
docstring and using the GT-CT-14 carriers
(`GtCt14.Triple`, `gtCt14Map`, `sideD`, `sideS`, `centreA`, `loc4R`, the sources
`radiusSource`, `lapseSource`, `scalarSource`, all on `Δ_J = deltaJ t₀ δ` in `(ρ,t)` coordinates,
`partialU = ∂_ρ`, `partialV = ∂_t` within `Δ_J`). The class `𝒱` is
`LocBnc149.bnc0900ClassV`.
-/

@[expose] public section

namespace CriticalCollapse.Bnc238

open Set Loc4 Loc4b GtCt14 Abel SmallSet2.Unique

/--: the `t`-translate `f_h(ρ,t) := f(ρ, t+h)` of a field. -/
def fieldShift (h : ℝ) (f : ℝ × ℝ → ℝ) : ℝ × ℝ → ℝ := fun p => f (p + (0, h))

/--: `X_h(ρ,t) := X(ρ,t+h)` for `X = (r, ω, φ)`. -/
def tripleShift (h : ℝ) (X : Triple) : Triple :=
  (fieldShift h X.1, fieldShift h X.2.1, fieldShift h X.2.2)

/--: the difference quotient `D_h := (X_h − X)/h`, componentwise. -/
noncomputable def bnc0900Dh (h : ℝ) (X : Triple) : Triple :=
  (fun p => (fieldShift h X.1 p - X.1 p) / h, fun p => (fieldShift h X.2.1 p - X.2.1 p) / h,
    fun p => (fieldShift h X.2.2 p - X.2.2 p) / h)

/--: the corrector `Z_h := D_h − Y − (0, 0, A[G_h])`, with
`G_h = (F_h − F)/h − F′` (`bnc0900Gh`, `F′` within `I = [t₀, t₀+δ]`). -/
noncomputable def bnc0900Zh (t₀ δ : ℝ) (F : ℝ → ℝ) (h : ℝ) (X Y : Triple) : Triple :=
  (fun p => (bnc0900Dh h X).1 p - Y.1 p, fun p => (bnc0900Dh h X).2.1 p - Y.2.1 p,
    fun p => (bnc0900Dh h X).2.2 p - Y.2.2 p - centreA (bnc0900Gh t₀ δ F h) p)

/--: the linearised radius source `H_r′Y = 2|Λ|e^ω (r Y_ω + Y_r)` at `X`. -/
noncomputable def linRadiusSource (Λ : ℝ) (X Y : Triple) (p : ℝ × ℝ) : ℝ :=
  2 * |Λ| * Real.exp (X.2.1 p) * (X.1 p * Y.2.1 p + Y.1 p)

/--: the linearised lapse source
`H_ω′Y = 2φ_t Y_{φ,t} − 2φ_ρ Y_{φ,ρ} + 2|Λ|e^ω Y_ω` at `X` (partials within `Δ_J`). -/
noncomputable def linLapseSource (Λ t₀ δ : ℝ) (X Y : Triple) (p : ℝ × ℝ) : ℝ :=
  2 * partialV (deltaJ t₀ δ) X.2.2 p * partialV (deltaJ t₀ δ) Y.2.2 p -
    2 * partialU (deltaJ t₀ δ) X.2.2 p * partialU (deltaJ t₀ δ) Y.2.2 p +
    2 * |Λ| * Real.exp (X.2.1 p) * Y.2.1 p

/--: the linearised scalar source at `X`,
`N′Y = −(R_ρ/R) Y_{φ,ρ} + (R_t/R) Y_{φ,t} − φ_ρ (Y_{R,ρ} − R_ρ Y_R/R)/R
  + φ_t (Y_{R,t} − R_t Y_R/R)/R`,
with `R = r/ρ` and `Y_R := Y_r/ρ`, both taken as the regular radial average
`loc4R ∫₀¹ ∂_ρ(·)(sρ,t) ds`, equal to `(·)/ρ` off `Γ` for fields vanishing on
`Γ`, the form used by the GT-CT-14 source `scalarSource`). -/
noncomputable def linScalarSource (t₀ δ : ℝ) (X Y : Triple) (p : ℝ × ℝ) : ℝ :=
  let D := deltaJ t₀ δ
  let R := loc4R t₀ δ X.1
  let YR := loc4R t₀ δ Y.1
  (partialV D R p / R p) * partialV D Y.2.2 p - (partialU D R p / R p) * partialU D Y.2.2 p -
    partialU D X.2.2 p * (partialU D YR p - partialU D R p * YR p / R p) / R p +
    partialV D X.2.2 p * (partialV D YR p - partialV D R p * YR p / R p) / R p

/--: the linearisation `DΦ₀_X Y := (D[H_r′Y], D[H_ω′Y], S[N′Y])` of the
data-free part `Φ₀` of the GT-CT-14 map `Φ(X) = Φ₀(X) + (0, 0, A[F])` (`gtCt14Map`). -/
noncomputable def linPhi0 (Λ t₀ δ : ℝ) (X Y : Triple) : Triple :=
  (sideD (linRadiusSource Λ X Y), sideD (linLapseSource Λ t₀ δ X Y),
    sideS (linScalarSource t₀ δ X Y))

/--: the linearised map `Ψ(Y) := DΦ₀_X·Y + (0, 0, A[F′])`, with `F′` the
derivative of `F` within `I = [t₀, t₀+δ]`. -/
noncomputable def bnc0900Psi (Λ t₀ δ : ℝ) (F : ℝ → ℝ) (X Y : Triple) : Triple :=
  ((linPhi0 Λ t₀ δ X Y).1, (linPhi0 Λ t₀ δ X Y).2.1,
    fun p => centreA (derivWithin F (Icc t₀ (t₀ + δ))) p + (linPhi0 Λ t₀ δ X Y).2.2 p)

/--: the affine set `𝔅′ := (0, 0, A[F′]) + 𝒱 ∩ (C³ × C² × C²)` on `Δ_J`. -/
def bnc0900BPrime (t₀ δ : ℝ) (F : ℝ → ℝ) : Set Triple :=
  {Y | (ContDiffOn ℝ 3 Y.1 (deltaJ t₀ δ) ∧ ContDiffOn ℝ 2 Y.2.1 (deltaJ t₀ δ) ∧
      ContDiffOn ℝ 2 (fun p => Y.2.2 p - centreA (derivWithin F (Icc t₀ (t₀ + δ))) p)
        (deltaJ t₀ δ)) ∧
    ((Y.1, Y.2.1, fun p => Y.2.2 p - centreA (derivWithin F (Icc t₀ (t₀ + δ))) p) : Triple) ∈
      LocBnc149.bnc0900ClassV (deltaJ t₀ δ)}

end CriticalCollapse.Bnc238
