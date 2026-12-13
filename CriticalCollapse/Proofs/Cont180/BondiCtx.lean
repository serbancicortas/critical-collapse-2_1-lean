module

public import CriticalCollapse.Proofs.Cont180.DnAlgebra4
public import CriticalCollapse.Proofs.GT03.Triangle
public import CriticalCollapse.Proofs.Model2.Restrict
public import CriticalCollapse.Proofs.BPIds2.Geometry

@[expose] public section

namespace CriticalCollapse.Cont180

open Set Mg155

/-- the image `Φ(Δ_p)` of the Bondi chart
`Φ(u,v) = (u_B(u), r(u,v))`, the Bondi domain on which `∂_u`, `∂_r` are taken (within it). -/
noncomputable def bondiImage (D : Set (ℝ × ℝ)) (r : ℝ × ℝ → ℝ) (a : ℝ) : Set (ℝ × ℝ) :=
  chartMap (uB D r) r '' deltaP a

/-- A double-null function `F` written in Bondi coordinates, `F ∘ Φ⁻¹`, with `Φ⁻¹` the
set-theoretic inverse `invFunOn` of the Bondi chart on `Δ_p` (as in `mgBondiGauge`). -/
noncomputable def bondiPullback (D : Set (ℝ × ℝ)) (r : ℝ × ℝ → ℝ) (a : ℝ)
    (F : ℝ × ℝ → ℝ) : ℝ × ℝ → ℝ :=
  fun q => F (Function.invFunOn (chartMap (uB D r) r) (deltaP a) q)

/-- `X := ∂_r φ`, the Bondi radial partial of
`φ ∘ Φ⁻¹` within `Φ(Δ_p)`. -/
noncomputable def bondiX (D : Set (ℝ × ℝ)) (r φ : ℝ × ℝ → ℝ) (a : ℝ) : ℝ × ℝ → ℝ :=
  partialV (bondiImage D r a) (bondiPullback D r a φ)

/-- `w := ∂_u φ`, the Bondi `∂_u` at fixed `r`. -/
noncomputable def bondiW (D : Set (ℝ × ℝ)) (r φ : ℝ × ℝ → ℝ) (a : ℝ) : ℝ × ℝ → ℝ :=
  partialU (bondiImage D r a) (bondiPullback D r a φ)

/-- `γ = Ω²/(u_B' ∂_v r)` as a Bondi field. -/
noncomputable def bondiGam (D : Set (ℝ × ℝ)) (Ω2 r : ℝ × ℝ → ℝ) (a : ℝ) : ℝ × ℝ → ℝ :=
  bondiPullback D r a (bondiGammaB D Ω2 r)

/-- `γ̄ = -2 ∂_u r / u_B'` as a Bondi field. -/
noncomputable def bondiGamBar (D : Set (ℝ × ℝ)) (r : ℝ × ℝ → ℝ) (a : ℝ) : ℝ × ℝ → ℝ :=
  bondiPullback D r a (bondiGammabarB D r)

/-- The Hawking mass `m` as a Bondi field. -/
noncomputable def bondiMass (Λ : ℝ) (D : Set (ℝ × ℝ)) (Ω2 r : ℝ × ℝ → ℝ) (a : ℝ) :
    ℝ × ℝ → ℝ :=
  bondiPullback D r a (hawkingMass Λ D Ω2 r)

/-- `Y := nφ = w - (γ̄/2) X` with
`n = ∂_u - (γ̄/2) ∂_r`. -/
noncomputable def bondiY (D : Set (ℝ × ℝ)) (r φ : ℝ × ℝ → ℝ) (a : ℝ) : ℝ × ℝ → ℝ :=
  fun q => bondiW D r φ a q - 1 / 2 * bondiGamBar D r a q * bondiX D r φ a q

/-- the factor `u_B'(u) = 2 ∂_v r(u,u)` as a function of
`(u,v)`. -/
noncomputable def bondiC (D : Set (ℝ × ℝ)) (r : ℝ × ℝ → ℝ) : ℝ × ℝ → ℝ :=
  fun q => 2 * partialV D r (q.1, q.1)

/-- A Bondi function agreeing with `G` after composition with the chart is, on the Bondi
image, the pull-back of `G`. -/
theorem eqOn_pullback {S : Set (ℝ × ℝ)} {r F G : ℝ × ℝ → ℝ} {c : ℝ → ℝ}
    (hinj : InjOn (chartMap c r) S) (hFG : ∀ p ∈ S, F (chartMap c r p) = G p) :
    EqOn F (fun q => G (Function.invFunOn (chartMap c r) S q)) (chartMap c r '' S) := by
  rintro _ ⟨p, hp, rfl⟩
  simp only [hinj.leftInvOn_invFunOn hp, hFG p hp]

/-- Pull-back of null partials through the Bondi chart: for `G` differentiable within `S` at
`p`, the Bondi partials of `G ∘ Φ⁻¹` at `Φ(p)` (within `Φ(S)`) are the transported ones. -/
theorem pull_partials {S : Set (ℝ × ℝ)} {r G : ℝ × ℝ → ℝ} {c : ℝ → ℝ} {I : Set ℝ} {c' : ℝ}
    (hS : UniqueDiffOn ℝ S) (hinj : InjOn (chartMap c r) S)
    (hΨ : DifferentiableOn ℝ (Function.invFunOn (chartMap c r) S) (chartMap c r '' S))
    {p : ℝ × ℝ} (hp : p ∈ S) (hmaps : MapsTo Prod.fst S I) (hc : HasDerivWithinAt c c' I p.1)
    (hr : DifferentiableWithinAt ℝ r S p) (hG : DifferentiableWithinAt ℝ G S p)
    (hA : partialV S r p ≠ 0) (hc' : c' ≠ 0) :
    partialV (chartMap c r '' S) (fun q => G (Function.invFunOn (chartMap c r) S q))
        (chartMap c r p) = partialV S G p / partialV S r p ∧
    partialU (chartMap c r '' S) (fun q => G (Function.invFunOn (chartMap c r) S q))
        (chartMap c r p) =
      (partialU S G p - partialU S r p / partialV S r p * partialV S G p) / c' := by
  have hΨp : Function.invFunOn (chartMap c r) S (chartMap c r p) = p :=
    hinj.leftInvOn_invFunOn hp
  have hΨd := hΨ _ (mem_image_of_mem _ hp)
  have hmapsΨ : MapsTo (Function.invFunOn (chartMap c r) S) (chartMap c r '' S) S :=
    (surjOn_image (chartMap c r) S).mapsTo_invFunOn
  have hG' : DifferentiableWithinAt ℝ G S
      (Function.invFunOn (chartMap c r) S (chartMap c r p)) := by rw [hΨp]; exact hG
  have hF : DifferentiableWithinAt ℝ
      (fun q => G (Function.invFunOn (chartMap c r) S q)) (chartMap c r '' S) (chartMap c r p) :=
    hG'.comp (chartMap c r p) hΨd hmapsΨ
  have hFG : EqOn (fun q => (fun q => G (Function.invFunOn (chartMap c r) S q)) (chartMap c r q))
      G S := fun y hy => by simp only [hinj.leftInvOn_invFunOn hy]
  obtain ⟨h1, h2⟩ := transport_chain hS hp hmaps hc hr hF hFG
  have hFV : partialV (chartMap c r '' S)
      (fun q => G (Function.invFunOn (chartMap c r) S q)) (chartMap c r p) =
      partialV S G p / partialV S r p := by
    rw [h1]; field_simp
  refine ⟨hFV, ?_⟩
  rw [h2, h1]
  field_simp
  ring

end CriticalCollapse.Cont180
