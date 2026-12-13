module

public import CriticalCollapse.Proofs.Gt36.BondiFields
public import CriticalCollapse.Proofs.Gt36.InverseWithin

@[expose] public section

namespace CriticalCollapse.Gt36

open Set Filter Topology

/-- The differential of the Bondi map, and
L.967–968: `(du,dv) ↦ (du, r_u du + r_v dv)`. -/
def bondiDifferential (a b : ℝ) : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) :=
  (ContinuousLinearMap.fst ℝ ℝ ℝ).prod
    (a • ContinuousLinearMap.fst ℝ ℝ ℝ + b • ContinuousLinearMap.snd ℝ ℝ ℝ)

/-- Inverse differential from the two conversion formulas,
. -/
noncomputable def bondiInverseDifferential (a b : ℝ) : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) :=
  (ContinuousLinearMap.fst ℝ ℝ ℝ).prod
    ((1 / b) • ContinuousLinearMap.snd ℝ ℝ ℝ -
      (a / b) • ContinuousLinearMap.fst ℝ ℝ ℝ)

/-- Graph node GT-36: the triangular
Bondi differential is a continuous linear equivalence whenever r_v is
nonzero. This is the differential-level inverse statement at the boundary. -/
noncomputable def bondiDifferentialEquiv (a b : ℝ) (hb : b ≠ 0) : (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ) :=
  ContinuousLinearEquiv.equivOfInverse (bondiDifferential a b) (bondiInverseDifferential a b)
    (by
      intro p
      apply Prod.ext
      · rfl
      · simp [bondiDifferential, bondiInverseDifferential]
        field_simp
        ring)
    (by
      intro p
      apply Prod.ext
      · rfl
      · simp [bondiDifferential, bondiInverseDifferential]
        field_simp
        ring)

/-- Graph node GT-36: positive outgoing
radius derivative makes the Bondi map injective on any region with interval
vertical sections. This is the section geometry of centre triangles and
past development domains. -/
theorem gt36_injOn {D : Set (ℝ × ℝ)} {r : ℝ × ℝ → ℝ}
    (hsections : ∀ u : ℝ, ({v : ℝ | (u, v) ∈ D}).OrdConnected)
    (hr : DifferentiableOn ℝ r D) (hv : ∀ p ∈ D, 0 < partialV D r p) :
    InjOn (bondiMap r) D := by
  rintro ⟨u, v⟩ hp ⟨u', w⟩ hq heq
  change (u, r (u, v)) = (u', r (u', w)) at heq
  have hu := congrArg Prod.fst heq
  dsimp at hu
  subst u'
  have hrpq := congrArg Prod.snd heq
  change r (u, v) = r (u, w) at hrpq
  have hmono : StrictMonoOn (fun v => r (u, v)) {v : ℝ | (u, v) ∈ D} := by
    apply strictMonoOn_of_deriv_pos (hsections u).convex
    · intro t ht
      exact ((hr (u, t) ht).continuousWithinAt).comp
        ((continuous_const.prodMk continuous_id).continuousWithinAt) (fun _ h => h)
    · intro t ht
      have hpoint : (u, t) ∈ D := (show t ∈ {v : ℝ | (u, v) ∈ D} from interior_subset ht)
      have hmem : {v : ℝ | (u, v) ∈ D} ∈ 𝓝 t := mem_interior_iff_mem_nhds.mp ht
      have hd := (hr (u, t) hpoint).hasFDerivWithinAt.comp_hasDerivWithinAt t
        ((hasDerivAt_const t u).prodMk (hasDerivAt_id t)).hasDerivWithinAt
        (fun s hs => hs)
      change HasDerivWithinAt (fun s => r (u, s)) (partialV D r (u, t))
        {v : ℝ | (u, v) ∈ D} t at hd
      rw [(hd.hasDerivAt hmem).deriv]
      exact hv (u, t) hpoint
  exact Prod.ext rfl (hmono.injOn hp hq hrpq)

/-- Graph node GT-36, compact-region chart construction
. On a compact unique-differentiable region
with interval vertical sections and r_v>0, the Bondi map is a C^(k+1)
diffeomorphism onto its image, using the actual one-sided inverse.
Compactness is local chart geometry, not a premise of the full GT-36 node. -/
theorem gt36_compact_chart {D : Set (ℝ × ℝ)} {r : ℝ × ℝ → ℝ} {k : ℕ}
    (hD : UniqueDiffOn ℝ D) (hcompact : IsCompact D)
    (hsections : ∀ u : ℝ, ({v : ℝ | (u, v) ∈ D}).OrdConnected)
    (hr : ContDiffOn ℝ (k + 1 : ℕ) r D)
    (hv : ∀ p ∈ D, 0 < partialV D r p) :
    let B := bondiMap r
    let Bi := Function.invFunOn B D
    BijOn B D (B '' D) ∧ LeftInvOn Bi B D ∧ RightInvOn Bi B (B '' D) ∧
    ContDiffOn ℝ (k + 1 : ℕ) B D ∧
    ContDiffOn ℝ (k + 1 : ℕ) Bi (B '' D) := by
  classical
  let B := bondiMap r
  let Bi := Function.invFunOn B D
  have hdr : DifferentiableOn ℝ r D := hr.differentiableOn (by exact_mod_cast (show k + 1 ≠ 0 by omega))
  have hB : ContDiffOn ℝ (k + 1 : ℕ) B D := contDiffOn_fst.prodMk hr
  have hinj : InjOn B D := gt36_injOn hsections hdr hv
  have hsurj : SurjOn B D (B '' D) := surjOn_image B D
  have hmap := hsurj.mapsTo_invFunOn
  have hright := hsurj.rightInvOn_invFunOn
  let e : (ℝ × ℝ) → (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ) := fun p =>
    if h : partialV D r p ≠ 0 then
      bondiDifferentialEquiv (partialU D r p) (partialV D r p) h
    else ContinuousLinearEquiv.refl ℝ (ℝ × ℝ)
  have he : ∀ p ∈ D, HasFDerivWithinAt B (e p : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) D p := by
    intro p hp
    have hvne := (hv p hp).ne'
    dsimp [e]
    rw [dite_eq_left hvne]
    change HasFDerivWithinAt B (bondiDifferential (partialU D r p) (partialV D r p)) D p
    have hd := (hasFDerivWithinAt_fst (𝕜 := ℝ) (p := p) (s := D)).prodMk
      (hdr p hp).hasFDerivWithinAt
    change HasFDerivWithinAt B ((ContinuousLinearMap.fst ℝ ℝ ℝ).prod
      (fderivWithin ℝ r D p)) D p at hd
    rw [Calc.fderivWithin_eq_partials] at hd
    exact hd
  refine ⟨⟨fun x hx => mem_image_of_mem B hx, hinj, hsurj⟩,
    hinj.leftInvOn_invFunOn, hright, hB, ?_⟩
  exact gt36_inverse_contDiffOn hD hB e he
    (gt36_continuousOn_invFunOn hcompact hB.continuousOn hinj) hmap hright

end CriticalCollapse.Gt36
