module

public import Mathlib
public import CriticalCollapse.Model.PartialU
public import CriticalCollapse.Model.PartialV
public import CriticalCollapse.Model.IsDoubleNullSolution
public import CriticalCollapse.Proofs.Model2.Displays
public import CriticalCollapse.Proofs.DoubleNull.Calculus
public import CriticalCollapse.Proofs.GT03.Triangle

@[expose] public section

/-!
# The `(ρ,t)` coordinates at the centre

Source: `source/amendments/main-2026-12-04.tex` L.833-843 (proof sketch of
`local existence at center proposition`): with `t = (v+u)/2`, `ρ = (v-u)/2`, the wave equations
`(wave equation phi)`-`(wave equation Omega)` become `(rho t 1)`-`(rho t 3)`, with data
`(rho t data)` at `Γ = {ρ = 0}`.

Carrier. A point of the `(ρ,t)` plane is a pair `q = (ρ,t)`. A double-null field `f(u,v)` on `D`
is pulled back to `F = f ∘ rhoTInv`, `rhoTInv (ρ,t) = (t-ρ, t+ρ)`, on the induced domain
`rhoTDomain D = rhoTInv ⁻¹' D`. On that domain `∂_ρ` and `∂_t` are the within-domain partials in
the first and second coordinate, i.e. the `partialU (rhoTDomain D)` and
`partialV (rhoTDomain D)`.
-/

namespace CriticalCollapse
namespace CentreExt

open Set

/-- Paper `main-2026-12-04.tex` L.827 (the domain `D_{u_in,v_0}`),
(`Δ(a,b) := {a ≤ u ≤ v ≤ b}`, GT convention): the closed centre triangle
`{(u,v) : a ≤ u ≤ v ≤ b}` in double-null coordinates. -/
def centreTriangle (a b : ℝ) : Set (ℝ × ℝ) :=
  {p | a ≤ p.1 ∧ p.1 ≤ p.2 ∧ p.2 ≤ b}

/-- Paper L.833: the coordinate change `(u,v) ↦ (ρ,t) = ((v-u)/2, (v+u)/2)`. -/
noncomputable def rhoTMap (p : ℝ × ℝ) : ℝ × ℝ := ((p.2 - p.1) / 2, (p.2 + p.1) / 2)

/-- Paper L.833: the inverse coordinate change `(ρ,t) ↦ (u,v) = (t-ρ, t+ρ)`. -/
def rhoTInv (q : ℝ × ℝ) : ℝ × ℝ := (q.2 - q.1, q.2 + q.1)

/-- The domain `D` of double-null coordinates, written in `(ρ,t)` coordinates. -/
def rhoTDomain (D : Set (ℝ × ℝ)) : Set (ℝ × ℝ) := rhoTInv ⁻¹' D

/-- A double-null field `f(u,v)` written in `(ρ,t)` coordinates: `F(ρ,t) = f(t-ρ, t+ρ)`. -/
def pullbackRhoT (f : ℝ × ℝ → ℝ) : ℝ × ℝ → ℝ := f ∘ rhoTInv

/-- The linear map underlying `rhoTInv`. -/
noncomputable def rhoTInvLinear : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) :=
  (ContinuousLinearMap.snd ℝ ℝ ℝ - ContinuousLinearMap.fst ℝ ℝ ℝ).prod
    (ContinuousLinearMap.snd ℝ ℝ ℝ + ContinuousLinearMap.fst ℝ ℝ ℝ)

/-- The linear map underlying `rhoTMap`. -/
noncomputable def rhoTMapLinear : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) :=
  ((1 / 2 : ℝ) • (ContinuousLinearMap.snd ℝ ℝ ℝ - ContinuousLinearMap.fst ℝ ℝ ℝ)).prod
    ((1 / 2 : ℝ) • (ContinuousLinearMap.snd ℝ ℝ ℝ + ContinuousLinearMap.fst ℝ ℝ ℝ))

theorem coe_rhoTInvLinear : (rhoTInvLinear : ℝ × ℝ → ℝ × ℝ) = rhoTInv := by
  funext q; ext <;> simp [rhoTInv, rhoTInvLinear]

theorem rhoTInv_rhoTMap (p : ℝ × ℝ) : rhoTInv (rhoTMap p) = p := by
  rcases p with ⟨u, v⟩
  simp only [rhoTMap, rhoTInv, Prod.mk.injEq]
  constructor <;> ring

theorem rhoTMap_rhoTInv (q : ℝ × ℝ) : rhoTMap (rhoTInv q) = q := by
  rcases q with ⟨ρ, t⟩
  simp only [rhoTMap, rhoTInv, Prod.mk.injEq]
  constructor <;> ring

/-- `rhoTInv` as a continuous linear equivalence. -/
noncomputable def rhoTInvEquiv : (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ) :=
  ContinuousLinearEquiv.equivOfInverse rhoTInvLinear rhoTMapLinear
    (fun q => by
      rcases q with ⟨ρ, t⟩
      simp [rhoTMapLinear, rhoTInvLinear]
      constructor <;> ring)
    (fun p => by
      rcases p with ⟨u, v⟩
      simp [rhoTMapLinear, rhoTInvLinear]
      constructor <;> ring)

theorem coe_rhoTInvEquiv : (rhoTInvEquiv : ℝ × ℝ → ℝ × ℝ) = rhoTInv := by
  rw [← coe_rhoTInvLinear]; rfl

theorem mem_rhoTDomain_iff {D : Set (ℝ × ℝ)} {q : ℝ × ℝ} :
    q ∈ rhoTDomain D ↔ rhoTInv q ∈ D := Iff.rfl

/-- The induced domain is the image of `D` under `(u,v) ↦ (ρ,t)`. -/
theorem rhoTDomain_eq_image (D : Set (ℝ × ℝ)) : rhoTDomain D = rhoTMap '' D := by
  ext q
  constructor
  · intro hq; exact ⟨rhoTInv q, hq, rhoTMap_rhoTInv q⟩
  · rintro ⟨p, hp, rfl⟩
    simpa [mem_rhoTDomain_iff, rhoTInv_rhoTMap] using hp

/-- The centre point `(t,t)` corresponds to `(ρ,t) = (0,t)`. -/
theorem rhoTInv_zero (t : ℝ) : rhoTInv (0, t) = (t, t) := by
  simp [rhoTInv]

theorem pullbackRhoT_apply (f : ℝ × ℝ → ℝ) (q : ℝ × ℝ) :
    pullbackRhoT f q = f (rhoTInv q) := rfl

/-- Unique differentiability transfers to the `(ρ,t)` domain. -/
theorem uniqueDiffOn_rhoTDomain {D : Set (ℝ × ℝ)} (hD : UniqueDiffOn ℝ D) :
    UniqueDiffOn ℝ (rhoTDomain D) := by
  have h := rhoTInvEquiv.uniqueDiffOn_preimage_iff.2 hD
  rwa [coe_rhoTInvEquiv] at h

/-- Regularity transfers to the `(ρ,t)` domain. -/
theorem contDiffOn_pullbackRhoT {n : WithTop ℕ∞} {D : Set (ℝ × ℝ)} {f : ℝ × ℝ → ℝ}
    (hf : ContDiffOn ℝ n f D) : ContDiffOn ℝ n (pullbackRhoT f) (rhoTDomain D) := by
  have h := hf.comp_continuousLinearMap rhoTInvLinear
  rwa [coe_rhoTInvLinear] at h

/-- A continuous linear form on `ℝ²` in terms of its values on the coordinate vectors. -/
theorem clm_apply_pair (L : ℝ × ℝ →L[ℝ] ℝ) (a b : ℝ) :
    L (a, b) = a * L (1, 0) + b * L (0, 1) := by
  have h : ((a, b) : ℝ × ℝ) = a • ((1 : ℝ), (0 : ℝ)) + b • ((0 : ℝ), (1 : ℝ)) := by
    ext <;> simp
  rw [h, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]

/-- Chain rule for the pullback, at the level of Fréchet derivatives within the domain. -/
theorem hasFDerivWithinAt_pullbackRhoT {D : Set (ℝ × ℝ)} {f : ℝ × ℝ → ℝ} {q : ℝ × ℝ}
    {L : ℝ × ℝ →L[ℝ] ℝ} (h : HasFDerivWithinAt f L D (rhoTInv q)) :
    HasFDerivWithinAt (pullbackRhoT f) (L.comp rhoTInvLinear) (rhoTDomain D) q := by
  have h' : HasFDerivWithinAt f L D (rhoTInvLinear q) := by
    rwa [coe_rhoTInvLinear]
  have hcomp := h'.comp q rhoTInvLinear.hasFDerivAt.hasFDerivWithinAt
    (fun x hx => by rw [coe_rhoTInvLinear]; exact hx)
  have he : f ∘ rhoTInvLinear = pullbackRhoT f := by
    rw [coe_rhoTInvLinear]; rfl
  rwa [he] at hcomp

/-- `∂_ρ F = (∂_v - ∂_u) f`. -/
theorem partialU_pullbackRhoT {D : Set (ℝ × ℝ)} {f : ℝ × ℝ → ℝ} {q : ℝ × ℝ}
    (hE : UniqueDiffWithinAt ℝ (rhoTDomain D) q)
    (hf : DifferentiableWithinAt ℝ f D (rhoTInv q)) :
    partialU (rhoTDomain D) (pullbackRhoT f) q =
      partialV D f (rhoTInv q) - partialU D f (rhoTInv q) := by
  rw [DoubleNull.partialU_eq_of_hasFDerivWithinAt
    (hasFDerivWithinAt_pullbackRhoT hf.hasFDerivWithinAt) hE]
  have hv : rhoTInvLinear ((1 : ℝ), (0 : ℝ)) = ((-1 : ℝ), (1 : ℝ)) := by
    rw [coe_rhoTInvLinear]; simp [rhoTInv]
  rw [ContinuousLinearMap.comp_apply, hv, clm_apply_pair]
  simp only [partialU, partialV]
  ring

/-- `∂_t F = (∂_u + ∂_v) f`. -/
theorem partialV_pullbackRhoT {D : Set (ℝ × ℝ)} {f : ℝ × ℝ → ℝ} {q : ℝ × ℝ}
    (hE : UniqueDiffWithinAt ℝ (rhoTDomain D) q)
    (hf : DifferentiableWithinAt ℝ f D (rhoTInv q)) :
    partialV (rhoTDomain D) (pullbackRhoT f) q =
      partialU D f (rhoTInv q) + partialV D f (rhoTInv q) := by
  rw [DoubleNull.partialV_eq_of_hasFDerivWithinAt
    (hasFDerivWithinAt_pullbackRhoT hf.hasFDerivWithinAt) hE]
  have hv : rhoTInvLinear ((0 : ℝ), (1 : ℝ)) = ((1 : ℝ), (1 : ℝ)) := by
    rw [coe_rhoTInvLinear]; simp [rhoTInv]
  rw [ContinuousLinearMap.comp_apply, hv, clm_apply_pair]
  simp only [partialU, partialV]
  ring

/-- Function-level form of `∂_ρ F = (∂_v - ∂_u) f` on the `(ρ,t)` domain. -/
theorem eqOn_partialU_pullbackRhoT {D : Set (ℝ × ℝ)} {f : ℝ × ℝ → ℝ}
    (hD : UniqueDiffOn ℝ D) (hf : DifferentiableOn ℝ f D) :
    EqOn (partialU (rhoTDomain D) (pullbackRhoT f))
      (pullbackRhoT (fun p => partialV D f p - partialU D f p)) (rhoTDomain D) := by
  intro q hq
  exact partialU_pullbackRhoT (uniqueDiffOn_rhoTDomain hD q hq) (hf _ hq)

/-- Function-level form of `∂_t F = (∂_u + ∂_v) f` on the `(ρ,t)` domain. -/
theorem eqOn_partialV_pullbackRhoT {D : Set (ℝ × ℝ)} {f : ℝ × ℝ → ℝ}
    (hD : UniqueDiffOn ℝ D) (hf : DifferentiableOn ℝ f D) :
    EqOn (partialV (rhoTDomain D) (pullbackRhoT f))
      (pullbackRhoT (fun p => partialU D f p + partialV D f p)) (rhoTDomain D) := by
  intro q hq
  exact partialV_pullbackRhoT (uniqueDiffOn_rhoTDomain hD q hq) (hf _ hq)

/-- `∂_ρ² F = (∂_v - ∂_u)² f` for `f ∈ C²(D)`. -/
theorem partialU_partialU_pullbackRhoT {D : Set (ℝ × ℝ)} {f : ℝ × ℝ → ℝ} {q : ℝ × ℝ}
    (hD : UniqueDiffOn ℝ D) (hf : ContDiffOn ℝ 2 f D) (hq : q ∈ rhoTDomain D) :
    partialU (rhoTDomain D) (partialU (rhoTDomain D) (pullbackRhoT f)) q =
      partialV D (partialV D f) (rhoTInv q) - partialV D (partialU D f) (rhoTInv q) -
        (partialU D (partialV D f) (rhoTInv q) - partialU D (partialU D f) (rhoTInv q)) := by
  have hE := uniqueDiffOn_rhoTDomain hD
  have hp : rhoTInv q ∈ D := hq
  rw [DoubleNull.partialU_congr
    (eqOn_partialU_pullbackRhoT hD (hf.differentiableOn (by norm_num))) hq]
  have hdU := DoubleNull.differentiableWithinAt_partialU hf hD hp
  have hdV := DoubleNull.differentiableWithinAt_partialV hf hD hp
  have hdg : DifferentiableWithinAt ℝ (fun p => partialV D f p - partialU D f p) D (rhoTInv q) :=
    hdV.sub hdU
  rw [partialU_pullbackRhoT (hE q hq) hdg,
    DoubleNull.partialV_sub (hD _ hp) hdV hdU, DoubleNull.partialU_sub (hD _ hp) hdV hdU]

/-- `∂_t² F = (∂_u + ∂_v)² f` for `f ∈ C²(D)`. -/
theorem partialV_partialV_pullbackRhoT {D : Set (ℝ × ℝ)} {f : ℝ × ℝ → ℝ} {q : ℝ × ℝ}
    (hD : UniqueDiffOn ℝ D) (hf : ContDiffOn ℝ 2 f D) (hq : q ∈ rhoTDomain D) :
    partialV (rhoTDomain D) (partialV (rhoTDomain D) (pullbackRhoT f)) q =
      partialU D (partialU D f) (rhoTInv q) + partialU D (partialV D f) (rhoTInv q) +
        (partialV D (partialU D f) (rhoTInv q) + partialV D (partialV D f) (rhoTInv q)) := by
  have hE := uniqueDiffOn_rhoTDomain hD
  have hp : rhoTInv q ∈ D := hq
  rw [DoubleNull.partialV_congr
    (eqOn_partialV_pullbackRhoT hD (hf.differentiableOn (by norm_num))) hq]
  have hdU := DoubleNull.differentiableWithinAt_partialU hf hD hp
  have hdV := DoubleNull.differentiableWithinAt_partialV hf hD hp
  have hdg : DifferentiableWithinAt ℝ (fun p => partialU D f p + partialV D f p) D (rhoTInv q) :=
    hdU.add hdV
  rw [partialV_pullbackRhoT (hE q hq) hdg,
    DoubleNull.partialU_add (hD _ hp) hdU hdV, DoubleNull.partialV_add (hD _ hp) hdU hdV]

/-- The wave operator: `∂_ρ² F - ∂_t² F = -4 ∂_u ∂_v f` for `f ∈ C²(D)`, at points of `D`
accumulated by interior points (where the mixed partials commute). -/
theorem waveOp_pullbackRhoT {D : Set (ℝ × ℝ)} {f : ℝ × ℝ → ℝ} {q : ℝ × ℝ}
    (hD : UniqueDiffOn ℝ D) (hf : ContDiffOn ℝ 2 f D) (hq : q ∈ rhoTDomain D)
    (hint : rhoTInv q ∈ closure (interior D)) :
    partialU (rhoTDomain D) (partialU (rhoTDomain D) (pullbackRhoT f)) q -
        partialV (rhoTDomain D) (partialV (rhoTDomain D) (pullbackRhoT f)) q =
      -4 * partialU D (partialV D f) (rhoTInv q) := by
  rw [partialU_partialU_pullbackRhoT hD hf hq, partialV_partialV_pullbackRhoT hD hf hq,
    ← DoubleNull.partialU_partialV_comm hf hD hq hint]
  ring

/-! ### The centre triangle `D_{u_in,v_0}` -/

theorem convex_centreTriangle (a b : ℝ) : Convex ℝ (centreTriangle a b) :=
  GT03.convex_centreTriangle a b

theorem interior_centreTriangle_nonempty {a b : ℝ} (hab : a < b) :
    (interior (centreTriangle a b)).Nonempty :=
  GT03.interior_centreTriangle_nonempty hab

theorem uniqueDiffOn_centreTriangle {a b : ℝ} (hab : a < b) :
    UniqueDiffOn ℝ (centreTriangle a b) :=
  uniqueDiffOn_convex (convex_centreTriangle a b) (interior_centreTriangle_nonempty hab)

theorem mem_closure_interior_centreTriangle {a b : ℝ} (hab : a < b) {p : ℝ × ℝ}
    (hp : p ∈ centreTriangle a b) : p ∈ closure (interior (centreTriangle a b)) :=
  GT03.mem_closure_interior_of_convex (convex_centreTriangle a b)
    (interior_centreTriangle_nonempty hab) hp

/-- Paper L.815 ("As a result, we also get that `∂_u r(u,u) = -1/2`"): if `r = 0` at the
centre points of `D`, `∂_v r(u,u) = 1/2`, and the centre parameters `{s | (s,s) ∈ D}` have unique
derivatives at `t`, then `∂_u r(t,t) = -1/2` (differentiate `r(s,s) = 0` along the centre). -/
theorem partialU_eq_neg_half_of_centre {D : Set (ℝ × ℝ)} {r : ℝ × ℝ → ℝ} {t : ℝ}
    (hr : DifferentiableWithinAt ℝ r D (t, t))
    (hzero : ∀ s : ℝ, ((s, s) : ℝ × ℝ) ∈ D → r (s, s) = 0) (ht : ((t, t) : ℝ × ℝ) ∈ D)
    (hdiag : UniqueDiffWithinAt ℝ {s : ℝ | ((s, s) : ℝ × ℝ) ∈ D} t)
    (hv : partialV D r (t, t) = 1 / 2) :
    partialU D r (t, t) = -1 / 2 := by
  set S : Set ℝ := {s : ℝ | ((s, s) : ℝ × ℝ) ∈ D}
  set L := fderivWithin ℝ r D (t, t)
  have hdiagd : HasDerivWithinAt (fun s : ℝ => ((s, s) : ℝ × ℝ)) ((1 : ℝ), (1 : ℝ)) S t :=
    ((hasDerivAt_id t).prodMk (hasDerivAt_id t)).hasDerivWithinAt
  have hmaps : MapsTo (fun s : ℝ => ((s, s) : ℝ × ℝ)) S D := fun s hs => hs
  have hcomp : HasDerivWithinAt (fun s => r (s, s)) (L ((1 : ℝ), (1 : ℝ))) S t :=
    hr.hasFDerivWithinAt.comp_hasDerivWithinAt (f := fun s : ℝ => ((s, s) : ℝ × ℝ)) t hdiagd
      hmaps
  have hzero' : HasDerivWithinAt (fun s => r (s, s)) 0 S t :=
    (hasDerivWithinAt_const t S (0 : ℝ)).congr (fun s hs => hzero s hs) (hzero t ht)
  have h0 : L ((1 : ℝ), (1 : ℝ)) = 0 := hdiag.eq_deriv _ hcomp hzero'
  rw [clm_apply_pair] at h0
  simp only [partialU, partialV] at hv ⊢
  change L (1, 0) = -1 / 2
  change L (0, 1) = 1 / 2 at hv
  linarith

/-! ### P:local-existence-at-center-proposition#rho-t-reformulation -/

/-- General-domain form of P:local-existence-at-center-proposition#rho-t-reformulation
(`main-2026-12-04.tex` L.833-843), for any domain `D` with unique derivatives, contained in the
closure of its interior, whose centre parameters have unique derivatives; `Ω², r, φ ∈ C²(D)`,
`Ω² > 0`, the double-null system on `D` (only the three wave equations are used), a
centre-normalized gauge and centre data `φ_Γ`. Conclusions as in
`localExistenceAtCenter_rhoTReformulation`. -/
theorem rhoTReformulation_of_domain {Λ : ℝ} (hΛ : Λ < 0) {D : Set (ℝ × ℝ)}
    {Ω2 r φ : ℝ × ℝ → ℝ} {φΓ : ℝ → ℝ} (hD : UniqueDiffOn ℝ D)
    (hint : ∀ p ∈ D, p ∈ closure (interior D))
    (hdiag : ∀ t : ℝ, ((t, t) : ℝ × ℝ) ∈ D →
      UniqueDiffWithinAt ℝ {s : ℝ | ((s, s) : ℝ × ℝ) ∈ D} t)
    (hΩ2 : ContDiffOn ℝ 2 Ω2 D) (hr2 : ContDiffOn ℝ 2 r D) (hφ2 : ContDiffOn ℝ 2 φ D)
    (hΩpos : ∀ p ∈ D, 0 < Ω2 p) (heq : ∀ p ∈ D, Model2.DoubleNullSystemAt Λ D Ω2 r φ p)
    (hnorm : Model2.IsCenterNormalized D r) (hdata : Model2.HasCenterData D Ω2 φ φΓ) :
    -- (rho t 1), off the centre
    (∀ q ∈ rhoTDomain D, 0 < q.1 →
      pullbackRhoT r q ≠ 0 ∧
      partialU (rhoTDomain D)
          (partialU (rhoTDomain D) (pullbackRhoT φ)) q -
        partialV (rhoTDomain D)
          (partialV (rhoTDomain D) (pullbackRhoT φ)) q +
        1 / pullbackRhoT r q *
          partialU (rhoTDomain D) (pullbackRhoT r) q *
          partialU (rhoTDomain D) (pullbackRhoT φ) q =
      1 / pullbackRhoT r q *
          partialV (rhoTDomain D) (pullbackRhoT r) q *
          partialV (rhoTDomain D) (pullbackRhoT φ) q) ∧
    -- (rho t 1), multiplied by `r`, everywhere
    (∀ q ∈ rhoTDomain D,
      pullbackRhoT r q *
        (partialU (rhoTDomain D)
            (partialU (rhoTDomain D) (pullbackRhoT φ)) q -
          partialV (rhoTDomain D)
            (partialV (rhoTDomain D) (pullbackRhoT φ)) q) +
        partialU (rhoTDomain D) (pullbackRhoT r) q *
          partialU (rhoTDomain D) (pullbackRhoT φ) q =
      partialV (rhoTDomain D) (pullbackRhoT r) q *
          partialV (rhoTDomain D) (pullbackRhoT φ) q) ∧
    -- (rho t 2)
    (∀ q ∈ rhoTDomain D,
      partialU (rhoTDomain D)
          (partialU (rhoTDomain D) (pullbackRhoT r)) q -
        partialV (rhoTDomain D)
          (partialV (rhoTDomain D) (pullbackRhoT r)) q =
      2 * |Λ| * pullbackRhoT Ω2 q * pullbackRhoT r q) ∧
    -- (rho t 3)
    (∀ q ∈ rhoTDomain D,
      partialU (rhoTDomain D)
          (partialU (rhoTDomain D)
            (fun x => Real.log (pullbackRhoT Ω2 x))) q -
        partialV (rhoTDomain D)
          (partialV (rhoTDomain D)
            (fun x => Real.log (pullbackRhoT Ω2 x))) q =
      partialV (rhoTDomain D) (pullbackRhoT φ) q ^ 2 -
        partialU (rhoTDomain D) (pullbackRhoT φ) q ^ 2 +
        2 * |Λ| * pullbackRhoT Ω2 q) ∧
    -- (rho t data)
    (∀ t : ℝ, ((0 : ℝ), t) ∈ rhoTDomain D →
      pullbackRhoT r (0, t) = 0 ∧
      partialU (rhoTDomain D) (pullbackRhoT r) (0, t) = 1 ∧
      Real.log (pullbackRhoT Ω2 (0, t)) = 0 ∧
      partialU (rhoTDomain D)
        (fun x => Real.log (pullbackRhoT Ω2 x)) (0, t) = 0 ∧
      pullbackRhoT φ (0, t) = φΓ t ∧
      partialU (rhoTDomain D) (pullbackRhoT φ) (0, t) = 0) := by
  set E := rhoTDomain D with hEdef
  have hlog2 : ContDiffOn ℝ 2 (fun p => Real.log (Ω2 p)) D :=
    hΩ2.log (fun p hp => (hΩpos p hp).ne')
  have hE := uniqueDiffOn_rhoTDomain hD
  have habs : |Λ| = -Λ := abs_of_neg hΛ
  have hlogpb : (fun x => Real.log (pullbackRhoT Ω2 x)) =
      pullbackRhoT (fun p => Real.log (Ω2 p)) := rfl
  -- first partials at a point
  have hρ : ∀ {f : ℝ × ℝ → ℝ}, ContDiffOn ℝ 2 f D → ∀ q ∈ E,
      partialU E (pullbackRhoT f) q = partialV D f (rhoTInv q) - partialU D f (rhoTInv q) :=
    fun hf q hq => partialU_pullbackRhoT (hE q hq)
      (DoubleNull.differentiableWithinAt_of_contDiffOn hf (by norm_num) hq)
  have ht : ∀ {f : ℝ × ℝ → ℝ}, ContDiffOn ℝ 2 f D → ∀ q ∈ E,
      partialV E (pullbackRhoT f) q = partialU D f (rhoTInv q) + partialV D f (rhoTInv q) :=
    fun hf q hq => partialV_pullbackRhoT (hE q hq)
      (DoubleNull.differentiableWithinAt_of_contDiffOn hf (by norm_num) hq)
  have hw : ∀ {f : ℝ × ℝ → ℝ}, ContDiffOn ℝ 2 f D → ∀ q ∈ E,
      partialU E (partialU E (pullbackRhoT f)) q - partialV E (partialV E (pullbackRhoT f)) q =
        -4 * partialU D (partialV D f) (rhoTInv q) :=
    fun hf q hq => waveOp_pullbackRhoT hD hf hq (hint _ hq)
  -- the multiplied form of (rho t 1)
  have h1 : ∀ q ∈ E,
      pullbackRhoT r q * (partialU E (partialU E (pullbackRhoT φ)) q -
          partialV E (partialV E (pullbackRhoT φ)) q) +
        partialU E (pullbackRhoT r) q * partialU E (pullbackRhoT φ) q =
      partialV E (pullbackRhoT r) q * partialV E (pullbackRhoT φ) q := by
    intro q hq
    have e1 := ((Model2.doubleNullSystemAt_iff).1 (heq _ hq)).1
    rw [hw hφ2 q hq, hρ hr2 q hq, hρ hφ2 q hq, ht hr2 q hq, ht hφ2 q hq, pullbackRhoT_apply]
    linear_combination (-2 : ℝ) * e1
  refine ⟨?_, h1, ?_, ?_, ?_⟩
  · intro q hq hpos
    have hr0 : pullbackRhoT r q ≠ 0 := by
      intro h0
      have hmem : rhoTInv q ∈ {p | p ∈ D ∧ r p = 0} := ⟨hq, h0⟩
      rw [hnorm.1] at hmem
      have hc : (rhoTInv q).1 = (rhoTInv q).2 := hmem.2
      simp only [rhoTInv] at hc
      linarith
    refine ⟨hr0, ?_⟩
    have := h1 q hq
    field_simp
    linear_combination this
  · intro q hq
    have e2 := ((Model2.doubleNullSystemAt_iff).1 (heq _ hq)).2.1
    rw [hw hr2 q hq, pullbackRhoT_apply, pullbackRhoT_apply, habs]
    linear_combination (-2 : ℝ) * e2
  · intro q hq
    have e3 := ((Model2.doubleNullSystemAt_iff).1 (heq _ hq)).2.2.1
    rw [hlogpb, hw hlog2 q hq, hρ hφ2 q hq, ht hφ2 q hq, pullbackRhoT_apply, habs]
    linear_combination (-2 : ℝ) * e3
  · intro t htE
    have hp : ((t, t) : ℝ × ℝ) ∈ D := by
      have h : rhoTInv (0, t) ∈ D := htE
      rwa [rhoTInv_zero] at h
    obtain ⟨_, hφΓ, hφu, hφv, hΩ1, hΩu, hΩv⟩ := hdata t hp
    have hrzero : ∀ s : ℝ, ((s, s) : ℝ × ℝ) ∈ D → r (s, s) = 0 := by
      intro s hs
      have hmem : ((s, s) : ℝ × ℝ) ∈ D ∩ centerLine := ⟨hs, rfl⟩
      rw [← hnorm.1] at hmem
      exact hmem.2
    have hrv := hnorm.2 t hp
    have hru := partialU_eq_neg_half_of_centre
      (DoubleNull.differentiableWithinAt_of_contDiffOn hr2 (by norm_num) hp) hrzero hp
      (hdiag t hp) hrv
    -- derivatives of `log Ω²` at the centre
    have hΩd : DifferentiableWithinAt ℝ Ω2 D (t, t) :=
      DoubleNull.differentiableWithinAt_of_contDiffOn hΩ2 (by norm_num) hp
    have hΩne : Ω2 (t, t) ≠ 0 := (hΩpos _ hp).ne'
    have hlogd := hΩd.hasFDerivWithinAt.log hΩne
    have hlu : partialU D (fun p => Real.log (Ω2 p)) (t, t) = 0 := by
      rw [DoubleNull.partialU_eq_of_hasFDerivWithinAt hlogd (hD _ hp)]
      have h0 : fderivWithin ℝ Ω2 D (t, t) (1, 0) = 0 := hΩu
      simp [h0]
    have hlv : partialV D (fun p => Real.log (Ω2 p)) (t, t) = 0 := by
      rw [DoubleNull.partialV_eq_of_hasFDerivWithinAt hlogd (hD _ hp)]
      have h0 : fderivWithin ℝ Ω2 D (t, t) (0, 1) = 0 := hΩv
      simp [h0]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [pullbackRhoT_apply, rhoTInv_zero]; exact hrzero t hp
    · rw [hρ hr2 _ htE, rhoTInv_zero, hrv, hru]; norm_num
    · rw [pullbackRhoT_apply, rhoTInv_zero, hΩ1, Real.log_one]
    · rw [hlogpb, hρ hlog2 _ htE, rhoTInv_zero, hlu, hlv, sub_zero]
    · rw [pullbackRhoT_apply, rhoTInv_zero, hφΓ]
    · rw [hρ hφ2 _ htE, rhoTInv_zero, hφu, hφv, sub_self]

/-- P:local-existence-at-center-proposition#rho-t-reformulation
(`main-2026-12-04.tex` L.833-843): let `Λ < 0`, `u_in < v_0`, and let `(Ω², r, φ)` be a `C^k`
(`k ≥ 2`) solution of the double-null system on `D_{u_in,v_0} = {u_in ≤ u ≤ v ≤ v_0}` in a
centre-normalized gauge, with initial data at the centre given by `φ_Γ`. In the coordinates
`t = (v+u)/2`, `ρ = (v-u)/2` (fields `F = f ∘ rhoTInv` on `E = rhoTDomain D`,
`∂_ρ = partialU E`, `∂_t = partialV E`):
* `(rho t 1)` holds where `ρ > 0` (off `Γ`, where `r ≠ 0`):
  `∂_ρ²φ - ∂_t²φ + r⁻¹ ∂_ρ r ∂_ρ φ = r⁻¹ ∂_t r ∂_t φ`; and in the form multiplied by `r` it holds
  on all of `E`;
* `(rho t 2)`: `∂_ρ²r - ∂_t²r = 2|Λ| Ω² r` on `E`;
* `(rho t 3)`: `∂_ρ² log Ω² - ∂_t² log Ω² = (∂_tφ)² - (∂_ρφ)² + 2|Λ|Ω²` on `E`;
* `(rho t data)`: for `(0,t) ∈ E`, `r(0,t) = 0`, `∂_ρ r(0,t) = 1`,
  `log Ω²(0,t) = ∂_ρ log Ω²(0,t) = 0`, `φ(0,t) = φ_Γ(t)`, `∂_ρ φ(0,t) = 0`. -/
theorem localExistenceAtCenter_rhoTReformulation {k : ℕ} {Λ uIn v0 : ℝ} (hΛ : Λ < 0)
    (huv : uIn < v0) {Ω2 r φ : ℝ × ℝ → ℝ} {φΓ : ℝ → ℝ}
    (hsol : IsDoubleNullSolution k Λ (centreTriangle uIn v0) Ω2 r φ)
    (hnorm : Model2.IsCenterNormalized (centreTriangle uIn v0) r)
    (hdata : Model2.HasCenterData (centreTriangle uIn v0) Ω2 φ φΓ) :
    -- (rho t 1), off the centre
    (∀ q ∈ rhoTDomain (centreTriangle uIn v0), 0 < q.1 →
      pullbackRhoT r q ≠ 0 ∧
      partialU (rhoTDomain (centreTriangle uIn v0))
          (partialU (rhoTDomain (centreTriangle uIn v0)) (pullbackRhoT φ)) q -
        partialV (rhoTDomain (centreTriangle uIn v0))
          (partialV (rhoTDomain (centreTriangle uIn v0)) (pullbackRhoT φ)) q +
        1 / pullbackRhoT r q *
          partialU (rhoTDomain (centreTriangle uIn v0)) (pullbackRhoT r) q *
          partialU (rhoTDomain (centreTriangle uIn v0)) (pullbackRhoT φ) q =
      1 / pullbackRhoT r q *
          partialV (rhoTDomain (centreTriangle uIn v0)) (pullbackRhoT r) q *
          partialV (rhoTDomain (centreTriangle uIn v0)) (pullbackRhoT φ) q) ∧
    -- (rho t 1), multiplied by `r`, everywhere
    (∀ q ∈ rhoTDomain (centreTriangle uIn v0),
      pullbackRhoT r q *
        (partialU (rhoTDomain (centreTriangle uIn v0))
            (partialU (rhoTDomain (centreTriangle uIn v0)) (pullbackRhoT φ)) q -
          partialV (rhoTDomain (centreTriangle uIn v0))
            (partialV (rhoTDomain (centreTriangle uIn v0)) (pullbackRhoT φ)) q) +
        partialU (rhoTDomain (centreTriangle uIn v0)) (pullbackRhoT r) q *
          partialU (rhoTDomain (centreTriangle uIn v0)) (pullbackRhoT φ) q =
      partialV (rhoTDomain (centreTriangle uIn v0)) (pullbackRhoT r) q *
          partialV (rhoTDomain (centreTriangle uIn v0)) (pullbackRhoT φ) q) ∧
    -- (rho t 2)
    (∀ q ∈ rhoTDomain (centreTriangle uIn v0),
      partialU (rhoTDomain (centreTriangle uIn v0))
          (partialU (rhoTDomain (centreTriangle uIn v0)) (pullbackRhoT r)) q -
        partialV (rhoTDomain (centreTriangle uIn v0))
          (partialV (rhoTDomain (centreTriangle uIn v0)) (pullbackRhoT r)) q =
      2 * |Λ| * pullbackRhoT Ω2 q * pullbackRhoT r q) ∧
    -- (rho t 3)
    (∀ q ∈ rhoTDomain (centreTriangle uIn v0),
      partialU (rhoTDomain (centreTriangle uIn v0))
          (partialU (rhoTDomain (centreTriangle uIn v0))
            (fun x => Real.log (pullbackRhoT Ω2 x))) q -
        partialV (rhoTDomain (centreTriangle uIn v0))
          (partialV (rhoTDomain (centreTriangle uIn v0))
            (fun x => Real.log (pullbackRhoT Ω2 x))) q =
      partialV (rhoTDomain (centreTriangle uIn v0)) (pullbackRhoT φ) q ^ 2 -
        partialU (rhoTDomain (centreTriangle uIn v0)) (pullbackRhoT φ) q ^ 2 +
        2 * |Λ| * pullbackRhoT Ω2 q) ∧
    -- (rho t data)
    (∀ t : ℝ, ((0 : ℝ), t) ∈ rhoTDomain (centreTriangle uIn v0) →
      pullbackRhoT r (0, t) = 0 ∧
      partialU (rhoTDomain (centreTriangle uIn v0)) (pullbackRhoT r) (0, t) = 1 ∧
      Real.log (pullbackRhoT Ω2 (0, t)) = 0 ∧
      partialU (rhoTDomain (centreTriangle uIn v0))
        (fun x => Real.log (pullbackRhoT Ω2 x)) (0, t) = 0 ∧
      pullbackRhoT φ (0, t) = φΓ t ∧
      partialU (rhoTDomain (centreTriangle uIn v0)) (pullbackRhoT φ) (0, t) = 0) := by
  obtain ⟨hk, hD, hΩc, hrc, hφc, hΩpos, heq⟩ := hsol
  have hk2 : ((2 : ℕ) : WithTop ℕ∞) ≤ (k : WithTop ℕ∞) := by exact_mod_cast hk
  have hdiagS : ∀ t : ℝ, ((t, t) : ℝ × ℝ) ∈ centreTriangle uIn v0 →
      UniqueDiffWithinAt ℝ {s : ℝ | ((s, s) : ℝ × ℝ) ∈ centreTriangle uIn v0} t := by
    intro t ht
    have hS : {s : ℝ | ((s, s) : ℝ × ℝ) ∈ centreTriangle uIn v0} = Icc uIn v0 := by
      ext s; simp [centreTriangle]
    rw [hS]
    exact uniqueDiffOn_Icc huv t ⟨ht.1, ht.2.2⟩
  exact rhoTReformulation_of_domain hΛ hD (fun p hp => mem_closure_interior_centreTriangle huv hp)
    hdiagS (hΩc.of_le hk2) (hrc.of_le (by exact_mod_cast (by omega : 2 ≤ k + 1)))
    (hφc.of_le hk2) hΩpos (fun p hp => (Model2.doubleNullSystemAt_iff).2 (heq p hp)) hnorm hdata

end CentreExt
end CriticalCollapse
