module

public import CriticalCollapse.Proofs.Prio17.ChartRepresentations
public import CriticalCollapse.Proofs.Prio17.ChartDomain

@[expose] public section
set_option autoImplicit false
namespace CriticalCollapse.Prio17
open Set Model2 Bpx292 Geom
open BpChainC.General

/-- Graph node BP-PERT-LOC#exact-representations, on the literal image of the source map Phi (L.361-366).
All R1-R6 and both full boundary clauses are stated directly. The incoming
coordinate f is defined on [0,vStar), so its image includes exactly source
points in that interval, including u=0. Every partial is the frozen
within-domain derivative on this image. No global domain bound, singularity
claim, matching assumption or unproved predecessor is required. -/
theorem bpPertLoc_exactRepresentations {p : ℕ} (hp : 2 ≤ p)
    {Λ R vStar : ℝ} (hΛ : Λ < 0) (hvStar : vStar ∈ Ioo 0 (2*R))
    {φ₀ : ℝ → ℝ} {D₀ : Set (ℝ × ℝ)} {Ω0 r0 φ0Dev : ℝ × ℝ → ℝ}
    (hm0 : IsMaximalDevelopment 3 Λ R φ₀ D₀ Ω0 r0 φ0Dev)
    (hD₀Dom : D₀ = {q ∈ domainOfDependence R | q.1 < vStar})
    (lam : ℝ) (_hlam : lam ≠ 0)
    {D : Set (ℝ × ℝ)} {Ω2 r φ : ℝ × ℝ → ℝ}
    (hm : IsMaximalDevelopment 3 Λ R (BpChainC.General.phiLam p φ₀ vStar lam) D Ω2 r φ)
    (uTop sigma : ℝ) (huTop : uTop ∈ Ico (-vStar) 0)
    (hsigma : sigma ∈ Ioc 0 (2*R-vStar))
    (hKD : Icc (-vStar) uTop ×ˢ Icc 0 sigma ⊆
      (barMap r0 vStar '' {q ∈ D | q.1 ∈ Ico 0 vStar ∧ vStar ≤ q.2}))
    (hrvL : ∀ q ∈ Icc (-vStar) uTop ×ˢ Icc 0 sigma,
      0 < partialV (barMap r0 vStar '' {q ∈ D | q.1 ∈ Ico 0 vStar ∧ vStar ≤ q.2}) (barPull r0 vStar r) q)
    (hrv0 : ∀ q ∈ Icc (-vStar) uTop ×ˢ Icc 0 sigma,
      0 < partialV (barMap r0 vStar '' {q ∈ D₀ | q.1 ∈ Ico 0 vStar ∧ vStar ≤ q.2}) (barPull r0 vStar r0) q) :
    let E0 := (barMap r0 vStar '' {q ∈ D₀ | q.1 ∈ Ico 0 vStar ∧ vStar ≤ q.2})
    let DB := (barMap r0 vStar '' {q ∈ D | q.1 ∈ Ico 0 vStar ∧ vStar ≤ q.2})
    let ΩBg := barO r0 vStar Ω0
    let ΩB := barO r0 vStar Ω2
    let rBg := barPull r0 vStar r0
    let rB := barPull r0 vStar r
    let φBg := barPull r0 vStar φ0Dev
    let φB := barPull r0 vStar φ
    let K := Icc (-vStar) uTop ×ˢ Icc 0 sigma
    let g0 := renormLapse E0 ΩBg rBg
    let gl := renormLapse DB ΩB rB
    let theta0 := renormDvPhi E0 rBg φBg
    let thetal := renormDvPhi DB rB φB
    let bl  := BpChainB.coneB (-Λ) (-vStar) DB ΩB rB
    (∀ q ∈ K,
      thetal q - theta0 q = Real.exp (bl q) *
        (lam * q.2 ^ p + ∫ t in (-vStar)..q.1, BpChainB.perturbationError (-Λ) E0 DB ΩBg rBg φBg ΩB rB φB (t,q.2) * Real.exp (-bl (t,q.2))) ∧
      partialV DB rB q / partialV E0 rBg q = Real.exp (-((-Λ) / 2) * ∫ t in (-vStar)..q.1,
        (rB (t,q.2) * gl (t,q.2) - rBg (t,q.2) * g0 (t,q.2))) ∧
      rB q - rBg q = (∫ t in (0 : ℝ)..q.2, (partialV DB rB (q.1,t) - partialV E0 rBg (q.1,t))) ∧
      Real.log (gl q) - Real.log (g0 q) = (∫ t in (0 : ℝ)..q.2,
        (thetal (q.1,t) ^ 2 * partialV DB rB (q.1,t) - theta0 (q.1,t) ^ 2 * partialV E0 rBg (q.1,t))) ∧
      partialU DB rB q - partialU E0 rBg q = (∫ t in (0 : ℝ)..q.2,
        (-((-Λ) / 2) * rB (q.1,t) * gl (q.1,t) * partialV DB rB (q.1,t) -
          (-((-Λ) / 2) * rBg (q.1,t) * g0 (q.1,t) * partialV E0 rBg (q.1,t)))) ∧
      Real.sqrt (rB q) * partialU DB φB q - Real.sqrt (rBg q) * partialU E0 φBg q =
        -(∫ t in (0 : ℝ)..q.2, (partialU DB rB (q.1,t) * partialV DB rB (q.1,t) * thetal (q.1,t) / (2 * rB (q.1,t)) -
          partialU E0 rBg (q.1,t) * partialV E0 rBg (q.1,t) * theta0 (q.1,t) / (2 * rBg (q.1,t))))) ∧
      (∀ v ∈ Icc 0 sigma, rB ((-vStar),v) - rBg ((-vStar),v) = 0 ∧
        partialV DB rB ((-vStar),v) - partialV E0 rBg ((-vStar),v) = 0 ∧ thetal ((-vStar),v) - theta0 ((-vStar),v) = lam * v ^ p) ∧
      ∀ u ∈ Icc (-vStar) uTop,
        rB (u,0) - rBg (u,0) = 0 ∧
        partialV DB rB (u,0) - partialV E0 rBg (u,0) = 0 ∧
        thetal (u,0) - theta0 (u,0) = 0 ∧
        gl (u,0) - g0 (u,0) = 0 ∧
        partialU DB rB (u,0) - partialU E0 rBg (u,0) = 0 ∧
        Real.sqrt (rB (u,0)) * partialU DB φB (u,0) -
          Real.sqrt (rBg (u,0)) * partialU E0 φBg (u,0) = 0 ∧
        bl (u,0) - BpChainB.coneB (-Λ) (-vStar) E0 ΩBg rBg (u,0) = 0 := by
  have he := barD_before_eq_chart_image (r0 := r0) (vStar := vStar) hm.1
  have he0 : barD r0 vStar D₀ =
      barMap r0 vStar '' {q ∈ D₀ | q.1 ∈ Ico 0 vStar ∧ vStar ≤ q.2} := by
    have hDu0 : ∀ q ∈ D₀, q.1 < vStar := by
      intro q hq
      rw [hD₀Dom] at hq
      exact hq.2
    rw [← barD_before_eq_of_source_domain (r0 := r0) hDu0]
    exact barD_before_eq_chart_image hm0.1
  have hKC : Icc (-vStar) uTop ×ˢ Icc 0 sigma ⊆
      barD r0 vStar (D ∩ {q | q.1 < vStar}) := by
    rwa [he]
  have hvC : ∀ q ∈ Icc (-vStar) uTop ×ˢ Icc 0 sigma,
      0 < partialV (barD r0 vStar (D ∩ {q | q.1 < vStar}))
        (barPull r0 vStar r) q := by
    rwa [he]
  have hv0 : ∀ q ∈ Icc (-vStar) uTop ×ˢ Icc 0 sigma,
      0 < partialV (barD r0 vStar D₀) (barPull r0 vStar r0) q := by
    rwa [he0]
  simpa only [he, he0] using
    bpPertLoc_exactRepresentations_chart hp hΛ hvStar hm0 hD₀Dom lam _hlam
      hm uTop sigma huTop hsigma hKC hvC hv0

end CriticalCollapse.Prio17
