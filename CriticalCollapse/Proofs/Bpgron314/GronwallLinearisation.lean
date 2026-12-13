module

public import CriticalCollapse.Proofs.Prio17.ExactSource
public import CriticalCollapse.Proofs.BpChainB.LocalLinearisation
public import CriticalCollapse.Proofs.BpChainB.EdgeSource

@[expose] public section
set_option autoImplicit false
namespace CriticalCollapse.Bpgron314
open Set Model2 Bpx292 Geom
open BpChainC.General
open CriticalCollapse.Prio17

/-- Graph node BP-PERT-LOC#gronwall-linearisation: linearisation of the exact representations on the compact rectangle
K and Gronwall closure, wired directly from
`CriticalCollapse.BpChainB.bpPertLoc_gronwallLinearisation_of_inputs` and the
landed `CriticalCollapse.Prio17.bpPertLoc_exactRepresentations` on the source
chart image `barMap r0 vStar '' {q ∈ D | q.1 ∈ Ico 0 vStar ∧ vStar ≤ q.2}`. -/
theorem bpPertLoc_gronwallLinearisation {p : ℕ} (hp : 2 ≤ p)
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
    ∃ C : ℝ, 0 < C ∧
      (∀ q ∈ K, |BpChainB.perturbationError (-Λ) E0 DB ΩBg rBg φBg ΩB rB φB q| ≤
        C * BpChainB.localZ (-vStar) uTop E0 DB ΩBg rBg φBg ΩB rB φB q.2) ∧
      ∀ v ∈ Icc 0 sigma,
        BpChainB.localX (-vStar) uTop E0 DB rBg φBg rB φB v ≤
          C * (|lam| * v ^ p + BpChainB.localZ (-vStar) uTop E0 DB ΩBg rBg φBg ΩB rB φB v) ∧
        BpChainB.localZ (-vStar) uTop E0 DB ΩBg rBg φBg ΩB rB φB v ≤
          C * ∫ t in (0 : ℝ)..v,
            (|lam| * t ^ p + BpChainB.localZ (-vStar) uTop E0 DB ΩBg rBg φBg ΩB rB φB t) ∧
        BpChainB.localZ (-vStar) uTop E0 DB ΩBg rBg φBg ΩB rB φB v ≤
          C * |lam| * v ^ (p + 1) * Real.exp (C * v) / (p + 1) ∧
        BpChainB.localX (-vStar) uTop E0 DB rBg φBg rB φB v ≤ C * |lam| * v ^ p := by
  dsimp only
  let E0 := barMap r0 vStar '' {q ∈ D₀ | q.1 ∈ Ico 0 vStar ∧ vStar ≤ q.2}
  let DB := barMap r0 vStar '' {q ∈ D | q.1 ∈ Ico 0 vStar ∧ vStar ≤ q.2}
  let rBg := barPull r0 vStar r0
  let rB := barPull r0 vStar r
  let K := Icc (-vStar) uTop ×ˢ Icc 0 sigma
  have he : barD r0 vStar (D ∩ {q | q.1 < vStar}) = DB :=
    barD_before_eq_chart_image hm.1
  have hDu0 : ∀ q ∈ D₀, q.1 < vStar := by
    intro q hq
    rw [hD₀Dom] at hq
    exact hq.2
  have he0 : barD r0 vStar D₀ = E0 := by
    rw [← barD_before_eq_of_source_domain (r0 := r0) hDu0]
    exact barD_before_eq_chart_image hm0.1
  have hdC := development_before hvStar.1 hm.1
  have hsL : IsDoubleNullSolution 2 (-(-Λ)) DB
      (barO r0 vStar Ω2) rB (barPull r0 vStar φ) := by
    have hh := bpGauge_covariance_development hΛ hvStar hD₀Dom hm0 hdC
      (fun _ hq => hq.2)
    simpa only [he, neg_neg] using BpChainA.solution_two_of_three hh.1
  have hs0 : IsDoubleNullSolution 2 (-(-Λ)) E0
      (barO r0 vStar Ω0) rBg (barPull r0 vStar φ0Dev) := by
    have hh := bpGauge_covariance_development hΛ hvStar hD₀Dom hm0 hm0.1 hDu0
    simpa only [he0, neg_neg] using BpChainA.solution_two_of_three hh.1
  have hKE : K ⊆ E0 := by
    rw [← he0, BpChainC.bar_background_domain hΛ hvStar hm0 hD₀Dom]
    intro q hq
    exact ⟨⟨hq.1.1, hq.1.2.trans_lt huTop.2⟩,
      hq.2.1, hq.2.2.trans hsigma.2⟩
  have hrep := bpPertLoc_exactRepresentations hp hΛ hvStar hm0 hD₀Dom lam _hlam
    hm uTop sigma huTop hsigma hKD hrvL hrv0
  obtain ⟨-, hnorm⟩ := bpGauge_diffeomorphism hΛ hvStar.1 hvStar.2 hm0.1 hD₀Dom
  have hrBg : ∀ q ∈ K, -uTop / 2 ≤ rBg q := by
    intro q hq
    have hseg : ∀ t ∈ Icc 0 q.2, (q.1,t) ∈ K :=
      fun t ht => ⟨hq.1, ht.1, ht.2.trans hq.2.2⟩
    have hh := BpChainB.radius_ge_incoming hs0 hq.2.1
      (fun t ht => hKE (hseg t ht)) (fun t ht => (hrv0 _ (hseg t ht)).le)
    have hn : 2 * rBg (q.1,0) = -q.1 := by
      simpa only [rBg, barPull, zero_add] using
        hnorm q.1 ⟨hq.1.1, hq.1.2.trans_lt huTop.2⟩
    linarith [hq.1.2]
  have hrB : ∀ q ∈ K, -uTop / 2 ≤ rB q := by
    intro q hq
    have hseg : ∀ t ∈ Icc 0 q.2, (q.1,t) ∈ K :=
      fun t ht => ⟨hq.1, ht.1, ht.2.trans hq.2.2⟩
    have hh := BpChainB.radius_ge_incoming hsL hq.2.1
      (fun t ht => hKD (hseg t ht)) (fun t ht => (hrvL _ (hseg t ht)).le)
    have hn : 2 * rBg (q.1,0) = -q.1 := by
      simpa only [rBg, barPull, zero_add] using
        hnorm q.1 ⟨hq.1.1, hq.1.2.trans_lt huTop.2⟩
    have hmch := (hrep.2.2 q.1 hq.1).1
    change rB (q.1,0) - rBg (q.1,0) = 0 at hmch
    linarith [hq.1.2]
  exact BpChainB.bpPertLoc_gronwallLinearisation_of_inputs (by linarith) hsL hs0
    huTop.1 hsigma.1.le (show 0 < -uTop / 2 by linarith [huTop.2])
    hKD hKE hrvL hrv0 hrB hrBg ⟨hrep.1, hrep.2.1⟩

end CriticalCollapse.Bpgron314
