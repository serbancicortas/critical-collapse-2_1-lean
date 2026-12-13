module

public import CriticalCollapse.Proofs.Defs170.BondiCoordinates

@[expose] public section

namespace CriticalCollapse.Defs170.Bondi

open Set

/-- The qualified Bondi chart carried by a GT-36 conclusion: its source set `S`
with the `BijOn` witness `h.chart.1`, the positive radial derivative `d_v r > 0`
on `S` (the GT-36 hypothesis `hv`) and the positivity of `Ω²` on `S`
(from the double-null solution `hsol` on `D ⊇ S`). -/
def Chart.ofGt36 {k : ℕ} {Λ : ℝ} {D S : Set (ℝ × ℝ)} {Ω2 r φ : ℝ × ℝ → ℝ}
    (h : Gt36R.BondiConclusion k Λ D S Ω2 r φ)
    (hsol : IsDoubleNullSolution k Λ D Ω2 r φ) (hS : S ⊆ D)
    (hv : ∀ p ∈ S, 0 < partialV D r p) : Chart D Ω2 r :=
  ⟨S, h.chart.1, hv, fun p hp => hsol.2.2.2.2.2.1 p (hS hp)⟩

/-- On a GT-36 chart, the sign domain contains every point of a subset
`T ⊆ S` with `d_u r < 0` (gamma>0 and gammabar>0 follow from the GT-36 metric
clause). -/
theorem mem_signSet_of_gt36 {k : ℕ} {Λ : ℝ} {D S T : Set (ℝ × ℝ)}
    {Ω2 r φ : ℝ × ℝ → ℝ} (h : Gt36R.BondiConclusion k Λ D S Ω2 r φ)
    (hsol : IsDoubleNullSolution k Λ D Ω2 r φ) (hS : S ⊆ D)
    (hv : ∀ p ∈ S, 0 < partialV D r p)
    (hT : T ⊆ S) (hu : ∀ p ∈ T, partialU D r p < 0) {p : ℝ × ℝ} (hp : p ∈ T) :
    p ∈ signSet (Chart.ofGt36 h hsol hS hv) := by
  obtain ⟨hγ, hbar, _⟩ := (h.metric T hT hu).2.2 p hp
  refine ⟨hT hp, ?_, ?_⟩
  · rw [show gammaFromDoubleNull D Ω2 r p = Gt36.bondiGamma D Ω2 r p from rfl, hγ]
    positivity
  · rw [show gammabarFromDoubleNull D r p = Gt36.bondiGammabar D r p from rfl, hbar]
    positivity

/-- At a point of the regular centre of a GT-36 chart, the sign domain
condition holds (gammabar>0 and gamma=2 gammabar from the centre gauge). -/
theorem centre_mem_signSet_of_gt36 {k : ℕ} {Λ : ℝ} {D S : Set (ℝ × ℝ)}
    {Ω2 r φ : ℝ × ℝ → ℝ} (h : Gt36R.BondiConclusion k Λ D S Ω2 r φ)
    (hsol : IsDoubleNullSolution k Λ D Ω2 r φ) (hS : S ⊆ D)
    (hv : ∀ p ∈ S, 0 < partialV D r p)
    {p : ℝ × ℝ} (hp : p ∈ S ∩ centerLine) :
    p ∈ signSet (Chart.ofGt36 h hsol hS hv) := by
  obtain ⟨hb, hγ, _⟩ := h.centreGauge p hp
  refine ⟨hp.1, ?_, hb⟩
  show 0 < Gt36.bondiGamma D Ω2 r p
  rw [hγ]
  linarith

/-- Graph node P:bondi-coordinates (arXiv v1 L.919–929; GT-36 L.958–960):
the source-defined map and fields have the landed chart and regularity
facts. The premise is precisely the predecessor's chart conclusion; none
of those consequences is used as the definition of a coordinate or field. -/
theorem chart_facts_of_gt36 {k : ℕ} {Λ : ℝ} {D S : Set (ℝ × ℝ)}
    {Ω2 r φ : ℝ × ℝ → ℝ} (h : Gt36R.BondiConclusion k Λ D S Ω2 r φ)
    (hsol : IsDoubleNullSolution k Λ D Ω2 r φ) (hS : S ⊆ D)
    (hv : ∀ p ∈ S, 0 < partialV D r p) :
    let B := bondiCoordinates r
    let Bi := Function.invFunOn B S
    BijOn B S (B '' S) ∧ LeftInvOn Bi B S ∧ RightInvOn Bi B (B '' S) ∧
    ContDiffOn ℝ (k+1:ℕ) B S ∧ ContDiffOn ℝ (k+1:ℕ) Bi (B '' S) ∧
    ContDiffOn ℝ k (fun q => Ω2 (Bi q)/partialV D r (Bi q)) (B '' S) ∧
    ContDiffOn ℝ k (fun q => -2*partialU D r (Bi q)) (B '' S) ∧
    ContDiffOn ℝ k (fun q => φ (Bi q)) (B '' S) ∧
    (∀ q : Dom (Chart.ofGt36 h hsol hS hv), scalar (Chart.ofGt36 h hsol hS hv) φ q = φ (Bi q.1)) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := h.chart
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, fun _ => rfl⟩

/-- Graph node P:bondi-coordinates (arXiv v1 L.922–929; GT-36):
the actual Bondi fields reproduce the double-null metric on the real ansatz
sign domain. Every derivative remains on ambient D. -/
theorem metric_pullback_of_gt36 {k : ℕ} {Λ : ℝ} {D S T : Set (ℝ × ℝ)}
    {Ω2 r φ : ℝ × ℝ → ℝ} (h : Gt36R.BondiConclusion k Λ D S Ω2 r φ)
    (hsol : IsDoubleNullSolution k Λ D Ω2 r φ) (hS : S ⊆ D)
    (hv : ∀ p ∈ S, 0 < partialV D r p)
    (hT : T ⊆ S) (hu : ∀ p ∈ T, partialU D r p < 0) :
    ∀ (p : ℝ × ℝ) (hp : p ∈ T), ∀ du dv dtheta : ℝ,
      -Ω2 p*du*dv + r p^2*dtheta^2 =
        metric (Chart.ofGt36 h hsol hS hv)
          ⟨bondiCoordinates r p, p, mem_signSet_of_gt36 h hsol hS hv hT hu hp, rfl⟩
          du (partialU D r p*du+partialV D r p*dv) dtheta := by
  intro p hp du dv dtheta
  have hps := mem_signSet_of_gt36 h hsol hS hv hT hu hp
  have hc := fieldAt_chart (Chart.ofGt36 h hsol hS hv) (nuFromDoubleNull D Ω2 r) hps.1
  have hc' := fieldAt_chart (Chart.ofGt36 h hsol hS hv) (lambdaFromDoubleNull D Ω2 r) hps.1
  have he := ((h.metric T hT hu).2.2 p hp).2.2 du dv dtheta
  simp only [metric, nu, lambda, hc, hc', nuFromDoubleNull,
    lambdaFromDoubleNull, gammaFromDoubleNull, gammabarFromDoubleNull,
    Gt36Q.Chart.bondiNu, Gt36Q.Chart.bondiLambda,
    Gt36.bondiGamma, Gt36.bondiGammabar] at he ⊢
  exact he

/-- Graph node P:bondi-coordinates (arXiv v1 L.932–934): the mass of the
source-defined Bondi fields is the frozen Hawking mass at every point of the
qualified chart (the mass formula needs no sign condition). -/
theorem mass_pullback_of_gt36 {k : ℕ} {Λ : ℝ} {D S : Set (ℝ × ℝ)}
    {Ω2 r φ : ℝ × ℝ → ℝ} (h : Gt36R.BondiConclusion k Λ D S Ω2 r φ)
    (hsol : IsDoubleNullSolution k Λ D Ω2 r φ) (hS : S ⊆ D)
    (hv : ∀ p ∈ S, 0 < partialV D r p) :
    ∀ (p : ℝ × ℝ) (hp : p ∈ S), mass Λ (Chart.ofGt36 h hsol hS hv)
        ⟨bondiCoordinates r p, p, hp, rfl⟩ = hawkingMass Λ D Ω2 r p := by
  intro p hp
  have hg := fieldAt_chart (Chart.ofGt36 h hsol hS hv) (gammaFromDoubleNull D Ω2 r) hp
  have hb := fieldAt_chart (Chart.ofGt36 h hsol hS hv) (gammabarFromDoubleNull D r) hp
  have hm := (h.mass p hp).symm
  unfold mass gamma gammabar field
  dsimp only
  rw [hg, hb]
  exact hm

/-- Graph node P:bondi-coordinates (arXiv v1 L.936; GT-36 centre gauge):
the source normalization nu=0 on the centre gives lambda=0, gamma=2,
and gammabar=1 for the actual chart fields. -/
theorem centre_values_of_gt36 {k : ℕ} {Λ : ℝ} {D S : Set (ℝ × ℝ)}
    {Ω2 r φ : ℝ × ℝ → ℝ} (h : Gt36R.BondiConclusion k Λ D S Ω2 r φ)
    (hsol : IsDoubleNullSolution k Λ D Ω2 r φ) (hS : S ⊆ D)
    (hv : ∀ p ∈ S, 0 < partialV D r p)
    {p : ℝ × ℝ} (hp : p ∈ S ∩ centerLine)
    (hν : nu (Chart.ofGt36 h hsol hS hv)
      ⟨bondiCoordinates r p, p, centre_mem_signSet_of_gt36 h hsol hS hv hp, rfl⟩ = 0) :
    lambda (Chart.ofGt36 h hsol hS hv)
        ⟨bondiCoordinates r p, p, centre_mem_signSet_of_gt36 h hsol hS hv hp, rfl⟩ = 0 ∧
    gamma (Chart.ofGt36 h hsol hS hv) ⟨bondiCoordinates r p, p, hp.1, rfl⟩ = 2 ∧
    gammabar (Chart.ofGt36 h hsol hS hv) ⟨bondiCoordinates r p, p, hp.1, rfl⟩ = 1 := by
  have hps := centre_mem_signSet_of_gt36 h hsol hS hv hp
  obtain ⟨_, hγ, hbariff, _⟩ := h.centreGauge p hp
  have hνraw : Gt36Q.Chart.bondiNu D Ω2 r p = 0 := by
    have hc := fieldAt_chart (Chart.ofGt36 h hsol hS hv) (nuFromDoubleNull D Ω2 r) hps.1
    simpa only [nu, hc, nuFromDoubleNull, gammaFromDoubleNull, gammabarFromDoubleNull,
      Gt36Q.Chart.bondiNu, Gt36.bondiGamma, Gt36.bondiGammabar] using hν
  have hbar : Gt36.bondiGammabar D r p = 1 := hbariff.mp hνraw
  have hγval : Gt36.bondiGamma D Ω2 r p = 2 := by simpa only [hbar, mul_one] using hγ
  have hell : lambda (Chart.ofGt36 h hsol hS hv)
      ⟨bondiCoordinates r p, p, hps, rfl⟩ = 0 := by
    have hc := fieldAt_chart (Chart.ofGt36 h hsol hS hv) (lambdaFromDoubleNull D Ω2 r) hps.1
    simp only [lambda, hc, lambdaFromDoubleNull]
    change (Real.log (Gt36.bondiGamma D Ω2 r p / 2) - Real.log (Gt36.bondiGammabar D r p)) / 2 = 0
    rw [hγval, hbar]
    norm_num
  have hg := fieldAt_chart (Chart.ofGt36 h hsol hS hv) (gammaFromDoubleNull D Ω2 r) hp.1
  have hb := fieldAt_chart (Chart.ofGt36 h hsol hS hv) (gammabarFromDoubleNull D r) hp.1
  refine ⟨hell, ?_, ?_⟩
  · unfold gamma field
    dsimp only
    rw [hg]
    exact hγval
  · unfold gammabar field
    dsimp only
    rw [hb]
    exact hbar

end CriticalCollapse.Defs170.Bondi
