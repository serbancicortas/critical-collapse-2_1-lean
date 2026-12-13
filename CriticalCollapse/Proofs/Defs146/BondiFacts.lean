module

public import CriticalCollapse.Proofs.Defs146.BondiCoordinates

@[expose] public section

namespace CriticalCollapse.Defs146.Bondi

open Set

/-- Graph node P:bondi-coordinates (arXiv v1 L.919–929; GT-36 L.958–960):
the source-defined map and fields have the landed chart and regularity
facts. The premise is precisely the predecessor's chart conclusion; none
of those consequences is used as the definition of a coordinate or field. -/
theorem chart_facts_of_gt36 {k : ℕ} {Λ : ℝ} {D S : Set (ℝ × ℝ)}
    {Ω2 r φ : ℝ × ℝ → ℝ} (h : Gt36R.BondiConclusion k Λ D S Ω2 r φ) :
    let B := bondiCoordinates r
    let Bi := Function.invFunOn B S
    BijOn B S (B '' S) ∧ LeftInvOn Bi B S ∧ RightInvOn Bi B (B '' S) ∧
    ContDiffOn ℝ (k+1:ℕ) B S ∧ ContDiffOn ℝ (k+1:ℕ) Bi (B '' S) ∧
    ContDiffOn ℝ k (fun q => Ω2 (Bi q)/partialV D r (Bi q)) (B '' S) ∧
    ContDiffOn ℝ k (fun q => -2*partialU D r (Bi q)) (B '' S) ∧
    ContDiffOn ℝ k (scalar S r φ) (B '' S) := h.chart

/-- Graph node P:bondi-coordinates (arXiv v1 L.922–929; GT-36):
the actual Bondi fields reproduce the double-null metric on the real ansatz
sign domain. Every derivative remains on ambient D. -/
theorem metric_pullback_of_gt36 {k : ℕ} {Λ : ℝ} {D S T : Set (ℝ × ℝ)}
    {Ω2 r φ : ℝ × ℝ → ℝ} (h : Gt36R.BondiConclusion k Λ D S Ω2 r φ)
    (hT : T ⊆ S) (hu : ∀ p ∈ T, partialU D r p < 0) :
    ∀ p ∈ T, ∀ du dv dtheta : ℝ,
      -Ω2 p*du*dv + r p^2*dtheta^2 =
        metric (nu D S Ω2 r) (lambda D S Ω2 r) (bondiCoordinates r p)
          du (partialU D r p*du+partialV D r p*dv) dtheta := by
  intro p hp du dv dtheta
  have hinv : Function.invFunOn (bondiCoordinates r) S (bondiCoordinates r p)=p :=
    h.chart.2.1 (hT hp)
  have hinvPair : Function.invFunOn (bondiCoordinates r) S (p.1,r p)=p := hinv
  have he := ((h.metric T hT hu).2.2 p hp).2.2 du dv dtheta
  simpa only [metric,nu,lambda,field,hinv,hinvPair,bondiCoordinates,nuFromDoubleNull,
    lambdaFromDoubleNull,Gt36Q.Chart.bondiNu,Gt36Q.Chart.bondiLambda,
    Gt36.bondiGamma,Gt36.bondiGammabar] using he

/-- Graph node P:bondi-coordinates (arXiv v1 L.932–934): the mass of the
source-defined Bondi fields is the frozen Hawking mass in the qualified
chart, on the same real exponential ansatz sign domain. -/
theorem mass_pullback_of_gt36 {k : ℕ} {Λ : ℝ} {D S T : Set (ℝ × ℝ)}
    {Ω2 r φ : ℝ × ℝ → ℝ} (h : Gt36R.BondiConclusion k Λ D S Ω2 r φ)
    (hT : T ⊆ S) (hu : ∀ p ∈ T, partialU D r p < 0) :
    ∀ p ∈ T, mass Λ (nu D S Ω2 r) (lambda D S Ω2 r) (bondiCoordinates r p) =
      hawkingMass Λ D Ω2 r p := by
  intro p hp
  have hinv : Function.invFunOn (bondiCoordinates r) S (bondiCoordinates r p)=p :=
    h.chart.2.1 (hT hp)
  obtain ⟨hγ,hbar,_⟩ := (h.metric T hT hu).2.2 p hp
  have hν : nu D S Ω2 r (bondiCoordinates r p) = Gt36Q.Chart.bondiNu D Ω2 r p := by
    simp only [nu,field,hinv,nuFromDoubleNull,Gt36Q.Chart.bondiNu,Gt36.bondiGamma,Gt36.bondiGammabar]
  have hell : lambda D S Ω2 r (bondiCoordinates r p) = Gt36Q.Chart.bondiLambda D Ω2 r p := by
    simp only [lambda,field,hinv,lambdaFromDoubleNull,Gt36Q.Chart.bondiLambda,Gt36.bondiGamma,Gt36.bondiGammabar]
  unfold mass gamma gammabar
  rw [hν,hell,← hγ,← hbar]
  exact (h.mass p (hT hp)).symm

/-- Graph node P:bondi-coordinates (arXiv v1 L.936; GT-36 centre gauge):
the source normalization nu=0 on the centre gives lambda=0, gamma=2,
and gammabar=1 for the actual chart fields. -/
theorem centre_values_of_gt36 {k : ℕ} {Λ : ℝ} {D S : Set (ℝ × ℝ)}
    {Ω2 r φ : ℝ × ℝ → ℝ} (h : Gt36R.BondiConclusion k Λ D S Ω2 r φ)
    {p : ℝ × ℝ} (hp : p ∈ S ∩ centerLine)
    (hν : nu D S Ω2 r (bondiCoordinates r p)=0) :
    lambda D S Ω2 r (bondiCoordinates r p)=0 ∧
    gamma (nu D S Ω2 r) (lambda D S Ω2 r) (bondiCoordinates r p)=2 ∧
    gammabar (nu D S Ω2 r) (lambda D S Ω2 r) (bondiCoordinates r p)=1 := by
  have hinv : Function.invFunOn (bondiCoordinates r) S (bondiCoordinates r p)=p :=
    h.chart.2.1 hp.1
  have hνraw : Gt36Q.Chart.bondiNu D Ω2 r p=0 := by
    simpa only [nu,field,hinv,nuFromDoubleNull,Gt36Q.Chart.bondiNu,
      Gt36.bondiGamma,Gt36.bondiGammabar] using hν
  obtain ⟨_,hγ,hbariff,_⟩ := h.centreGauge p hp
  have hbar : Gt36.bondiGammabar D r p=1 := hbariff.mp hνraw
  have hγval : Gt36.bondiGamma D Ω2 r p=2 := by simpa only [hbar,mul_one] using hγ
  have hell : lambda D S Ω2 r (bondiCoordinates r p)=0 := by
    simp only [lambda,field,hinv,lambdaFromDoubleNull]
    change (Real.log (Gt36.bondiGamma D Ω2 r p/2)-Real.log (Gt36.bondiGammabar D r p))/2=0
    rw [hγval,hbar]
    norm_num
  exact ⟨hell,by simp [gamma,hν,hell],by simp [gammabar,hν,hell]⟩

end CriticalCollapse.Defs146.Bondi
