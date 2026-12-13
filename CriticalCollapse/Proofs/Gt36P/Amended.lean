module

public import CriticalCollapse.Proofs.Gt36P.Bondi

@[expose] public section

namespace CriticalCollapse.Gt36P

open Set Filter Topology Calc Gt36 Gt36P.Chart

/-- The one-sided chart and three Bondi field regularities of GT-36,
GENERAL-THEORY L.958–960,. Derivatives defining the fields stay on
ambient D when the chart is restricted to S. -/
def BondiChart (k : ℕ) (D S : Set (ℝ × ℝ)) (Ω2 r φ : ℝ × ℝ → ℝ) : Prop :=
  let B := bondiMap r
  let Bi := Function.invFunOn B S
  BijOn B S (B '' S) ∧ LeftInvOn Bi B S ∧ RightInvOn Bi B (B '' S) ∧
  ContDiffOn ℝ (k+1 : ℕ) B S ∧ ContDiffOn ℝ (k+1 : ℕ) Bi (B '' S) ∧
  ContDiffOn ℝ k (fun q => bondiGamma D Ω2 r (Bi q)) (B '' S) ∧
  ContDiffOn ℝ k (fun q => bondiGammabar D r (Bi q)) (B '' S) ∧
  ContDiffOn ℝ k (fun q => φ (Bi q)) (B '' S)

/-- The exact standing RC condition, GENERAL-THEORY section 0 L.73:
radius zero precisely at the centre, positive elsewhere, and mass zero there.
No diagonal-segment or first-jet hypothesis is included. -/
structure RegularCentre (Λ : ℝ) (D : Set (ℝ × ℝ)) (Ω2 r : ℝ × ℝ → ℝ) : Prop where
  radius : ∀ p ∈ D, 0 ≤ r p ∧ (r p = 0 ↔ p ∈ centerLine)
  mass : ∀ p ∈ D, p ∈ centerLine → hawkingMass Λ D Ω2 r p = 0

/-- Graph node GT-36 (arXiv v1 L.923–927): on any portion with
r_u<0 the explicit logarithmic coefficients are C^k in Bondi coordinates,
satisfy both exponential identities, and give the stated metric on tangent
increments (du,dv,dtheta). No sign is imposed outside this portion. -/
theorem gt36_signed_metric {k : ℕ} {Λ : ℝ} {D S T : Set (ℝ × ℝ)}
    {Ω2 r φ : ℝ × ℝ → ℝ} (hsol : IsDoubleNullSolution k Λ D Ω2 r φ)
    (hS : S ⊆ D) (hv : ∀ p ∈ S, 0 < partialV D r p)
    (hchart : BondiChart k D S Ω2 r φ) (hT : T ⊆ S)
    (hu : ∀ p ∈ T, partialU D r p < 0) :
    let B := bondiMap r
    let Bi := Function.invFunOn B S
    ContDiffOn ℝ k (fun q => bondiNu D Ω2 r (Bi q)) (B '' T) ∧
    ContDiffOn ℝ k (fun q => bondiLambda D Ω2 r (Bi q)) (B '' T) ∧
    ∀ p ∈ T,
      bondiGamma D Ω2 r p = 2 * Real.exp (bondiNu D Ω2 r p + bondiLambda D Ω2 r p) ∧
      bondiGammabar D r p = Real.exp (bondiNu D Ω2 r p - bondiLambda D Ω2 r p) ∧
      ∀ a b c : ℝ,
        -Ω2 p * a * b + r p ^ 2 * c ^ 2 =
          -Real.exp (2 * bondiNu D Ω2 r p) * a ^ 2 -
          2 * Real.exp (bondiNu D Ω2 r p + bondiLambda D Ω2 r p) * a *
            (partialU D r p * a + partialV D r p * b) + r p ^ 2 * c ^ 2 := by
  let B := bondiMap r
  let Bi := Function.invFunOn B S
  have hleft : LeftInvOn Bi B S := hchart.2.1
  have hBT : B '' T ⊆ B '' S := image_mono hT
  have hg : ∀ p ∈ T, 0 < bondiGamma D Ω2 r p := fun p hp =>
    div_pos (hsol.2.2.2.2.2.1 p (hS (hT hp))) (hv p (hT hp))
  have hb : ∀ p ∈ T, 0 < bondiGammabar D r p := fun p hp =>
    mul_pos_of_neg_of_neg (by norm_num) (hu p hp)
  have hgp : ∀ q ∈ B '' T, 0 < bondiGamma D Ω2 r (Bi q) := by
    rintro q ⟨p,hp,rfl⟩
    rw [hleft (hT hp)]
    exact hg p hp
  have hbp : ∀ q ∈ B '' T, 0 < bondiGammabar D r (Bi q) := by
    rintro q ⟨p,hp,rfl⟩
    rw [hleft (hT hp)]
    exact hb p hp
  have hlg : ContDiffOn ℝ k (fun q => Real.log (bondiGamma D Ω2 r (Bi q) / 2)) (B '' T) :=
    ((hchart.2.2.2.2.2.1.mono hBT).div contDiffOn_const
      (by intro q hq; norm_num)).log
      (fun q hq => (div_pos (hgp q hq) (by norm_num)).ne')
  have hlb := (hchart.2.2.2.2.2.2.1.mono hBT).log (fun q hq => (hbp q hq).ne')
  refine ⟨(hlg.add hlb).div contDiffOn_const (by intro q hq; norm_num),
    (hlg.sub hlb).div contDiffOn_const (by intro q hq; norm_num),?_⟩
  intro p hp
  obtain ⟨hγ,hbar⟩ := gt36_metric_relations (hg p hp) (hb p hp)
  refine ⟨hγ,hbar,?_⟩
  have he : Real.exp (2 * bondiNu D Ω2 r p) =
      bondiGamma D Ω2 r p * bondiGammabar D r p / 2 := by
    calc
      _ = Real.exp (bondiNu D Ω2 r p + bondiLambda D Ω2 r p) *
          Real.exp (bondiNu D Ω2 r p - bondiLambda D Ω2 r p) := by
        rw [← Real.exp_add]
        congr 1; ring
      _ = _ := by rw [hγ,hbar]; ring
  have hc : 2 * Real.exp (bondiNu D Ω2 r p + bondiLambda D Ω2 r p) =
      bondiGamma D Ω2 r p := hγ.symm
  intro a b c
  rw [he,hc]
  unfold bondiGamma bondiGammabar
  have hvne := (hv p (hT hp)).ne'
  field_simp [hvne]
  ring

/-- The exponential clause of GT-36 AS, using the explicitly defined
logarithmic nu/lambda from arXiv v1 L.923–927. Its tangent-increment identity
is the pullback of the full Bondi metric, including the angular term. -/
def ExponentialMetric (k : ℕ) (D S T : Set (ℝ × ℝ))
    (Ω2 r : ℝ × ℝ → ℝ) : Prop :=
  let B := bondiMap r
  let Bi := Function.invFunOn B S
  ContDiffOn ℝ k (fun q => bondiNu D Ω2 r (Bi q)) (B '' T) ∧
  ContDiffOn ℝ k (fun q => bondiLambda D Ω2 r (Bi q)) (B '' T) ∧
  ∀ p ∈ T,
    bondiGamma D Ω2 r p = 2 * Real.exp (bondiNu D Ω2 r p + bondiLambda D Ω2 r p) ∧
    bondiGammabar D r p = Real.exp (bondiNu D Ω2 r p - bondiLambda D Ω2 r p) ∧
    ∀ a b c : ℝ,
      -Ω2 p * a * b + r p ^ 2 * c ^ 2 =
        -Real.exp (2 * bondiNu D Ω2 r p) * a ^ 2 -
        2 * Real.exp (bondiNu D Ω2 r p + bondiLambda D Ω2 r p) * a *
          (partialU D r p * a + partialV D r p * b) + r p ^ 2 * c ^ 2

/-- The complete conclusion on a qualified chart or its restriction,
GENERAL-THEORY L.958–969 as amended by /053. The regularity
 equivalence quantifies arbitrary lapse/scalar candidates with the radius
and chart fixed. Conversion identities allow any source subdomain with
unique within-domain derivatives; the radius coefficients always use D.
This typing condition on test derivatives is not a hypothesis on S. -/
structure BondiConclusion (k : ℕ) (Λ : ℝ) (D S : Set (ℝ × ℝ))
    (Ω2 r φ : ℝ × ℝ → ℝ) : Prop where
  chart : BondiChart k D S Ω2 r φ
  centreImage : bondiMap r '' (S ∩ centerLine) =
    (bondiMap r '' S) ∩ {q : ℝ × ℝ | q.2 = 0}
  regularity : ∀ A F : ℝ × ℝ → ℝ,
    let B := bondiMap r
    let Bi := Function.invFunOn B S
    (ContDiffOn ℝ k A S ∧ ContDiffOn ℝ k F S) ↔
      (ContDiffOn ℝ k (fun q => bondiGamma D A r (Bi q)) (B '' S) ∧
       ContDiffOn ℝ k (fun q => bondiGammabar D r (Bi q)) (B '' S) ∧
       ContDiffOn ℝ k (fun q => F (Bi q)) (B '' S))
  mass : ∀ p ∈ S, hawkingMass Λ D Ω2 r p =
    1 - 2 * bondiGammabar D r p / bondiGamma D Ω2 r p - Λ * r p ^ 2
  conversion : ∀ Q : Set (ℝ × ℝ), Q ⊆ D → UniqueDiffOn ℝ Q →
    ∀ p ∈ Q ∩ S, ∀ F : ℝ × ℝ → ℝ,
      DifferentiableWithinAt ℝ F (bondiMap r '' Q) (bondiMap r p) →
      partialV (bondiMap r '' Q) F (bondiMap r p) =
        partialV Q (fun q => F (bondiMap r q)) p / partialV D r p ∧
      partialU (bondiMap r '' Q) F (bondiMap r p) -
        (1/2) * bondiGammabar D r p * partialV (bondiMap r '' Q) F (bondiMap r p) =
          partialU Q (fun q => F (bondiMap r q)) p
  metric : ∀ T : Set (ℝ × ℝ), T ⊆ S →
    (∀ p ∈ T, partialU D r p < 0) → ExponentialMetric k D S T Ω2 r
  centreGauge : ∀ p ∈ S ∩ centerLine,
    0 < bondiGammabar D r p ∧
    bondiGamma D Ω2 r p = 2 * bondiGammabar D r p ∧
    (bondiNu D Ω2 r p = 0 ↔ bondiGammabar D r p = 1) ∧
    (bondiGammabar D r p = 1 ↔ partialU D r p = -1/2)

/-- Graph node GT-36 (GENERAL-THEORY L.969): a proved chart
transports the regularity of arbitrary candidate fields in both directions,
even on an arbitrary restriction with no unique-derivative assumption. -/
theorem gt36_chart_regularity_iff {k : ℕ} {Λ : ℝ} {D S : Set (ℝ × ℝ)}
    {Ω2 r φ : ℝ × ℝ → ℝ} (hsol : IsDoubleNullSolution k Λ D Ω2 r φ)
    (hS : S ⊆ D) (hv : ∀ p ∈ S, 0 < partialV D r p)
    (hchart : BondiChart k D S Ω2 r φ) (A F : ℝ × ℝ → ℝ) :
    let B := bondiMap r
    let Bi := Function.invFunOn B S
    (ContDiffOn ℝ k A S ∧ ContDiffOn ℝ k F S) ↔
      (ContDiffOn ℝ k (fun q => bondiGamma D A r (Bi q)) (B '' S) ∧
       ContDiffOn ℝ k (fun q => bondiGammabar D r (Bi q)) (B '' S) ∧
       ContDiffOn ℝ k (fun q => F (Bi q)) (B '' S)) := by
  let B := bondiMap r
  let Bi := Function.invFunOn B S
  have hleft : LeftInvOn Bi B S := hchart.2.1
  have hBk : ContDiffOn ℝ k B S := hchart.2.2.2.1.of_le (by norm_cast; omega)
  have hBik : ContDiffOn ℝ k Bi (B '' S) := hchart.2.2.2.2.1.of_le (by norm_cast; omega)
  have hmap : MapsTo Bi (B '' S) S := (surjOn_image B S).mapsTo_invFunOn
  have hrv := (contDiffOn_partialV hsol.2.1 hsol.2.2.2.1).mono hS
  have hru := (contDiffOn_partialU hsol.2.1 hsol.2.2.2.1).mono hS
  constructor
  · rintro ⟨hA,hF⟩
    exact ⟨(hA.div hrv (fun p hp => (hv p hp).ne')).comp hBik hmap,
      (contDiffOn_const.mul hru).comp hBik hmap, hF.comp hBik hmap⟩
  · rintro ⟨hγ,_,hF⟩
    have hγpull := hγ.comp hBk hchart.1.mapsTo
    have hFpull := hF.comp hBk hchart.1.mapsTo
    refine ⟨(hγpull.mul hrv).congr ?_,hFpull.congr ?_⟩
    · intro p hp
      change A p = bondiGamma D A r (Bi (B p)) * partialV D r p
      rw [hleft hp]
      exact (div_mul_cancel₀ _ (hv p hp).ne').symm
    · intro p hp
      change F p = F (Bi (B p))
      rw [hleft hp]

/-- Graph node GT-36 (GENERAL-THEORY L.958–969, /053): assemble
all clauses from a previously proved one-sided chart. This helper's chart
input is discharged in the full export below, not added to its contract. -/
theorem gt36_complete_of_chart {k : ℕ} {Λ : ℝ} {D S : Set (ℝ × ℝ)}
    {Ω2 r φ : ℝ × ℝ → ℝ} (hsol : IsDoubleNullSolution k Λ D Ω2 r φ)
    (hRC : RegularCentre Λ D Ω2 r) (hS : S ⊆ D)
    (hv : ∀ p ∈ S, 0 < partialV D r p) (hchart : BondiChart k D S Ω2 r φ) :
    BondiConclusion k Λ D S Ω2 r φ := by
  refine ⟨hchart,gt36_qualified_centre_image (fun p hp => (hRC.radius p hp).2) hS,
    gt36_chart_regularity_iff hsol hS hv hchart,?_,?_,?_,?_⟩
  · intro p hp
    exact gt36_mass_identity (hsol.2.2.2.2.2.1 p (hS hp)).ne' (hv p hp).ne'
  · intro Q hQ hQU p hp F hF
    have hdr := hsol.2.2.2.1.differentiableOn (by simp) p (hQ hp.1)
    have heU := Model2.partialU_subset hQ hQU hp.1 hdr
    have heV := Model2.partialV_subset hQ hQU hp.1 hdr
    have hebar : bondiGammabar Q r p = bondiGammabar D r p := by
      unfold bondiGammabar
      rw [heU]
    have hconv := gt36_conversion_identities hQU hp.1
      (hdr.mono hQ) hF (by rw [heV]; exact (hv p hp.2).ne')
    simpa only [heV,hebar] using hconv
  · intro T hT hu
    exact gt36_signed_metric hsol hS hv hchart hT hu
  · intro p hp
    have hc := gt36_centre_gauge_of_mass (hsol.2.2.2.2.2.1 p (hS hp.1)) (hv p hp.1)
      ((hRC.radius p (hS hp.1)).2.mpr hp.2) (hRC.mass p (hS hp.1) hp.2)
    refine ⟨?_,hc⟩
    have hg : 0 < bondiGamma D Ω2 r p := div_pos (hsol.2.2.2.2.2.1 p (hS hp.1)) (hv p hp.1)
    rw [hc.1] at hg
    linarith

/-- Graph node GT-36: arbitrary subsets of an established chart
inherit its inverse and field regularity; the defining derivatives keep
the ambient domain D, including on subsets without interior. -/
theorem gt36_chart_restrict {k : ℕ} {D S T : Set (ℝ × ℝ)}
    {Ω2 r φ : ℝ × ℝ → ℝ} (hchart : BondiChart k D S Ω2 r φ) (hT : T ⊆ S) :
    BondiChart k D T Ω2 r φ := by
  classical
  let B := bondiMap r
  let g := Function.invFunOn B S
  let f := Function.invFunOn B T
  have hi : InjOn B T := hchart.1.injOn.mono hT
  have hf : LeftInvOn f B T := hi.leftInvOn_invFunOn
  have hg : LeftInvOn g B S := hchart.2.1
  have he : EqOn f g (B '' T) := by
    rintro q ⟨p,hp,rfl⟩
    exact (hf hp).trans (hg (hT hp)).symm
  have hBT : B '' T ⊆ B '' S := image_mono hT
  exact ⟨⟨fun p hp => mem_image_of_mem B hp,hi,surjOn_image B T⟩,hf,
    (surjOn_image B T).rightInvOn_invFunOn,hchart.2.2.2.1.mono hT,
    (hchart.2.2.2.2.1.mono hBT).congr he,
    (hchart.2.2.2.2.2.1.mono hBT).congr (fun q hq => congrArg (bondiGamma D Ω2 r) (he hq)),
    (hchart.2.2.2.2.2.2.1.mono hBT).congr (fun q hq => congrArg (bondiGammabar D r) (he hq)),
    (hchart.2.2.2.2.2.2.2.mono hBT).congr (fun q hq => congrArg φ (he hq))⟩

/-- Graph node GT-36 ( /053, GENERAL-THEORY L.958–969): every
qualified global chart and each of its arbitrary restrictions satisfy
all amended clauses. The strip form contains translated triangles and
rectangles; its interval-slice geometry supplies injectivity, not a premise
asserting a chart or inverse. -/
theorem gt36_qualified_complete {k : ℕ} {Λ top : ℝ} {I : Set ℝ} {lower : ℝ → ℝ}
    {D S : Set (ℝ × ℝ)} {Ω2 r φ : ℝ × ℝ → ℝ}
    (hsol : IsDoubleNullSolution k Λ D Ω2 r φ) (hRC : RegularCentre Λ D Ω2 r)
    (hlower : Continuous lower)
    (hrel : ∃ U : Set (ℝ × ℝ), IsOpen U ∧
      D = U ∩ {p | p.1 ∈ I ∧ lower p.1 ≤ p.2 ∧ p.2 ≤ top})
    (hsections : ∀ u : ℝ, ({v : ℝ | (u,v) ∈ D}).OrdConnected)
    (hv : ∀ p ∈ D, 0 < partialV D r p) (hS : S ⊆ D) :
    BondiConclusion k Λ D S Ω2 r φ :=
  gt36_complete_of_chart hsol hRC hS (fun p hp => hv p (hS hp))
    (gt36_qualified_restriction hsol hlower hrel hsections hv hS)

/-- Graph node GT-36 ( /053, GENERAL-THEORY L.958–969): the full
amended conclusion holds on a relative neighbourhood of every point
with r_v>0, including retained one-sided boundary points. A global
interval-slice premise is unnecessary for this local assertion. -/
theorem gt36_local_complete {k : ℕ} {Λ top : ℝ} {I : Set ℝ} {lower : ℝ → ℝ}
    {D : Set (ℝ × ℝ)} {Ω2 r φ : ℝ × ℝ → ℝ}
    (hsol : IsDoubleNullSolution k Λ D Ω2 r φ) (hRC : RegularCentre Λ D Ω2 r)
    (hlower : Continuous lower)
    (hrel : ∃ U : Set (ℝ × ℝ), IsOpen U ∧
      D = U ∩ {p | p.1 ∈ I ∧ lower p.1 ≤ p.2 ∧ p.2 ≤ top})
    {p : ℝ × ℝ} (hp : p ∈ D) (hvp : 0 < partialV D r p) :
    ∃ E : Set (ℝ × ℝ), E ⊆ D ∧ E ∈ 𝓝[D] p ∧ p ∈ E ∧
      (∀ q ∈ E, 0 < partialV D r q) ∧ BondiConclusion k Λ D E Ω2 r φ := by
  obtain ⟨E,hED,hEn,hpE,hchart⟩ := gt36_local_bondi hsol hlower hrel hp hvp
  let S := E ∩ {q | 0 < partialV D r q}
  have hSD : S ⊆ D := fun q hq => hED hq.1
  have hvS : ∀ q ∈ S, 0 < partialV D r q := fun q hq => hq.2
  have hpos : {q | 0 < partialV D r q} ∈ 𝓝[D] p :=
    ((contDiffOn_partialV hsol.2.1 hsol.2.2.2.1).continuousOn p hp).eventually_const_lt hvp
  exact ⟨S,hSD,inter_mem hEn hpos,⟨hpE,hvp⟩,hvS,
    gt36_complete_of_chart hsol hRC hSD hvS (gt36_chart_restrict hchart inter_subset_left)⟩

/-- Graph node GT-36 ( /053): every subset of a development's precise
positive-r_v region has the full amended conclusion and the exponential
metric on the whole subset. The ingoing sign is proved by landed GT-08;
no sign, inverse or interval-slice hypothesis is added. -/
theorem gt36_development_complete {k : ℕ} {Λ R : ℝ} {φd : ℝ → ℝ}
    {D S : Set (ℝ × ℝ)} {Ω2 r φ : ℝ × ℝ → ℝ}
    (hdev : IsDevelopment k Λ R φd D Ω2 r φ) (hΛ : Λ < 0)
    (hS : S ⊆ positiveBondiRegion D r) :
    BondiConclusion k Λ D S Ω2 r φ ∧ ExponentialMetric k D S S Ω2 r := by
  have hsol := hdev.2.2.2.2.2.1
  have hRC : RegularCentre Λ D Ω2 r := ⟨hdev.2.2.2.2.2.2.1,hdev.2.2.2.2.2.2.2.1⟩
  have hSD : S ⊆ D := fun p hp => (hS hp).1
  have hv : ∀ p ∈ S, 0 < partialV D r p := fun p hp => (hS hp).2
  have hfull := gt36_complete_of_chart hsol hRC hSD hv (gt36_subregion_chart hdev hS)
  exact ⟨hfull,hfull.metric S Subset.rfl
    (fun p hp => BpMon4.gt08_duRadiusNegative hdev hΛ (hSD hp))⟩

/-- The complete amended GT-36 contract (GENERAL-THEORY L.956–969,
 /053): global qualified charts with arbitrary restrictions, local
one-sided charts at every positive outgoing derivative, and the derived
development specialization. Each chart carries every field, mass,
conversion, regularity, centre and sign-qualified metric clause above.
The quantified strip geometry includes triangles (lower=id) and rectangles
(lower constant). There are no analytic constants to quantify. -/
structure AmendedGT36 (k : ℕ) (Λ : ℝ) (D : Set (ℝ × ℝ))
    (Ω2 r φ : ℝ × ℝ → ℝ) : Prop where
  globalCharts : ∀ (I : Set ℝ) (lower : ℝ → ℝ) (top : ℝ), Continuous lower →
    (∃ U : Set (ℝ × ℝ), IsOpen U ∧
      D = U ∩ {p | p.1 ∈ I ∧ lower p.1 ≤ p.2 ∧ p.2 ≤ top}) →
    (∀ u : ℝ, ({v : ℝ | (u,v) ∈ D}).OrdConnected) →
    (∀ p ∈ D, 0 < partialV D r p) →
    ∀ S : Set (ℝ × ℝ), S ⊆ D → BondiConclusion k Λ D S Ω2 r φ
  localCharts : ∀ (I : Set ℝ) (lower : ℝ → ℝ) (top : ℝ), Continuous lower →
    (∃ U : Set (ℝ × ℝ), IsOpen U ∧
      D = U ∩ {p | p.1 ∈ I ∧ lower p.1 ≤ p.2 ∧ p.2 ≤ top}) →
    ∀ p ∈ D, 0 < partialV D r p →
    ∃ E : Set (ℝ × ℝ), E ⊆ D ∧ E ∈ 𝓝[D] p ∧ p ∈ E ∧
      (∀ q ∈ E, 0 < partialV D r q) ∧ BondiConclusion k Λ D E Ω2 r φ
  development : ∀ (R : ℝ) (φd : ℝ → ℝ),
    IsDevelopment k Λ R φd D Ω2 r φ → Λ < 0 →
    ∀ S : Set (ℝ × ℝ), S ⊆ positiveBondiRegion D r →
      BondiConclusion k Λ D S Ω2 r φ ∧ ExponentialMetric k D S S Ω2 r

/-- Graph node GT-36 AS AMENDED by
(GENERAL-THEORY L.956–969; arXiv v1 L.918–940, L.893–898): one export of
all chart, regularity, metric, mass, conversion and normalization clauses.
The only source inputs are the frozen C^k solution and standing RC;
k>=2 is already included in the frozen carrier. Qualified geometry and
r_v positivity are scoped to the charts, and r_u negativity only to the
exponential metric. The development branch discharges that sign. -/
theorem gt36_amended {k : ℕ} {Λ : ℝ} {D : Set (ℝ × ℝ)} {Ω2 r φ : ℝ × ℝ → ℝ}
    (hsol : IsDoubleNullSolution k Λ D Ω2 r φ) (hRC : RegularCentre Λ D Ω2 r) :
    AmendedGT36 k Λ D Ω2 r φ := by
  constructor
  · intro I lower top hlower hrel hsections hv S hS
    exact gt36_qualified_complete hsol hRC hlower hrel hsections hv hS
  · intro I lower top hlower hrel p hp hvp
    exact gt36_local_complete hsol hRC hlower hrel hp hvp
  · intro R φd hdev hΛ S hS
    exact gt36_development_complete hdev hΛ hS

end CriticalCollapse.Gt36P
