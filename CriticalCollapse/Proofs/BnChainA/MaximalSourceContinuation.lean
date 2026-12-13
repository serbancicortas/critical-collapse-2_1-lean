module

public import CriticalCollapse.Proofs.BnChainA.SourceChartContinuation

@[expose] public section
namespace CriticalCollapse.BnChainA
open Set Geom Gcc258 LocRi191 DoubleNull BnChainB

/-- Graph node BND-O1, non-vacuous source-data application
: bare mixed data
construct ONE maximal backward development as the union of all members.
Every regional development with these data is identified on its entire
domain, before the full two-clause BNASM-B2 application. The implication
retains every source-coordinate data, centre, mass and positivity clause.
This does not assert the outstanding regional BNASM-B2 estimates. -/
theorem bndO1_source_from_mixed_data {n : ℕ} (hn : 4 ≤ n)
    {Λ uIn ε εFam vStar B η : ℝ} {a₀ : ℝ → ℝ}
    {XL : ℝ → ℝ × ℝ × ℝ} {Ω r φ : ℝ × ℝ → ℝ}
    (hΛ : Λ < 0) (_hε : ε ∈ Ioo (0:ℝ) εFam)
    (hS : Elem.uEps ε ≤ vStar) (hvStar : vStar < 0) (hB : 0 ≤ B)
    (hdata : MixedData 3 Λ uIn (Elem.uEps ε) (bnc01CommonCoordinate n vStar B) η
      (fun u => (1-ε)*a₀ u) XL Ω r φ)
    (hcone : ∀ t ∈ Icc (Elem.uEps ε) (bnc01CommonCoordinate n vStar B),
      0 < derivWithin (fun s => (XL s).1)
        (Icc (Elem.uEps ε) (bnc01CommonCoordinate n vStar B)) t)
 :
    ∃ d : BackwardDevelopment 3 Λ
      (kM uIn (Elem.uEps ε) (bnc01CommonCoordinate n vStar B))
      (dataM uIn (Elem.uEps ε) (bnc01CommonCoordinate n vStar B))
      centerLine (fun u => (1-ε)*a₀ u)
      (fun p => Real.exp (mixedDatum (Elem.uEps ε) (fun u => (1-ε)*a₀ u) XL p).2.1)
      (fun p => (mixedDatum (Elem.uEps ε) (fun u => (1-ε)*a₀ u) XL p).1)
      (fun p => (mixedDatum (Elem.uEps ε) (fun u => (1-ε)*a₀ u) XL p).2.2),
    IsMaximalBackwardDevelopment d ∧
    d.domain = backwardUnionDomain 3 Λ
      (kM uIn (Elem.uEps ε) (bnc01CommonCoordinate n vStar B))
      (dataM uIn (Elem.uEps ε) (bnc01CommonCoordinate n vStar B))
      centerLine (fun u => (1-ε)*a₀ u)
      (fun p => Real.exp (mixedDatum (Elem.uEps ε) (fun u => (1-ε)*a₀ u) XL p).2.1)
      (fun p => (mixedDatum (Elem.uEps ε) (fun u => (1-ε)*a₀ u) XL p).1)
      (fun p => (mixedDatum (Elem.uEps ε) (fun u => (1-ε)*a₀ u) XL p).2.2) ∧
    (∀ e : BackwardDevelopment 3 Λ
      (kM uIn (Elem.uEps ε) (bnc01CommonCoordinate n vStar B))
      (dataM uIn (Elem.uEps ε) (bnc01CommonCoordinate n vStar B))
      centerLine (fun u => (1-ε)*a₀ u)
      (fun p => Real.exp (mixedDatum (Elem.uEps ε) (fun u => (1-ε)*a₀ u) XL p).2.1)
      (fun p => (mixedDatum (Elem.uEps ε) (fun u => (1-ε)*a₀ u) XL p).1)
      (fun p => (mixedDatum (Elem.uEps ε) (fun u => (1-ε)*a₀ u) XL p).2.2),
      e.domain ⊆ d.domain ∧ EqOn d.lapse e.lapse e.domain ∧
        EqOn d.radius e.radius e.domain ∧ EqOn d.scalar e.scalar e.domain) ∧
    let H := bnc01CommonCoordinate n vStar
    let K := kM uIn (Elem.uEps ε) (H B)
    let S := bndRetainedOldV n uIn (Elem.uEps ε) B
    let J := Icc (B0.b0VGamma n uIn) B
    ∃ aN > 0, aN ≤ η ∧ ∀ P₄ : Set (ℝ × ℝ),
    (∃ M : ℝ,
      (∀ p ∈ d.domain \ mixedCollar uIn (Elem.uEps ε) (H B)
        (mixedCentreWidth Λ uIn (Elem.uEps ε) η (fun u => (1-ε)*a₀ u)/4) (aN/2),
        d.lapse p ≤ M) ∧
      (∀ p ∈ d.domain ∩ P₄, d.lapse p ≤ M)) →
    d.domain = K ∧
    IsDoubleNullSolution 3 Λ K d.lapse d.radius d.scalar ∧
    IsDoubleNullSolution 3 Λ S (paperChartLapse J H d.lapse)
      (paperChartField H d.radius) (paperChartField H d.scalar) ∧
    (∀ V ∈ Icc (B0.b0VGamma n (Elem.uEps ε)) B,
      let p := (Elem.uEps ε,V)
      paperChartField H d.radius p = (XL (H V)).1 ∧
      paperChartLapse J H d.lapse p = Real.exp ((XL (H V)).2.1)*derivWithin H J V ∧
      paperChartField H d.scalar p = (XL (H V)).2.2) ∧
    (∀ p ∈ K ∩ centerLine,
      d.radius p=0 ∧ d.lapse p=1 ∧ partialV K d.radius p=1/2 ∧
      hawkingMass Λ K d.lapse d.radius p=0 ∧ d.scalar p=(1-ε)*a₀ p.1) ∧
    (∀ u ∈ Icc uIn (Elem.uEps ε),
      let p := (u,B0.b0VGamma n u)
      paperChartField H d.radius p=0 ∧ paperChartField H d.scalar p=(1-ε)*a₀ u ∧
      hawkingMass Λ S (paperChartLapse J H d.lapse) (paperChartField H d.radius) p=0) ∧
    (∃ c₀ > 0, ∀ p ∈ K,
      c₀ ≤ partialV K d.radius p ∧ c₀*(p.2-p.1) ≤ d.radius p) ∧
    (∀ p ∈ S, 0 < partialV S (paperChartField H d.radius) p) ∧
    (∀ p ∈ S, B0.b0VGamma n p.1 < p.2 → 0 < paperChartField H d.radius p) ∧
    (∃ M : ℝ, ∀ p ∈ d.domain ∩ P₄, d.lapse p ≤ M) := by
  obtain ⟨d,hmax,hunion,_⟩ := Rm267.gtContM_of_data hΛ hdata
  have identify (e : BackwardDevelopment 3 Λ
      (kM uIn (Elem.uEps ε) (bnc01CommonCoordinate n vStar B))
      (dataM uIn (Elem.uEps ε) (bnc01CommonCoordinate n vStar B))
      centerLine (fun u => (1-ε)*a₀ u)
      (fun p => Real.exp (mixedDatum (Elem.uEps ε) (fun u => (1-ε)*a₀ u) XL p).2.1)
      (fun p => (mixedDatum (Elem.uEps ε) (fun u => (1-ε)*a₀ u) XL p).1)
      (fun p => (mixedDatum (Elem.uEps ε) (fun u => (1-ε)*a₀ u) XL p).2.2)) :
      e.domain ⊆ d.domain ∧ EqOn d.lapse e.lapse e.domain ∧
        EqOn d.radius e.radius e.domain ∧ EqOn d.scalar e.scalar e.domain := by
    have hsub : e.domain ⊆ d.domain := by
      rw [hunion]
      intro p hp
      exact ⟨e,hp⟩
    have heq := gtContU_mixed_overlap hΛ d e
    exact ⟨hsub,(fun p hp => heq.1 ⟨hsub hp,hp⟩),
      (fun p hp => heq.2.1 ⟨hsub hp,hp⟩),
      (fun p hp => heq.2.2 ⟨hsub hp,hp⟩)⟩
  exact ⟨d,hmax,hunion,identify,
    bndO1_sourceChart_of_inputs hn hΛ _hε hS hvStar hB hdata hcone d hmax⟩

end CriticalCollapse.BnChainA
