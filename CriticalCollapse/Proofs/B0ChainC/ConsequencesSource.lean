module

public import CriticalCollapse.Proofs.B0ChainB.SourceExports
public import CriticalCollapse.Proofs.B0ChainC.Main
public import CriticalCollapse.Proofs.B0ChainC.Covering

@[expose] public section
set_option autoImplicit false
namespace CriticalCollapse.B0ChainC
open Set Filter Topology B0 B0x287 B0ChainB DoubleNull Elem Geom GtMisc
open scoped ContDiff

/-- Graph node B0-CLASS-a#a4-centre-points-see-Cinf (BRANCH-ZERO L.544-550): instantiate the complete selected source chain;
all source clauses and parameter-only cutoff order are retained. -/
theorem b0ClassA4_source (n : ℕ) (hn : 4 ≤ n) (Λ : ℝ) (hΛ : Λ < 0) :
    ∃ U Vstar : ℝ, 0 < U ∧ 0 < Vstar ∧
    ∀ uIn V0 : ℝ, |uIn| ≤ U → uIn < 0 → 0 < V0 → V0 ≤ Vstar →
    ∃ Ω2 r φ : ℝ × ℝ → ℝ,
      (IsDoubleNullSolution 3 Λ (b0P n uIn V0) Ω2 r φ ∧
      (∀ k : ℕ,
        ContDiffOn ℝ k (paperLapse n Ω2) (b0D uIn) ∧
        ContDiffOn ℝ k (fun p => r (toUV n p)) (b0D uIn) ∧
        ContDiffOn ℝ k (fun p => φ (toUV n p)) (b0D uIn)) ∧
      ∀ u ∈ Ico uIn 0,
        r (u,b0VGamma n u) = 0 ∧
        hawkingMass Λ (b0P n uIn V0) Ω2 r (u,b0VGamma n u) = 0 ∧
        φ (u,b0VGamma n u) = -b0c n * Real.log (-u) ∧
        partialV (b0P n uIn V0) r (u,b0VGamma n u) /
          (2*(n : ℝ)*|b0VGamma n u|^(2*(n : ℝ)-1)) = 1/2) ∧
      ∀ Vflat ∈ Ioc 0 V0,
    let rIn := gaugeF uIn r Vflat / 2
    let vStar := gaugeF uIn r 0
    ∀ (φd : ℝ → ℝ), ContDiffOn ℝ 3 φd (Icc 0 rIn) →
      EqOn φd (initialScalar n uIn V0 r φ) (Icc 0 (vStar / 2)) →
      ∀ (D' : Set (ℝ × ℝ)) (Ω' r' φ' : ℝ × ℝ → ℝ),
        IsDevelopment 3 Λ rIn φd D' Ω' r' φ' →
        ∀ s : ℝ, (s,s) ∈ D' → s < vStar →
          pastBox rIn (s,s) ⊆ D' ∧ pastBox rIn (s,s) ⊆ modelPast vStar ∧
          modelPast vStar ⊆ gaugeD rIn vStar ∧
          EqOn (fieldTuple Ω' r' φ')
            (fieldTuple (gaugeLapse n uIn V0 Ω2 r) (gaugeRadius n uIn V0 r)
              (gaugeScalar n uIn V0 r φ)) (pastBox rIn (s,s)) ∧
          ContDiffOn ℝ ∞ Ω' (pastBox rIn (s,s)) ∧
          ContDiffOn ℝ ∞ r' (pastBox rIn (s,s)) ∧
          ContDiffOn ℝ ∞ φ' (pastBox rIn (s,s)) := by
  obtain ⟨U,Vstar,hU,hVstar,hSource⟩ := b0Chain_source n hn Λ hΛ
  refine ⟨U,Vstar,hU,hVstar,?_⟩
  intro uIn V0 hu huIn hV0 hV
  obtain ⟨Ω2,r,φ,hSOL,hAll⟩ := hSource uIn V0 hu huIn hV0 hV
  refine ⟨Ω2,r,φ,hSOL,?_⟩
  have hExtpos := (hAll V0 ⟨hV0,le_rfl⟩).1
  intro Vflat hVflat
  exact b0ClassA4_of_inputs hn hΛ huIn hVflat hSOL hExtpos

/-- Graph node B0-CLASS-a#a5-C3-on-all-D (BRANCH-ZERO L.551-552): instantiate the complete selected source chain;
all source clauses and parameter-only cutoff order are retained. -/
theorem b0ClassA5_source (n : ℕ) (hn : 4 ≤ n) (Λ : ℝ) (hΛ : Λ < 0) :
    ∃ U Vstar : ℝ, 0 < U ∧ 0 < Vstar ∧
    ∀ uIn V0 : ℝ, |uIn| ≤ U → uIn < 0 → 0 < V0 → V0 ≤ Vstar →
    ∃ Ω2 r φ : ℝ × ℝ → ℝ,
      (IsDoubleNullSolution 3 Λ (b0P n uIn V0) Ω2 r φ ∧
      (∀ k : ℕ,
        ContDiffOn ℝ k (paperLapse n Ω2) (b0D uIn) ∧
        ContDiffOn ℝ k (fun p => r (toUV n p)) (b0D uIn) ∧
        ContDiffOn ℝ k (fun p => φ (toUV n p)) (b0D uIn)) ∧
      ∀ u ∈ Ico uIn 0,
        r (u,b0VGamma n u) = 0 ∧
        hawkingMass Λ (b0P n uIn V0) Ω2 r (u,b0VGamma n u) = 0 ∧
        φ (u,b0VGamma n u) = -b0c n * Real.log (-u) ∧
        partialV (b0P n uIn V0) r (u,b0VGamma n u) /
          (2*(n : ℝ)*|b0VGamma n u|^(2*(n : ℝ)-1)) = 1/2) ∧
      ∀ Vflat ∈ Ioc 0 V0,
    let D := gaugeD (gaugeF uIn r Vflat / 2) (gaugeF uIn r 0)
    ContDiffOn ℝ 3 (gaugeLapse n uIn V0 Ω2 r) D ∧
    ContDiffOn ℝ 4 (gaugeRadius n uIn V0 r) D ∧
    ContDiffOn ℝ 3 (gaugeScalar n uIn V0 r φ) D := by
  obtain ⟨U,Vstar,hU,hVstar,hSource⟩ := b0Chain_source n hn Λ hΛ
  refine ⟨U,Vstar,hU,hVstar,?_⟩
  intro uIn V0 hu huIn hV0 hV
  obtain ⟨Ω2,r,φ,hSOL,hAll⟩ := hSource uIn V0 hu huIn hV0 hV
  refine ⟨Ω2,r,φ,hSOL,?_⟩
  have hExtpos := (hAll V0 ⟨hV0,le_rfl⟩).1
  intro Vflat hVflat
  exact b0ClassA5_of_inputs hn hΛ huIn hVflat hSOL hExtpos

/-- Graph node B0-CLASS-a (BRANCH-ZERO L.522-552): instantiate the complete selected source chain;
all source clauses and parameter-only cutoff order are retained. -/
theorem b0ClassA_source (n : ℕ) (hn : 4 ≤ n) (Λ : ℝ) (hΛ : Λ < 0) :
    ∃ U Vstar : ℝ, 0 < U ∧ 0 < Vstar ∧
    ∀ uIn V0 : ℝ, |uIn| ≤ U → uIn < 0 → 0 < V0 → V0 ≤ Vstar →
    ∃ Ω2 r φ : ℝ × ℝ → ℝ,
      (IsDoubleNullSolution 3 Λ (b0P n uIn V0) Ω2 r φ ∧
      (∀ k : ℕ,
        ContDiffOn ℝ k (paperLapse n Ω2) (b0D uIn) ∧
        ContDiffOn ℝ k (fun p => r (toUV n p)) (b0D uIn) ∧
        ContDiffOn ℝ k (fun p => φ (toUV n p)) (b0D uIn)) ∧
      ∀ u ∈ Ico uIn 0,
        r (u,b0VGamma n u) = 0 ∧
        hawkingMass Λ (b0P n uIn V0) Ω2 r (u,b0VGamma n u) = 0 ∧
        φ (u,b0VGamma n u) = -b0c n * Real.log (-u) ∧
        partialV (b0P n uIn V0) r (u,b0VGamma n u) /
          (2*(n : ℝ)*|b0VGamma n u|^(2*(n : ℝ)-1)) = 1/2) ∧
      ∀ Vflat ∈ Ioc 0 V0,
    let rIn := gaugeF uIn r Vflat / 2
    let vStar := gaugeF uIn r 0
    (ContDiffOn ℝ ∞ (paperLapse n Ω2) (b0D uIn) ∧
      ContDiffOn ℝ ∞ (fun p => r (toUV n p)) (b0D uIn) ∧
      ContDiffOn ℝ ∞ (fun p => φ (toUV n p)) (b0D uIn)) ∧
    (ContDiffOn ℝ ∞ (gaugeLapse n uIn V0 Ω2 r) (modelPast vStar) ∧
      ContDiffOn ℝ ∞ (gaugeRadius n uIn V0 r) (modelPast vStar) ∧
      ContDiffOn ℝ ∞ (gaugeScalar n uIn V0 r φ) (modelPast vStar)) ∧
    (∀ ρ1 : ℝ, 0 ≤ ρ1 → ρ1 < vStar / 2 →
      ContDiffOn ℝ ∞ (initialScalar n uIn V0 r φ) (Icc 0 ρ1)) ∧
    (∀ (φd : ℝ → ℝ), ContDiffOn ℝ 3 φd (Icc 0 rIn) →
      EqOn φd (initialScalar n uIn V0 r φ) (Icc 0 (vStar / 2)) →
      ∀ (D' : Set (ℝ × ℝ)) (Ω' r' φ' : ℝ × ℝ → ℝ),
        IsDevelopment 3 Λ rIn φd D' Ω' r' φ' →
        ∀ s : ℝ, (s,s) ∈ D' → s < vStar →
          pastBox rIn (s,s) ⊆ D' ∧ pastBox rIn (s,s) ⊆ modelPast vStar ∧
          modelPast vStar ⊆ gaugeD rIn vStar ∧
          EqOn (fieldTuple Ω' r' φ')
            (fieldTuple (gaugeLapse n uIn V0 Ω2 r) (gaugeRadius n uIn V0 r)
              (gaugeScalar n uIn V0 r φ)) (pastBox rIn (s,s)) ∧
          ContDiffOn ℝ ∞ Ω' (pastBox rIn (s,s)) ∧
          ContDiffOn ℝ ∞ r' (pastBox rIn (s,s)) ∧
          ContDiffOn ℝ ∞ φ' (pastBox rIn (s,s))) ∧
    (ContDiffOn ℝ 3 (gaugeLapse n uIn V0 Ω2 r) (gaugeD rIn vStar) ∧
      ContDiffOn ℝ 4 (gaugeRadius n uIn V0 r) (gaugeD rIn vStar) ∧
      ContDiffOn ℝ 3 (gaugeScalar n uIn V0 r φ) (gaugeD rIn vStar)) := by
  obtain ⟨U,Vstar,hU,hVstar,hSource⟩ := b0Chain_source n hn Λ hΛ
  refine ⟨U,Vstar,hU,hVstar,?_⟩
  intro uIn V0 hu huIn hV0 hV
  obtain ⟨Ω2,r,φ,hSOL,hAll⟩ := hSource uIn V0 hu huIn hV0 hV
  refine ⟨Ω2,r,φ,hSOL,?_⟩
  have hExtpos := (hAll V0 ⟨hV0,le_rfl⟩).1
  intro Vflat hVflat
  exact b0ClassA_of_inputs hn hΛ huIn hVflat hSOL hExtpos

/-- Graph node B0-NOTRAP (BRANCH-ZERO L.573-575): instantiate the complete selected source chain;
all source clauses and parameter-only cutoff order are retained. -/
theorem b0Notrap_source (n : ℕ) (hn : 4 ≤ n) (Λ : ℝ) (hΛ : Λ < 0) :
    ∃ U Vstar : ℝ, 0 < U ∧ 0 < Vstar ∧
    ∀ uIn V0 : ℝ, |uIn| ≤ U → uIn < 0 → 0 < V0 → V0 ≤ Vstar →
    ∃ Ω2 r φ : ℝ × ℝ → ℝ,
      (IsDoubleNullSolution 3 Λ (b0P n uIn V0) Ω2 r φ ∧
      (∀ k : ℕ,
        ContDiffOn ℝ k (paperLapse n Ω2) (b0D uIn) ∧
        ContDiffOn ℝ k (fun p => r (toUV n p)) (b0D uIn) ∧
        ContDiffOn ℝ k (fun p => φ (toUV n p)) (b0D uIn)) ∧
      ∀ u ∈ Ico uIn 0,
        r (u,b0VGamma n u) = 0 ∧
        hawkingMass Λ (b0P n uIn V0) Ω2 r (u,b0VGamma n u) = 0 ∧
        φ (u,b0VGamma n u) = -b0c n * Real.log (-u) ∧
        partialV (b0P n uIn V0) r (u,b0VGamma n u) /
          (2*(n : ℝ)*|b0VGamma n u|^(2*(n : ℝ)-1)) = 1/2) ∧
      ∀ Vflat ∈ Ioc 0 V0,
    let D := gaugeD (gaugeF uIn r Vflat / 2) (gaugeF uIn r 0)
    ∀ p ∈ D, 0 < partialV D (gaugeRadius n uIn V0 r) p := by
  obtain ⟨U,Vstar,hU,hVstar,hSource⟩ := b0Chain_source n hn Λ hΛ
  refine ⟨U,Vstar,hU,hVstar,?_⟩
  intro uIn V0 hu huIn hV0 hV
  obtain ⟨Ω2,r,φ,hSOL,hAll⟩ := hSource uIn V0 hu huIn hV0 hV
  refine ⟨Ω2,r,φ,hSOL,?_⟩
  have hExtpos := (hAll V0 ⟨hV0,le_rfl⟩).1
  intro Vflat hVflat
  exact b0Notrap_of_inputs hn hΛ huIn hVflat hSOL hExtpos

/-- Graph node B0-NOTRAP (BRANCH-ZERO L.573-575): instantiate the complete selected source chain;
all source clauses and parameter-only cutoff order are retained. -/
theorem b0Notrap_noTrappedCircle_source (n : ℕ) (hn : 4 ≤ n) (Λ : ℝ) (hΛ : Λ < 0) :
    ∃ U Vstar : ℝ, 0 < U ∧ 0 < Vstar ∧
    ∀ uIn V0 : ℝ, |uIn| ≤ U → uIn < 0 → 0 < V0 → V0 ≤ Vstar →
    ∃ Ω2 r φ : ℝ × ℝ → ℝ,
      (IsDoubleNullSolution 3 Λ (b0P n uIn V0) Ω2 r φ ∧
      (∀ k : ℕ,
        ContDiffOn ℝ k (paperLapse n Ω2) (b0D uIn) ∧
        ContDiffOn ℝ k (fun p => r (toUV n p)) (b0D uIn) ∧
        ContDiffOn ℝ k (fun p => φ (toUV n p)) (b0D uIn)) ∧
      ∀ u ∈ Ico uIn 0,
        r (u,b0VGamma n u) = 0 ∧
        hawkingMass Λ (b0P n uIn V0) Ω2 r (u,b0VGamma n u) = 0 ∧
        φ (u,b0VGamma n u) = -b0c n * Real.log (-u) ∧
        partialV (b0P n uIn V0) r (u,b0VGamma n u) /
          (2*(n : ℝ)*|b0VGamma n u|^(2*(n : ℝ)-1)) = 1/2) ∧
      ∀ Vflat ∈ Ioc 0 V0,
    let D := gaugeD (gaugeF uIn r Vflat / 2) (gaugeF uIn r 0)
    ¬ HasTrappedCircle D (gaugeRadius n uIn V0 r) := by
  obtain ⟨U,Vstar,hU,hVstar,hSource⟩ := b0Chain_source n hn Λ hΛ
  refine ⟨U,Vstar,hU,hVstar,?_⟩
  intro uIn V0 hu huIn hV0 hV
  obtain ⟨Ω2,r,φ,hSOL,hAll⟩ := hSource uIn V0 hu huIn hV0 hV
  refine ⟨Ω2,r,φ,hSOL,?_⟩
  have hExtpos := (hAll V0 ⟨hV0,le_rfl⟩).1
  intro Vflat hVflat
  exact b0Notrap_noTrappedCircle_of_inputs hn hΛ huIn hVflat hSOL hExtpos

/-- Graph node B0-MAIN (BRANCH-ZERO L.32-58): instantiate the complete selected source chain;
all source clauses and parameter-only cutoff order are retained. -/
theorem b0Main_allCutoffs_source (n : ℕ) (hn : 4 ≤ n) (Λ : ℝ) (hΛ : Λ < 0) :
    ∃ U Vstar : ℝ, 0 < U ∧ 0 < Vstar ∧
    ∀ uIn V0 : ℝ, |uIn| ≤ U → uIn < 0 → 0 < V0 → V0 ≤ Vstar →
    ∃ Ω2 r φ : ℝ × ℝ → ℝ,
      (IsDoubleNullSolution 3 Λ (b0P n uIn V0) Ω2 r φ ∧
      (∀ k : ℕ,
        ContDiffOn ℝ k (paperLapse n Ω2) (b0D uIn) ∧
        ContDiffOn ℝ k (fun p => r (toUV n p)) (b0D uIn) ∧
        ContDiffOn ℝ k (fun p => φ (toUV n p)) (b0D uIn)) ∧
      ∀ u ∈ Ico uIn 0,
        r (u,b0VGamma n u) = 0 ∧
        hawkingMass Λ (b0P n uIn V0) Ω2 r (u,b0VGamma n u) = 0 ∧
        φ (u,b0VGamma n u) = -b0c n * Real.log (-u) ∧
        partialV (b0P n uIn V0) r (u,b0VGamma n u) /
          (2*(n : ℝ)*|b0VGamma n u|^(2*(n : ℝ)-1)) = 1/2) ∧
    ∀ Vflat ∈ Ioc 0 V0,
    let rIn := gaugeF uIn r Vflat / 2
    let vStar := gaugeF uIn r 0
    let φ0 := initialScalar n uIn V0 r φ
    let D := gaugeD rIn vStar
    let Ωm := gaugeLapse n uIn V0 Ω2 r
    let rm := gaugeRadius n uIn V0 r
    let φm := gaugeScalar n uIn V0 r φ
    (0 < rIn ∧ ContDiffOn ℝ 3 φ0 (Icc 0 rIn)) ∧
    IsMaximalDevelopment 3 Λ rIn φ0 D Ωm rm φm ∧
    (∀ (D' : Set (ℝ × ℝ)) (Ω' r' φ' : ℝ × ℝ → ℝ),
      IsMaximalDevelopment 3 Λ rIn φ0 D' Ω' r' φ' →
      D' = D ∧ EqOn Ω' Ωm D ∧ EqOn r' rm D ∧ EqOn φ' φm D) ∧
    (D ≠ domainOfDependence rIn ∧ (∀ p ∈ D, 0 < partialV D rm p) ∧
      (centralSingularBoundary D).Nonempty) ∧
    ((vStar,vStar) ≠ (2 * rIn,2 * rIn) ∧
      centerEndpoint D = {(vStar,vStar)} ∧
      Geom.IsFirstSingularPoint rIn D (vStar,vStar) ∧
      closure D \ D = {(vStar,vStar)} ∪ centralSingularBoundary D ∧
      singularBoundary rIn D = ∅) ∧
    (ContDiffOn ℝ 3 Ωm D ∧ ContDiffOn ℝ 4 rm D ∧ ContDiffOn ℝ 3 φm D) := by
  obtain ⟨U,Vstar,hU,hVstar,hSource⟩ := b0Chain_source n hn Λ hΛ
  refine ⟨U,Vstar,hU,hVstar,?_⟩
  intro uIn V0 hu huIn hV0 hV
  obtain ⟨Ω2,r,φ,hSOL,hAll⟩ := hSource uIn V0 hu huIn hV0 hV
  refine ⟨Ω2,r,φ,hSOL,?_⟩
  have hExtpos := (hAll V0 ⟨hV0,le_rfl⟩).1
  exact b0Main_allCutoffs_of_inputs hn hΛ huIn hSOL hExtpos

/-- Graph node B0-MAIN (BRANCH-ZERO L.32-58): instantiate the complete selected source chain;
all source clauses and parameter-only cutoff order are retained. -/
theorem b0Main_locallyNaked_source (n : ℕ) (hn : 4 ≤ n) (Λ : ℝ) (hΛ : Λ < 0) :
    ∃ U Vstar : ℝ, 0 < U ∧ 0 < Vstar ∧
    ∀ uIn V0 : ℝ, |uIn| ≤ U → uIn < 0 → 0 < V0 → V0 ≤ Vstar →
    ∃ Ω2 r φ : ℝ × ℝ → ℝ,
      (IsDoubleNullSolution 3 Λ (b0P n uIn V0) Ω2 r φ ∧
      (∀ k : ℕ,
        ContDiffOn ℝ k (paperLapse n Ω2) (b0D uIn) ∧
        ContDiffOn ℝ k (fun p => r (toUV n p)) (b0D uIn) ∧
        ContDiffOn ℝ k (fun p => φ (toUV n p)) (b0D uIn)) ∧
      ∀ u ∈ Ico uIn 0,
        r (u,b0VGamma n u) = 0 ∧
        hawkingMass Λ (b0P n uIn V0) Ω2 r (u,b0VGamma n u) = 0 ∧
        φ (u,b0VGamma n u) = -b0c n * Real.log (-u) ∧
        partialV (b0P n uIn V0) r (u,b0VGamma n u) /
          (2*(n : ℝ)*|b0VGamma n u|^(2*(n : ℝ)-1)) = 1/2) ∧
      ∀ Vflat ∈ Ioc 0 V0,
    let rIn := gaugeF uIn r Vflat / 2
    let D := gaugeD rIn (gaugeF uIn r 0)
    IsLocallyNaked rIn D (gaugeRadius n uIn V0 r) := by
  obtain ⟨U,Vstar,hU,hVstar,hSource⟩ := b0Chain_source n hn Λ hΛ
  refine ⟨U,Vstar,hU,hVstar,?_⟩
  intro uIn V0 hu huIn hV0 hV
  obtain ⟨Ω2,r,φ,hSOL,hAll⟩ := hSource uIn V0 hu huIn hV0 hV
  refine ⟨Ω2,r,φ,hSOL,?_⟩
  have hExtpos := (hAll V0 ⟨hV0,le_rfl⟩).1
  intro Vflat hVflat
  exact b0Main_locallyNaked_of_inputs hn hΛ huIn hVflat hSOL hExtpos

/-- Graph node COV-BG-CONT (COVERING L.51-53): instantiate the complete selected source chain;
all source clauses and parameter-only cutoff order are retained. -/
theorem covBgCont_source (n : ℕ) (hn : 4 ≤ n) (Λ : ℝ) (hΛ : Λ < 0) :
    ∃ U Vstar : ℝ, 0 < U ∧ 0 < Vstar ∧
    ∀ uIn V0 : ℝ, |uIn| ≤ U → uIn < 0 → 0 < V0 → V0 ≤ Vstar →
    ∃ Ω2 r φ : ℝ × ℝ → ℝ,
      (IsDoubleNullSolution 3 Λ (b0P n uIn V0) Ω2 r φ ∧
      (∀ k : ℕ,
        ContDiffOn ℝ k (paperLapse n Ω2) (b0D uIn) ∧
        ContDiffOn ℝ k (fun p => r (toUV n p)) (b0D uIn) ∧
        ContDiffOn ℝ k (fun p => φ (toUV n p)) (b0D uIn)) ∧
      ∀ u ∈ Ico uIn 0,
        r (u,b0VGamma n u) = 0 ∧
        hawkingMass Λ (b0P n uIn V0) Ω2 r (u,b0VGamma n u) = 0 ∧
        φ (u,b0VGamma n u) = -b0c n * Real.log (-u) ∧
        partialV (b0P n uIn V0) r (u,b0VGamma n u) /
          (2*(n : ℝ)*|b0VGamma n u|^(2*(n : ℝ)-1)) = 1/2) ∧
      ∀ Vflat ∈ Ioo 0 V0,
    ContDiffOn ℝ 4 (fun u => r (u,Vflat)) (Ico uIn 0) := by
  obtain ⟨U,Vstar,hU,hVstar,hSource⟩ := b0Chain_source n hn Λ hΛ
  refine ⟨U,Vstar,hU,hVstar,?_⟩
  intro uIn V0 hu huIn hV0 hV
  obtain ⟨Ω2,r,φ,hSOL,hAll⟩ := hSource uIn V0 hu huIn hV0 hV
  refine ⟨Ω2,r,φ,hSOL,?_⟩
  have hExtpos := (hAll V0 ⟨hV0,le_rfl⟩).1
  intro Vflat hVflat
  exact covBgCont_of_inputs hVflat hSOL

/-- Graph node COV-BG-POS (COVERING L.55-57): instantiate the complete selected source chain;
all source clauses and parameter-only cutoff order are retained. -/
theorem covBgPos_source (n : ℕ) (hn : 4 ≤ n) (Λ : ℝ) (hΛ : Λ < 0) :
    ∃ U Vstar : ℝ, 0 < U ∧ 0 < Vstar ∧
    ∀ uIn V0 : ℝ, |uIn| ≤ U → uIn < 0 → 0 < V0 → V0 ≤ Vstar →
    ∃ Ω2 r φ : ℝ × ℝ → ℝ,
      (IsDoubleNullSolution 3 Λ (b0P n uIn V0) Ω2 r φ ∧
      (∀ k : ℕ,
        ContDiffOn ℝ k (paperLapse n Ω2) (b0D uIn) ∧
        ContDiffOn ℝ k (fun p => r (toUV n p)) (b0D uIn) ∧
        ContDiffOn ℝ k (fun p => φ (toUV n p)) (b0D uIn)) ∧
      ∀ u ∈ Ico uIn 0,
        r (u,b0VGamma n u) = 0 ∧
        hawkingMass Λ (b0P n uIn V0) Ω2 r (u,b0VGamma n u) = 0 ∧
        φ (u,b0VGamma n u) = -b0c n * Real.log (-u) ∧
        partialV (b0P n uIn V0) r (u,b0VGamma n u) /
          (2*(n : ℝ)*|b0VGamma n u|^(2*(n : ℝ)-1)) = 1/2) ∧
      ∀ Vflat ∈ Ioo 0 V0,
    ∀ u ∈ Ico uIn 0, 0 < r (u,Vflat) := by
  obtain ⟨U,Vstar,hU,hVstar,hSource⟩ := b0Chain_source n hn Λ hΛ
  refine ⟨U,Vstar,hU,hVstar,?_⟩
  intro uIn V0 hu huIn hV0 hV
  obtain ⟨Ω2,r,φ,hSOL,hAll⟩ := hSource uIn V0 hu huIn hV0 hV
  refine ⟨Ω2,r,φ,hSOL,?_⟩
  have hExtpos := (hAll V0 ⟨hV0,le_rfl⟩).1
  intro Vflat hVflat
  exact covBgPos_of_inputs hVflat (hAll V0 ⟨hV0,le_rfl⟩).2.1

/-- Graph node COV-R0 (COVERING L.77): instantiate the complete selected source chain;
all source clauses and parameter-only cutoff order are retained. -/
theorem covR0_source (n : ℕ) (hn : 4 ≤ n) (Λ : ℝ) (hΛ : Λ < 0) :
    ∃ U Vstar : ℝ, 0 < U ∧ 0 < Vstar ∧
    ∀ uIn V0 : ℝ, |uIn| ≤ U → uIn < 0 → 0 < V0 → V0 ≤ Vstar →
    ∃ Ω2 r φ : ℝ × ℝ → ℝ,
      (IsDoubleNullSolution 3 Λ (b0P n uIn V0) Ω2 r φ ∧
      (∀ k : ℕ,
        ContDiffOn ℝ k (paperLapse n Ω2) (b0D uIn) ∧
        ContDiffOn ℝ k (fun p => r (toUV n p)) (b0D uIn) ∧
        ContDiffOn ℝ k (fun p => φ (toUV n p)) (b0D uIn)) ∧
      ∀ u ∈ Ico uIn 0,
        r (u,b0VGamma n u) = 0 ∧
        hawkingMass Λ (b0P n uIn V0) Ω2 r (u,b0VGamma n u) = 0 ∧
        φ (u,b0VGamma n u) = -b0c n * Real.log (-u) ∧
        partialV (b0P n uIn V0) r (u,b0VGamma n u) /
          (2*(n : ℝ)*|b0VGamma n u|^(2*(n : ℝ)-1)) = 1/2) ∧
      ∀ Vflat ∈ Ioo 0 V0,
    0 < r (uIn,Vflat) := by
  obtain ⟨U,Vstar,hU,hVstar,hSource⟩ := b0Chain_source n hn Λ hΛ
  refine ⟨U,Vstar,hU,hVstar,?_⟩
  intro uIn V0 hu huIn hV0 hV
  obtain ⟨Ω2,r,φ,hSOL,hAll⟩ := hSource uIn V0 hu huIn hV0 hV
  refine ⟨Ω2,r,φ,hSOL,?_⟩
  have hExtpos := (hAll V0 ⟨hV0,le_rfl⟩).1
  intro Vflat hVflat
  exact covR0_of_inputs huIn (covBgPos_of_inputs hVflat (hAll V0 ⟨hV0,le_rfl⟩).2.1)

end CriticalCollapse.B0ChainC
