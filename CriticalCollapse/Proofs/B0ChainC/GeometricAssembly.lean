module

public import CriticalCollapse.Proofs.B0ChainB.DirectMaximality
public import CriticalCollapse.Proofs.B0ChainC.Main

@[expose] public section

set_option autoImplicit false

namespace CriticalCollapse.B0ChainC

open Set Filter Topology B0 B0x287 B0ChainB DoubleNull Elem Geom GtMisc
open scoped ContDiff

/-- Graph node B0-MAIN clause (1): a sealed
classical development determines a classical radial datum on the entire
closed finite cone. This includes the one-sided derivatives at both ends. -/
theorem development_radialDatum_contDiffOn {k : ℕ} {Λ rIn : ℝ}
    {datum : ℝ → ℝ} {D : Set (ℝ × ℝ)} {Ω2 r φ : ℝ × ℝ → ℝ}
    (hdev : IsDevelopment k Λ rIn datum D Ω2 r φ) :
    ContDiffOn ℝ k datum (Icc 0 rIn) := by
  obtain ⟨_,_,_,_,hcone,hsol,_,_,hdata⟩ := hdev
  have hc : MapsTo (fun rho : ℝ => ((0 : ℝ),2 * rho)) (Icc 0 rIn) D := by
    intro rho hrho
    exact hcone ⟨rfl,by linarith [hrho.1],by linarith [hrho.2]⟩
  have hreg := hsol.2.2.2.2.1.comp
    (contDiffOn_const.prodMk (contDiffOn_const.mul contDiffOn_id)) hc
  apply hreg.congr
  intro rho hrho
  have hh := (hdata (0,2 * rho)
    ⟨rfl,by linarith [hrho.1],by linarith [hrho.2]⟩).2
  simpa only [Function.comp_apply,id_eq,
    mul_div_cancel_left₀ _ (by norm_num : (2 : ℝ) ≠ 0)] using hh.symm

/-- Graph node B0-CLASS-a#a5-C3-on-all-D:
the entire sealed DEV conclusion gives C3/C4/C3 on the actual model domain,
including its centre, seam and outer edges. No gluing premise is added. -/
theorem b0ClassA5_fromDevelopment_of_inputs {n : ℕ} {Λ uIn V0 Vflat : ℝ}
    {Ω2 r φ : ℝ × ℝ → ℝ}
    (hB0DEV :
      let rIn := gaugeF uIn r Vflat / 2
      let D := gaugeD rIn (gaugeF uIn r 0)
      IsDevelopment 3 Λ rIn (initialScalar n uIn V0 r φ) D
        (gaugeLapse n uIn V0 Ω2 r) (gaugeRadius n uIn V0 r)
        (gaugeScalar n uIn V0 r φ)) :
    let D := gaugeD (gaugeF uIn r Vflat / 2) (gaugeF uIn r 0)
    ContDiffOn ℝ 3 (gaugeLapse n uIn V0 Ω2 r) D ∧
    ContDiffOn ℝ 4 (gaugeRadius n uIn V0 r) D ∧
    ContDiffOn ℝ 3 (gaugeScalar n uIn V0 r φ) D := by
  have hsol := hB0DEV.2.2.2.2.2.1
  exact ⟨hsol.2.2.1,hsol.2.2.2.1,hsol.2.2.2.2.1⟩

section

variable {n : ℕ} {Λ uIn V0 Vflat : ℝ} {Ω2 r φ : ℝ × ℝ → ℝ}
variable
    (hB0GAUGE :
    let F := gaugeF uIn r
    let f := gaugef n uIn r
    let Ψ := gaugePsi n uIn r
    let Vin := b0VGamma n uIn
    let vStar := F 0
    let rIn := F Vflat / 2
    let D := gaugeD rIn vStar
    (IsIncrDiffeoOn 4 F (Function.invFunOn F (Icc Vin V0)) (Icc Vin V0) (F '' Icc Vin V0) ∧ F Vin = 0) ∧
    ((∀ k : ℕ, 1 ≤ k →
      IsIncrDiffeoOn k f (Function.invFunOn f (Ico uIn 0)) (Ico uIn 0) (Ico 0 vStar)) ∧
      (∀ u ∈ Ico uIn 0, 1 ≤ derivWithin f (Ico uIn 0) u) ∧
      derivWithin f (Ico uIn 0) uIn = 1 ∧
      Tendsto f (𝓝[<] 0) (𝓝 vStar) ∧
      Tendsto (derivWithin f (Ico uIn 0)) (𝓝[<] 0) atTop) ∧
    (0 < vStar ∧ vStar < 2 * rIn ∧
      Ψ '' b0P n uIn Vflat = D ∧
      Ψ '' {p ∈ b0P n uIn Vflat | p.1 = uIn} = initialCone rIn ∧
      Ψ '' B0x287.gammaP n uIn = centerLine ∩ D ∧
      Tendsto (fun u => (f u, F (b0VGamma n u))) (𝓝[<] 0) (𝓝 (vStar, vStar)) ∧
      Ψ '' coneC0minus uIn = {p ∈ D | p.2 = vStar} ∧
      (fun V => (vStar, F V)) '' Icc 0 Vflat =
        {p : ℝ × ℝ | p.1 = vStar ∧ p.2 ∈ Icc vStar (2 * rIn)}) ∧
    (ContDiffOn ℝ 3 (gaugeLapse n uIn V0 Ω2 r) D ∧
      ContDiffOn ℝ 4 (gaugeRadius n uIn V0 r) D ∧
      ContDiffOn ℝ 3 (gaugeScalar n uIn V0 r φ) D ∧
      (∀ v ∈ Icc 0 (2 * rIn), gaugeRadius n uIn V0 r (0, v) = v / 2) ∧
      ∀ p ∈ D, 0 ≤ gaugeRadius n uIn V0 r p ∧
        (gaugeRadius n uIn V0 r p = 0 ↔ p ∈ centerLine)) )
    (hB0BLOWUP :
    let f := gaugef n uIn r
    let fi := Function.invFunOn f (Ico uIn 0)
    let vStar := gaugeF uIn r 0
    (∀ s ∈ Ico 0 vStar,
      gaugeScalar n uIn V0 r φ (s,s) = -b0c n * Real.log (-fi s)) ∧
    Tendsto (fun s => gaugeScalar n uIn V0 r φ (s,s)) (𝓝[<] vStar) atTop )

variable
    (hB0DEV :
      let rIn := gaugeF uIn r Vflat / 2
      let D := gaugeD rIn (gaugeF uIn r 0)
      IsDevelopment 3 Λ rIn (initialScalar n uIn V0 r φ) D
        (gaugeLapse n uIn V0 Ω2 r) (gaugeRadius n uIn V0 r)
        (gaugeScalar n uIn V0 r φ))
    (hB0NOTRAP :
      let D := gaugeD (gaugeF uIn r Vflat / 2) (gaugeF uIn r 0)
      ∀ p ∈ D, 0 < partialV D (gaugeRadius n uIn V0 r) p)

variable (hB0CLASSa2 :
    let I := Ico uIn 0
    let f := gaugef n uIn r
    let fi := Function.invFunOn f I
    let vStar := gaugeF uIn r 0
    let rm := fun p : ℝ × ℝ => r (toUV n (fi p.1,fi p.2))
    let φm := fun p : ℝ × ℝ => φ (toUV n (fi p.1,fi p.2))
    let Ωm := fun p : ℝ × ℝ => paperLapse n Ω2 (fi p.1,fi p.2) /
      (derivWithin f I (fi p.1) * derivWithin f I (fi p.2))
    (∀ k : ℕ, 1 ≤ k → IsIncrDiffeoOn k f fi I (Ico 0 vStar)) ∧
    (fun q : ℝ × ℝ => (f q.1,f q.2)) '' b0D uIn = modelPast vStar ∧
    EqOn (gaugeLapse n uIn V0 Ω2 r) Ωm (modelPast vStar) ∧
    EqOn (gaugeRadius n uIn V0 r) rm (modelPast vStar) ∧
    EqOn (gaugeScalar n uIn V0 r φ) φm (modelPast vStar) ∧
    ContDiffOn ℝ ∞ (gaugeLapse n uIn V0 Ω2 r) (modelPast vStar) ∧
    ContDiffOn ℝ ∞ (gaugeRadius n uIn V0 r) (modelPast vStar) ∧
    ContDiffOn ℝ ∞ (gaugeScalar n uIn V0 r φ) (modelPast vStar) ∧
    (∀ ρ ∈ Ico 0 (vStar / 2),
      initialScalar n uIn V0 r φ ρ = gaugeScalar n uIn V0 r φ (0,2 * ρ)) ∧
    ∀ ρ1 : ℝ, 0 ≤ ρ1 → ρ1 < vStar / 2 →
      ContDiffOn ℝ ∞ (initialScalar n uIn V0 r φ) (Icc 0 ρ1))

include hB0GAUGE hB0DEV hB0CLASSa2

/-- Graph node B0-CLASS-a#a4-centre-points-see-Cinf: the complete actual-field a2, GAUGE and DEV conclusions identify
the fields on every comparison centre past box by the GT-19 theorem.
All image, field identification, datum and diffeomorphism clauses are retained
in a2; no smoothness or field-agreement proof step is assumed separately. -/
theorem b0ClassA4_fromGeometricInputs_of_inputs :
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
  intro rIn vStar φd _ hdata D' Ω' r' φ' hdev s hpoint hs
  obtain ⟨_,_,_,_,_,hΩ,hr,hφ,_,_⟩ := hB0CLASSa2
  exact B0x287.b0ClassA4_fromDevelopments hB0DEV hdev hdata hpoint hs
    hB0GAUGE.2.2.1.2.1.le ⟨hΩ,hr,hφ⟩

/-- Graph node B0-CLASS-a: all five source
clauses follow from the full a1, actual-field a2, GAUGE and DEV conclusions.
The comparison-development clause and the whole-domain classical regularity
are derived internally, with no SOL, exterior-estimate or threshold premise. -/
theorem b0ClassA_fromGeometricInputs_of_inputs
    (hB0CLASSa1 :
      ContDiffOn ℝ ∞ (paperLapse n Ω2) (b0D uIn) ∧
      ContDiffOn ℝ ∞ (fun p => r (toUV n p)) (b0D uIn) ∧
      ContDiffOn ℝ ∞ (fun p => φ (toUV n p)) (b0D uIn)) :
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
  intro rIn vStar
  have hA4 := b0ClassA4_fromGeometricInputs_of_inputs hB0GAUGE hB0DEV hB0CLASSa2
  obtain ⟨hf,hImg,_,_,_,hΩ,hr,hφ,_,hdata⟩ := hB0CLASSa2
  exact B0x287.b0ClassA_of_inputs hB0CLASSa1 ⟨hf,hImg,hΩ,hr,hφ,hdata⟩
    hA4
    (b0ClassA5_fromDevelopment_of_inputs hB0DEV)

omit hB0CLASSa2

include hB0BLOWUP hB0NOTRAP


/-- Graph node B0-MAIN:
assemble all six source clauses from the complete GAUGE, DEV, BLOWUP and
NOTRAP conclusions for the same fields. The radial datum regularity,
maximality, uniqueness, boundary and whole-domain regularity are proved
internally. Every named predecessor retains its entire conclusion. -/
theorem b0Main_fromGeometricInputs_of_inputs :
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
  intro rIn vStar φ0 D Ωm rm φm
  obtain ⟨_,_,hCentre,hNe,hFirst,hDT,_,hCentral,_,_,hSingular,_,hSplit⟩ :=
    b0Bdry hB0GAUGE.2.2.1.1 hB0GAUGE.2.2.1.2.1 rfl
  exact ⟨⟨hB0DEV.1,development_radialDatum_contDiffOn hB0DEV⟩,
    B0ChainB.b0MaximalDevelopment_fromGauge_of_inputs hB0GAUGE hB0BLOWUP hB0DEV,
    B0ChainB.b0Allmax_fromGauge_of_inputs hB0GAUGE hB0BLOWUP hB0DEV,
    ⟨hDT,hB0NOTRAP,hCentral⟩,
    ⟨hNe,hCentre,hFirst,hSplit,hSingular⟩,
    b0ClassA5_fromDevelopment_of_inputs hB0DEV⟩

/-- Graph node B0-MAIN:
the same four entire geometric predecessors give the locally naked
predicate, including the full outgoing boundary segment to the outer edge. -/
theorem b0Main_locallyNaked_fromGeometricInputs_of_inputs :
    let rIn := gaugeF uIn r Vflat / 2
    let D := gaugeD rIn (gaugeF uIn r 0)
    IsLocallyNaked rIn D (gaugeRadius n uIn V0 r) := by
  intro rIn D
  have hmain := b0Main_fromGeometricInputs_of_inputs hB0GAUGE hB0BLOWUP hB0DEV hB0NOTRAP
  obtain ⟨_,hbd,hcentre,_,_,hne,_⟩ :=
    b0Bdry hB0GAUGE.2.2.1.1 hB0GAUGE.2.2.1.2.1 rfl
  change centerEndpoint D = _ at hcentre
  change closure D \ D = _ at hbd
  refine ⟨hne,?_,(gaugeF uIn r 0,gaugeF uIn r 0),?_,hB0GAUGE.2.2.1.2.1,?_⟩
  · rintro ⟨p,hp,hneg⟩
    exact (hmain.2.2.2.1.2.1 p hp).not_gt hneg
  · rw [hcentre]
    exact mem_singleton _
  · intro v hv
    rw [hbd]
    exact ⟨rfl,hv.1.le,hv.2⟩

end

end CriticalCollapse.B0ChainC
