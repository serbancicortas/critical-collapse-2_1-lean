module

public import CriticalCollapse.Proofs.B0ChainB.Regularity

@[expose] public section

namespace CriticalCollapse.B0ChainB

open Set Filter Topology B0 B0x287 DoubleNull Elem
open scoped ContDiff

section

variable {n : ℕ} {uIn V0 : ℝ} {Ω2 r φ : ℝ × ℝ → ℝ}
variable (hn : 4 ≤ n) (huIn : uIn < 0) (hV0 : 0 < V0)
variable
    (hB0CLASSa1 :
      ContDiffOn ℝ ∞ (paperLapse n Ω2) (b0D uIn) ∧
      ContDiffOn ℝ ∞ (fun p => r (toUV n p)) (b0D uIn) ∧
      ContDiffOn ℝ ∞ (fun p => φ (toUV n p)) (b0D uIn))
    (hB0GAUGEFf :
        let F := gaugeF uIn r
        let f := gaugef n uIn r
        let Vin := b0VGamma n uIn
        ContDiffOn ℝ 4 F (Icc Vin V0) ∧
        (∀ V ∈ Icc Vin V0,
          derivWithin F (Icc Vin V0) V = 2 * partialV (b0P n uIn V0) r (uIn, V) ∧
            0 < derivWithin F (Icc Vin V0) V) ∧
        F Vin = 0 ∧
        (∀ k : ℕ, ContDiffOn ℝ k f (Ico uIn 0)) ∧
        (∀ u ∈ Ico uIn 0, 1 ≤ derivWithin f (Ico uIn 0) u) ∧
        derivWithin f (Ico uIn 0) uIn = 1 ∧
        Tendsto f (𝓝[<] 0) (𝓝 (F 0)) ∧
        Tendsto (derivWithin f (Ico uIn 0)) (𝓝[<] 0) atTop)

include hn huIn hV0 hB0CLASSa1 hB0GAUGEFf

/-- Graph node B0-CLASS-a#a2-gauge-change:
the complete a1 and F/f predecessor conclusions imply the smooth paper-chart
transport and the actual initial scalar datum. Every clause of each predecessor
is retained; only projections needed in the proof are used. -/
theorem b0ClassA2_fromGauge_of_inputs :
    let I := Ico uIn 0
    let f := fun s => 2 * r (toUV n (uIn,s))
    let fi := Function.invFunOn f I
    let vStar := gaugeF uIn r 0
    let rm := fun p : ℝ × ℝ => r (toUV n (fi p.1,fi p.2))
    let φm := fun p : ℝ × ℝ => φ (toUV n (fi p.1,fi p.2))
    let Ωm := fun p : ℝ × ℝ => paperLapse n Ω2 (fi p.1,fi p.2) /
      (derivWithin f I (fi p.1) * derivWithin f I (fi p.2))
    (∀ k : ℕ, 1 ≤ k → IsIncrDiffeoOn k f fi I (Ico 0 vStar)) ∧
    (fun q : ℝ × ℝ => (f q.1,f q.2)) '' b0D uIn = modelPast vStar ∧
    ContDiffOn ℝ ∞ Ωm (modelPast vStar) ∧
    ContDiffOn ℝ ∞ rm (modelPast vStar) ∧
    ContDiffOn ℝ ∞ φm (modelPast vStar) ∧
    (∀ ρ ∈ Ico 0 (vStar / 2), initialScalar n uIn V0 r φ ρ = φm (0,2 * ρ)) ∧
    ∀ ρ1 : ℝ, 0 ≤ ρ1 → ρ1 < vStar / 2 →
      ContDiffOn ℝ ∞ (initialScalar n uIn V0 r φ) (Icc 0 ρ1) := by
  intro I f fi vStar rm φm Ωm
  have hFF := hB0GAUGEFf
  have hA1 := hB0CLASSa1
  obtain ⟨hf,hImg,hΩ,hr,hφ,hdata⟩ := B0x287.b0ClassA2_fromEndpoint huIn hA1
    hFF.2.2.2.2.1 hFF.2.2.1 hFF.2.2.2.2.2.2.1
  have hFD := (gaugeDiffeos_of_inputs huIn (show V0 ∈ Ioc 0 V0 from ⟨hV0,le_rfl⟩) hFF).1
  have hfi0 : fi 0 = uIn := by
    have hh := (hf 1 le_rfl).leftInvOn (show uIn ∈ I from ⟨le_rfl,huIn⟩)
    have hz : f uIn = 0 := hFF.2.2.1
    change fi (f uIn) = uIn at hh
    rwa [hz] at hh
  have hEq : ∀ ρ ∈ Ico 0 (vStar / 2), initialScalar n uIn V0 r φ ρ = φm (0,2 * ρ) := by
    intro ρ hρ
    have hs : 2 * ρ ∈ Ico 0 vStar := ⟨by linarith [hρ.1],by linarith [hρ.2]⟩
    have hu := (hf 1 le_rfl).mapsTo_inv hs
    have hΓ : b0VGamma n (fi (2 * ρ)) ∈ Icc (b0VGamma n uIn) V0 :=
      ⟨(b0Vchart_le_iff (by omega) huIn hu.2).2 hu.1,
        (b0Vchart_neg (n := n) hu.2).le.trans hV0.le⟩
    have hfg : gaugeF uIn r (b0VGamma n (fi (2 * ρ))) = 2 * ρ :=
      (hf 1 le_rfl).rightInvOn hs
    have hFi : Function.invFunOn (gaugeF uIn r) (Icc (b0VGamma n uIn) V0) (2 * ρ) =
        b0VGamma n (fi (2 * ρ)) :=
      (congrArg (Function.invFunOn (gaugeF uIn r) (Icc (b0VGamma n uIn) V0)) hfg).symm.trans
        (hFD.leftInvOn hΓ)
    change φ (uIn,Function.invFunOn (gaugeF uIn r) (Icc (b0VGamma n uIn) V0) (2 * ρ)) =
      φ (toUV n (fi 0,fi (2 * ρ)))
    rw [hfi0,hFi]
    rfl
  refine ⟨hf,hImg,hΩ,hr,hφ,hEq,?_⟩
  intro ρ1 hρ1 hρstar
  exact (hdata ρ1 hρ1 hρstar).congr
    (fun ρ hρ => hEq ρ ⟨hρ.1,hρ.2.trans_lt hρstar⟩)


/-- Graph node B0-CLASS-a#a2-gauge-change:
from the complete a1 and F/f conclusions, identify all three transported fields
with the fields used by DEV and ALLMAX and prove their smoothness on the entire
past of the centre, including the closed centre and initial-cone edges. -/
theorem b0ClassA2_actualFields_fromGauge_of_inputs :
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
      ContDiffOn ℝ ∞ (initialScalar n uIn V0 r φ) (Icc 0 ρ1) := by
  intro I f fi vStar rm φm Ωm
  have hFF := hB0GAUGEFf
  obtain ⟨hf, hImg, hΩ, hr, hφ, hdata, hdataSmooth⟩ :=
    b0ClassA2_fromGauge_of_inputs hn huIn hV0 hB0CLASSa1 hB0GAUGEFf
  have hF := (gaugeDiffeos_of_inputs huIn
    (show V0 ∈ Ioc 0 V0 from ⟨hV0,le_rfl⟩) hFF).1
  let J := Icc (b0VGamma n uIn) V0
  have hγ : MapsTo (b0VGamma n) I J := by
    intro u hu
    exact ⟨(b0Vchart_le_iff (by omega) huIn hu.2).2 hu.1,
      (b0Vchart_neg (n := n) hu.2).le.trans hV0.le⟩
  have hInverse : ∀ v ∈ Ico 0 vStar,
      Function.invFunOn (gaugeF uIn r) J v = b0VGamma n (fi v) := by
    intro v hv
    have hui : fi v ∈ I := (hf 1 le_rfl).mapsTo_inv hv
    have hfg : gaugeF uIn r (b0VGamma n (fi v)) = v :=
      (hf 1 le_rfl).rightInvOn hv
    exact (congrArg (Function.invFunOn (gaugeF uIn r) J) hfg).symm.trans
      (hF.leftInvOn (hγ hui))
  have hJac : ∀ u ∈ I,
      derivWithin (gaugeF uIn r) J (b0VGamma n u) =
        (2 * (n : ℝ) * |b0VGamma n u| ^ (2 * (n : ℝ) - 1)) *
          derivWithin f I u := by
    intro u hu
    have hchart := CovRootA.centreChartJacobian hn hu.2
    have hcomp := (hF.hasDerivWithinAt (by norm_num) (hγ hu)).comp u
      hchart.2.1.hasDerivWithinAt hγ
    have hd : derivWithin f I u =
        derivWithin (gaugeF uIn r) J (b0VGamma n u) * deriv (b0VGamma n) u :=
      hcomp.derivWithin (uniqueDiffOn_Ico uIn 0 u hu)
    rw [hd]
    calc
      _ = derivWithin (gaugeF uIn r) J (b0VGamma n u) * 1 := (mul_one _).symm
      _ = derivWithin (gaugeF uIn r) J (b0VGamma n u) *
          ((2 * (n : ℝ) * |b0VGamma n u| ^ (2 * (n : ℝ) - 1)) *
            deriv (b0VGamma n) u) :=
        congrArg (fun z => derivWithin (gaugeF uIn r) J (b0VGamma n u) * z)
          hchart.2.2.symm
      _ = _ := by ring
  have hpI : ∀ p ∈ modelPast vStar, p.2 ∈ Ico 0 vStar :=
    fun p hp => ⟨hp.1.trans hp.2.1,hp.2.2⟩
  have hpoint : ∀ p ∈ modelPast vStar,
      gaugeInverse n uIn V0 r p = toUV n (fi p.1,fi p.2) := by
    intro p hp
    exact Prod.ext rfl (hInverse p.2 (hpI p hp))
  have hrEq : EqOn (gaugeRadius n uIn V0 r) rm (modelPast vStar) := by
    intro p hp
    exact congrArg r (hpoint p hp)
  have hφEq : EqOn (gaugeScalar n uIn V0 r φ) φm (modelPast vStar) := by
    intro p hp
    exact congrArg φ (hpoint p hp)
  have hΩEq : EqOn (gaugeLapse n uIn V0 Ω2 r) Ωm (modelPast vStar) := by
    intro p hp
    have hui : fi p.2 ∈ I := (hf 1 le_rfl).mapsTo_inv (hpI p hp)
    change Ω2 (gaugeInverse n uIn V0 r p) /
      (derivWithin f I (gaugeInverse n uIn V0 r p).1 *
        derivWithin (gaugeF uIn r) J (gaugeInverse n uIn V0 r p).2) = _
    rw [hpoint p hp]
    change Ω2 (toUV n (fi p.1,fi p.2)) /
      (derivWithin f I (fi p.1) *
        derivWithin (gaugeF uIn r) J (b0VGamma n (fi p.2))) =
      (Ω2 (toUV n (fi p.1,fi p.2)) /
        (2 * (n : ℝ) * |b0VGamma n (fi p.2)| ^ (2 * (n : ℝ) - 1))) /
      (derivWithin f I (fi p.1) * derivWithin f I (fi p.2))
    rw [hJac _ hui, div_div]
    congr 1
    ring
  refine ⟨hf,hImg,hΩEq,hrEq,hφEq,hΩ.congr hΩEq,hr.congr hrEq,hφ.congr hφEq,?_,hdataSmooth⟩
  intro ρ hρ
  have hp : ((0 : ℝ),2 * ρ) ∈ modelPast vStar :=
    ⟨le_rfl,by linarith [hρ.1],by linarith [hρ.2]⟩
  exact (hdata ρ hρ).trans (hφEq hp).symm


end

end CriticalCollapse.B0ChainB
