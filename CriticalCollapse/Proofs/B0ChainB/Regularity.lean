module

public import CriticalCollapse.Proofs.B0ChainB.Chain

@[expose] public section

namespace CriticalCollapse.B0ChainB

open Set Filter Topology B0 B0x287 DoubleNull Elem
open scoped ContDiff

section
variable {n : ℕ} {Λ κ uIn V0 : ℝ} {Ω2 r φ : ℝ × ℝ → ℝ}
variable (hn : 4 ≤ n) (hΛ : Λ < 0) (huIn : uIn < 0) (hV0 : 0 < V0)
variable
    (hB0SOL :
      IsDoubleNullSolution 3 Λ (b0P n uIn V0) Ω2 r φ ∧
      (∀ k : ℕ,
        ContDiffOn ℝ k (paperLapse n Ω2) (b0D uIn) ∧
        ContDiffOn ℝ k (fun p => r (toUV n p)) (b0D uIn) ∧
        ContDiffOn ℝ k (fun p => φ (toUV n p)) (b0D uIn)) ∧
      ∀ u ∈ Ico uIn 0,
        r (u, b0VGamma n u) = 0 ∧
        hawkingMass Λ (b0P n uIn V0) Ω2 r (u, b0VGamma n u) = 0 ∧
        φ (u, b0VGamma n u) = -b0c n * Real.log (-u) ∧
        partialV (b0P n uIn V0) r (u, b0VGamma n u) /
          (2 * (n : ℝ) * |b0VGamma n u| ^ (2 * (n : ℝ) - 1)) = 1 / 2)
    (hB0EXTPOS : ∀ p ∈ regionExt uIn V0,
      κ / 4 * |p.1| ^ (b0c n ^ 2 + 2) ≤ partialV (regionExt uIn V0) r p ∧
      0 < κ / 4 * |p.1| ^ (b0c n ^ 2 + 2))


include hB0SOL

/-- Graph node B0-CLASS-a#a1-paper-gauge-smoothness: full SOL already supplies the smooth paper fields on the entire
half-open domain, including the centre and initial edge. No regularity at v=0
is asserted. -/
theorem b0ClassA1_fromSolution_of_inputs :
    ContDiffOn ℝ ∞ (paperLapse n Ω2) (b0D uIn) ∧
    ContDiffOn ℝ ∞ (fun p => r (toUV n p)) (b0D uIn) ∧
    ContDiffOn ℝ ∞ (fun p => φ (toUV n p)) (b0D uIn) :=
  B0x287.b0ClassA1_of_inputs hB0SOL.2.1

include hn hΛ huIn hV0 hB0EXTPOS

/-- Graph node B0-CLASS-a#a2-gauge-change:
the actual paper gauge maps onto the full past of the centre, its three
transformed fields are smooth there, and the same initial datum is smooth on
every compact interval strictly below rhoStar. The endpoint and inverse
identifications are derived internally from the selected background. -/
theorem b0ClassA2_fromSolution_of_inputs :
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
  have hFF := b0GaugeFf_fromSolution_of_inputs hn hΛ huIn hB0SOL hB0EXTPOS hV0
  have hA1 := b0ClassA1_fromSolution_of_inputs hB0SOL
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

end

end CriticalCollapse.B0ChainB
