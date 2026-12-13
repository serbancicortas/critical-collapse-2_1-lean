module

public import CriticalCollapse.Proofs.B0ChainB.Chain

@[expose] public section

set_option autoImplicit false

namespace CriticalCollapse.B0ChainB

open Set Filter Topology B0 B0x287 DoubleNull Elem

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

include hB0GAUGE hB0BLOWUP

/-- Graph node B0-MAX: the full gauge and
centre-blowup conclusions imply that no classical C3 development extends the
same model fields properly. Both named predecessors retain every source
clause; no source solution, estimate or chart step is an extra premise. -/
theorem b0Max_fromGauge_of_inputs :
    let rIn := gaugeF uIn r Vflat / 2
    let D := gaugeD rIn (gaugeF uIn r 0)
    ∀ (D' : Set (ℝ × ℝ)) (Ω' r' φ' : ℝ × ℝ → ℝ),
      IsDevelopment 3 Λ rIn (initialScalar n uIn V0 r φ) D' Ω' r' φ' → D ⊆ D' →
      EqOn (gaugeLapse n uIn V0 Ω2 r) Ω' D →
      EqOn (gaugeRadius n uIn V0 r) r' D →
      EqOn (gaugeScalar n uIn V0 r φ) φ' D → D' = D := by
  intro rIn D D' Ω' r' φ' hdev hsub _ _ hφ
  exact b0Max_centreContradiction hB0GAUGE.2.2.1.1 hB0BLOWUP.2 hdev hsub hφ

/-- Graph nodes B0-DEV and B0-MAX: the
entire development, gauge and centre-blowup conclusions establish maximality
of the same constructed fields in the sealed classical C3 class. -/
theorem b0MaximalDevelopment_fromGauge_of_inputs
    (hB0DEV :
      let rIn := gaugeF uIn r Vflat / 2
      let D := gaugeD rIn (gaugeF uIn r 0)
      IsDevelopment 3 Λ rIn (initialScalar n uIn V0 r φ) D
        (gaugeLapse n uIn V0 Ω2 r) (gaugeRadius n uIn V0 r)
        (gaugeScalar n uIn V0 r φ)) :
    let rIn := gaugeF uIn r Vflat / 2
    let D := gaugeD rIn (gaugeF uIn r 0)
    IsMaximalDevelopment 3 Λ rIn (initialScalar n uIn V0 r φ) D
      (gaugeLapse n uIn V0 Ω2 r) (gaugeRadius n uIn V0 r)
      (gaugeScalar n uIn V0 r φ) :=
  ⟨hB0DEV, b0Max_fromGauge_of_inputs hB0GAUGE hB0BLOWUP⟩

/-- Graph node B0-ALLMAX: the entire DEV,
GAUGE and BLOWUP conclusions imply equality of every maximal C3 development
with the same explicit domain and all three fields. The no-extension theorem
is proved internally from the two full geometric predecessor conclusions. -/
theorem b0Allmax_fromGauge_of_inputs
    (hB0DEV :
      let rIn := gaugeF uIn r Vflat / 2
      let D := gaugeD rIn (gaugeF uIn r 0)
      IsDevelopment 3 Λ rIn (initialScalar n uIn V0 r φ) D
        (gaugeLapse n uIn V0 Ω2 r) (gaugeRadius n uIn V0 r)
        (gaugeScalar n uIn V0 r φ)) :
    let rIn := gaugeF uIn r Vflat / 2
    let D := gaugeD rIn (gaugeF uIn r 0)
    ∀ (D' : Set (ℝ × ℝ)) (Ω' r' φ' : ℝ × ℝ → ℝ),
      IsMaximalDevelopment 3 Λ rIn (initialScalar n uIn V0 r φ) D' Ω' r' φ' →
      D' = D ∧ EqOn Ω' (gaugeLapse n uIn V0 Ω2 r) D ∧
      EqOn r' (gaugeRadius n uIn V0 r) D ∧ EqOn φ' (gaugeScalar n uIn V0 r φ) D :=
  b0Allmax_of_inputs hB0DEV (b0Max_fromGauge_of_inputs hB0GAUGE hB0BLOWUP)

end

end CriticalCollapse.B0ChainB
