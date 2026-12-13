module

public import CriticalCollapse.Proofs.B0ChainB.SourceInputs
public import CriticalCollapse.Proofs.B0x287.ClassAssembly

@[expose] public section
namespace CriticalCollapse.B0ChainC
open Set Filter Topology B0 B0x287 B0ChainB DoubleNull Elem Geom GtMisc
open scoped ContDiff

section

variable {n : ℕ} {Λ κ uIn V0 Vflat : ℝ} {Ω2 r φ : ℝ × ℝ → ℝ}
variable (hn : 4 ≤ n) (hΛ : Λ < 0) (huIn : uIn < 0) (hVflat : Vflat ∈ Ioc 0 V0)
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

include hn hΛ huIn hVflat hB0SOL hB0EXTPOS

/-- Graph node B0-CLASS-a#a4-centre-points-see-Cinf (BRANCH-ZERO
L.544-550): every centre point of every comparison development sees the actual
smooth background on its whole past box. The complete SOL and EXTPOS
conclusions are the only open inputs; the background development and the
complete a2 construction are derived internally. -/
theorem b0ClassA4_of_inputs :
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
  have hV0 := hVflat.1.trans_le hVflat.2
  have hFF := b0GaugeFf_fromSolution_of_inputs hn hΛ huIn hB0SOL hB0EXTPOS hV0
  have hA1 := b0ClassA1_fromSolution_of_inputs hB0SOL
  obtain ⟨_,_,_,_,_,hΩ,hr,hφ,_,_⟩ :=
    b0ClassA2_actualFields_fromGauge_of_inputs hn huIn hV0 hA1 hFF
  have hG := b0Gauge_fromSolution_of_inputs hn hΛ huIn hVflat hB0SOL hB0EXTPOS
  exact B0x287.b0ClassA4_fromDevelopments
    (b0Dev_fromSolution_of_inputs hn hΛ huIn hVflat hB0SOL hB0EXTPOS)
    hdev hdata hpoint hs hG.2.2.1.2.1.le ⟨hΩ,hr,hφ⟩

/-- Graph node B0-CLASS-a#a5-C3-on-all-D (BRANCH-ZERO L.551-552):
classical C3/C4/C3 on the actual entire model domain, centre included.
The full gauge construction is derived from the complete SOL and EXTPOS inputs. -/
theorem b0ClassA5_of_inputs :
    let D := gaugeD (gaugeF uIn r Vflat / 2) (gaugeF uIn r 0)
    ContDiffOn ℝ 3 (gaugeLapse n uIn V0 Ω2 r) D ∧
    ContDiffOn ℝ 4 (gaugeRadius n uIn V0 r) D ∧
    ContDiffOn ℝ 3 (gaugeScalar n uIn V0 r φ) D := by
  have hG := b0Gauge_fromSolution_of_inputs hn hΛ huIn hVflat hB0SOL hB0EXTPOS
  exact ⟨hG.2.2.2.1,hG.2.2.2.2.1,hG.2.2.2.2.2.1⟩

/-- Graph node B0-CLASS-a (BRANCH-ZERO L.522-552): all five source
clauses, for the same source fields, actual gauge fields, and initial scalar.
The comparison-development quantifier in a4 is retained in full. -/
theorem b0ClassA_of_inputs :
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
  have hV0 := hVflat.1.trans_le hVflat.2
  have hA1 := b0ClassA1_fromSolution_of_inputs hB0SOL
  have hFF := b0GaugeFf_fromSolution_of_inputs hn hΛ huIn hB0SOL hB0EXTPOS hV0
  obtain ⟨hf,hImg,_,_,_,hΩ,hr,hφ,_,hdata⟩ :=
    b0ClassA2_actualFields_fromGauge_of_inputs hn huIn hV0 hA1 hFF
  exact B0x287.b0ClassA_of_inputs hA1 ⟨hf,hImg,hΩ,hr,hφ,hdata⟩
    (b0ClassA4_of_inputs hn hΛ huIn hVflat hB0SOL hB0EXTPOS)
    (b0ClassA5_of_inputs hn hΛ huIn hVflat hB0SOL hB0EXTPOS)

end
end CriticalCollapse.B0ChainC
