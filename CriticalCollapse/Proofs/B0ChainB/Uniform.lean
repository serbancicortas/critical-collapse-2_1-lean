module

public import CriticalCollapse.Proofs.B0ChainB.SourceInputs

@[expose] public section

set_option autoImplicit false

namespace CriticalCollapse.B0ChainB

open Set Filter Topology B0 B0x287 DoubleNull Elem
open scoped ContDiff

/-- B0-EXTPOS (corrected threshold): the permitted cone threshold is strictly positive. The relative H7
coefficient C corresponds to the absolute coefficient C times kappa/2. -/
theorem b0Extpos_threshold_pos (n : ℕ) (κ C : ℝ) (hκ : 0 < κ) (hC : 0 < C) :
    0 < min (1 / 2) ((κ / (4 * (C * (κ / 2)))) ^ (1 / (2 - b0alpha n))) := by
  apply lt_min (by norm_num)
  exact Real.rpow_pos_of_pos (div_pos hκ (by positivity)) _

/-- B0-EXTPOS: choose the corrected
positive source threshold before all cones, widths and selected fields. The
named IN51 input retains E1, all three E1-prime matching clauses and H1-H13.
No estimate constant depends on a cone, width, field or spacetime point. -/
theorem b0Extpos_uniform_of_inputs {n : ℕ} (hn : 4 ≤ n) (Λ κ C : ℝ)
    (hκ : 0 < κ) (hC : 0 < C) :
    ∃ Uκ : ℝ, 0 < Uκ ∧ Uκ = min (1 / 2) ((κ / (4 * (C * (κ / 2)))) ^ (1 / (2 - b0alpha n))) ∧
      ∀ (uIn V0 : ℝ) (Ω2 r φ Ωminus rminus φminus : ℝ × ℝ → ℝ),
        |uIn| ≤ Uκ →
        ∀ (_hB0IN51 :
      IsDoubleNullSolution 3 Λ (regionExt uIn V0) Ω2 r φ ∧
      EqOn Ω2 Ωminus (coneC0minus uIn) ∧ EqOn r rminus (coneC0minus uIn) ∧
      EqOn φ φminus (coneC0minus uIn) ∧
      ∀ p ∈ regionExt uIn V0,
        C⁻¹ * |Real.log (-p.1)| ≤ |φ p| ∧ |φ p| ≤ C * |Real.log (-p.1)| ∧
        C⁻¹ * |p.1|⁻¹ ≤ |partialU (regionExt uIn V0) φ p| ∧
        |partialU (regionExt uIn V0) φ p| ≤ C * |p.1|⁻¹ ∧
        (∀ j : ℕ, 1 ≤ j → j ≤ 3 →
          |((partialV (regionExt uIn V0))^[j] φ) p| ≤
            C * |p.1| ^ ((j : ℝ) * (b0c n ^ 2 + 1))) ∧
        (∀ j : ℕ, 1 ≤ j → j ≤ 3 →
          |((partialV (regionExt uIn V0))^[j - 1]
            (partialU (regionExt uIn V0) (partialV (regionExt uIn V0) φ))) p| ≤
              C * |p.1| ^ ((j : ℝ) * (b0c n ^ 2 + 1) - 1)) ∧
        |r p + p.1 / 2| ≤ C * |p.1| ^ (b0c n ^ 2 + 2) ∧
        |partialU (regionExt uIn V0) r p + 1 / 2| ≤
          C * |p.1| ^ (b0c n ^ 2 + 1) ∧
        |partialV (regionExt uIn V0) r p - κ / 2 * |p.1| ^ (b0c n ^ 2 + 2)| ≤
          C * (|κ / 2 * |p.1| ^ (b0c n ^ 2 + 2)| * |p.1| ^ (2 - b0alpha n)) ∧
        (∀ i : ℕ, i ≤ 4 → |((partialV (regionExt uIn V0))^[i] r) p| ≤
          C * |p.1| ^ ((i : ℝ) * (b0c n ^ 2 + 1) + 1)) ∧
        |partialU (regionExt uIn V0) r p| ≤ C ∧
        (∀ i : ℕ, 1 ≤ i → i ≤ 4 →
          |((partialV (regionExt uIn V0))^[i - 1]
            (partialU (regionExt uIn V0) (partialV (regionExt uIn V0) r))) p| ≤
              C * |p.1| ^ ((i : ℝ) * (b0c n ^ 2 + 1))) ∧
        C⁻¹ * |p.1| ^ (b0c n ^ 2) ≤ Ω2 p ∧ Ω2 p ≤ C * |p.1| ^ (b0c n ^ 2) ∧
        |partialU (regionExt uIn V0) Ω2 p| ≤ C * |p.1| ^ (b0c n ^ 2 - 1) ∧
        (∀ j : ℕ, 1 ≤ j → j ≤ 3 →
          |((partialV (regionExt uIn V0))^[j] (fun q => Real.log (Ω2 q))) p| ≤
            C * |p.1| ^ ((j : ℝ) * (b0c n ^ 2 + 1))) ∧
        (∀ j : ℕ, 1 ≤ j → j ≤ 3 →
          |((partialV (regionExt uIn V0))^[j - 1]
            (partialU (regionExt uIn V0)
              (partialV (regionExt uIn V0) (fun q => Real.log (Ω2 q))))) p| ≤
            C * |p.1| ^ ((j : ℝ) * (b0c n ^ 2 + 1) - 1))),
        ∀ p ∈ regionExt uIn V0,
          κ / 4 * |p.1| ^ (b0c n ^ 2 + 2) ≤ partialV (regionExt uIn V0) r p ∧
          0 < κ / 4 * |p.1| ^ (b0c n ^ 2 + 2) := by
  refine ⟨min (1 / 2) ((κ / (4 * (C * (κ / 2)))) ^ (1 / (2 - b0alpha n))), b0Extpos_threshold_pos n κ C hκ hC, rfl, ?_⟩
  intro uIn V0 Ω2 r φ Ωminus rminus φminus hsmall hB0IN51
  exact b0Extpos_fromSource_of_inputs κ C hκ hC hsmall hB0IN51 hn

/-- B0-EXTPOS through B0-ALLMAX and B0-CLASS-a#a1/a2. Choose one strictly positive corrected threshold
before every cone, width and field, and prove all thirteen target conclusions
in the order stated below for every cutoff of the same selected background. The last
clause records that the constructed development is maximal in the specified C3
class. Both named source inputs retain their entire conclusions. -/
theorem b0Chain_uniform_of_inputs {n : ℕ} (hn : 4 ≤ n) {Λ : ℝ} (hΛ : Λ < 0)
    (κ C : ℝ) (hκ : 0 < κ) (hC : 0 < C) :
    ∃ Uκ : ℝ, 0 < Uκ ∧ Uκ = min (1 / 2) ((κ / (4 * (C * (κ / 2)))) ^ (1 / (2 - b0alpha n))) ∧
      ∀ (uIn V0 : ℝ) (Ω2 r φ Ωminus rminus φminus : ℝ × ℝ → ℝ),
        uIn < 0 → 0 < V0 → |uIn| ≤ Uκ →
        ∀ (_hB0SOL :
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
          (2 * (n : ℝ) * |b0VGamma n u| ^ (2 * (n : ℝ) - 1)) = 1 / 2),
        ∀ (_hB0IN51 :
      IsDoubleNullSolution 3 Λ (regionExt uIn V0) Ω2 r φ ∧
      EqOn Ω2 Ωminus (coneC0minus uIn) ∧ EqOn r rminus (coneC0minus uIn) ∧
      EqOn φ φminus (coneC0minus uIn) ∧
      ∀ p ∈ regionExt uIn V0,
        C⁻¹ * |Real.log (-p.1)| ≤ |φ p| ∧ |φ p| ≤ C * |Real.log (-p.1)| ∧
        C⁻¹ * |p.1|⁻¹ ≤ |partialU (regionExt uIn V0) φ p| ∧
        |partialU (regionExt uIn V0) φ p| ≤ C * |p.1|⁻¹ ∧
        (∀ j : ℕ, 1 ≤ j → j ≤ 3 →
          |((partialV (regionExt uIn V0))^[j] φ) p| ≤
            C * |p.1| ^ ((j : ℝ) * (b0c n ^ 2 + 1))) ∧
        (∀ j : ℕ, 1 ≤ j → j ≤ 3 →
          |((partialV (regionExt uIn V0))^[j - 1]
            (partialU (regionExt uIn V0) (partialV (regionExt uIn V0) φ))) p| ≤
              C * |p.1| ^ ((j : ℝ) * (b0c n ^ 2 + 1) - 1)) ∧
        |r p + p.1 / 2| ≤ C * |p.1| ^ (b0c n ^ 2 + 2) ∧
        |partialU (regionExt uIn V0) r p + 1 / 2| ≤
          C * |p.1| ^ (b0c n ^ 2 + 1) ∧
        |partialV (regionExt uIn V0) r p - κ / 2 * |p.1| ^ (b0c n ^ 2 + 2)| ≤
          C * (|κ / 2 * |p.1| ^ (b0c n ^ 2 + 2)| * |p.1| ^ (2 - b0alpha n)) ∧
        (∀ i : ℕ, i ≤ 4 → |((partialV (regionExt uIn V0))^[i] r) p| ≤
          C * |p.1| ^ ((i : ℝ) * (b0c n ^ 2 + 1) + 1)) ∧
        |partialU (regionExt uIn V0) r p| ≤ C ∧
        (∀ i : ℕ, 1 ≤ i → i ≤ 4 →
          |((partialV (regionExt uIn V0))^[i - 1]
            (partialU (regionExt uIn V0) (partialV (regionExt uIn V0) r))) p| ≤
              C * |p.1| ^ ((i : ℝ) * (b0c n ^ 2 + 1))) ∧
        C⁻¹ * |p.1| ^ (b0c n ^ 2) ≤ Ω2 p ∧ Ω2 p ≤ C * |p.1| ^ (b0c n ^ 2) ∧
        |partialU (regionExt uIn V0) Ω2 p| ≤ C * |p.1| ^ (b0c n ^ 2 - 1) ∧
        (∀ j : ℕ, 1 ≤ j → j ≤ 3 →
          |((partialV (regionExt uIn V0))^[j] (fun q => Real.log (Ω2 q))) p| ≤
            C * |p.1| ^ ((j : ℝ) * (b0c n ^ 2 + 1))) ∧
        (∀ j : ℕ, 1 ≤ j → j ≤ 3 →
          |((partialV (regionExt uIn V0))^[j - 1]
            (partialU (regionExt uIn V0)
              (partialV (regionExt uIn V0) (fun q => Real.log (Ω2 q))))) p| ≤
            C * |p.1| ^ ((j : ℝ) * (b0c n ^ 2 + 1) - 1))),
        ∀ Vflat ∈ Ioc 0 V0,
        (∀ p ∈ regionExt uIn V0,
              κ / 4 * |p.1| ^ (b0c n ^ 2 + 2) ≤ partialV (regionExt uIn V0) r p ∧
              0 < κ / 4 * |p.1| ^ (b0c n ^ 2 + 2)) ∧
        ((∀ p ∈ b0P n uIn V0 \ B0x287.gammaP n uIn, 0 < r p) ∧
            ∀ p ∈ regionExt uIn V0,
              r (p.1, 0) ≤ r p ∧ |p.1| / 2 ≤ r (p.1, 0) ∧ 0 < |p.1| / 2) ∧
        (let F := gaugeF uIn r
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
            Tendsto (derivWithin f (Ico uIn 0)) (𝓝[<] 0) atTop) ∧
        (let F := gaugeF uIn r
            let f := gaugef n uIn r
            let Ψ := gaugePsi n uIn r
            let vStar := F 0
            let rIn := F Vflat / 2
            let D := gaugeD rIn vStar
            Ψ '' b0P n uIn Vflat = D ∧
            Ψ '' {p ∈ b0P n uIn Vflat | p.1 = uIn} = initialCone rIn ∧
            Ψ '' B0x287.gammaP n uIn = centerLine ∩ D ∧
            Tendsto (fun u => (f u, F (b0VGamma n u))) (𝓝[<] 0) (𝓝 (vStar,vStar)) ∧
            Ψ '' coneC0minus uIn = {p ∈ D | p.2 = vStar} ∧
            (fun V => (vStar,F V)) '' Icc 0 Vflat =
              {p : ℝ × ℝ | p.1 = vStar ∧ p.2 ∈ Icc vStar (2 * rIn)}) ∧
        (let rIn := gaugeF uIn r Vflat / 2
              let D := gaugeD rIn (gaugeF uIn r 0)
              ContDiffOn ℝ 3 (gaugeLapse n uIn V0 Ω2 r) D ∧
              ContDiffOn ℝ 4 (gaugeRadius n uIn V0 r) D ∧
              ContDiffOn ℝ 3 (gaugeScalar n uIn V0 r φ) D ∧
              (∀ v ∈ Icc 0 (2 * rIn), gaugeRadius n uIn V0 r (0, v) = v / 2) ∧
              ∀ p ∈ D, 0 ≤ gaugeRadius n uIn V0 r p ∧
                (gaugeRadius n uIn V0 r p = 0 ↔ p ∈ centerLine)) ∧
        (let F := gaugeF uIn r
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
                (gaugeRadius n uIn V0 r p = 0 ↔ p ∈ centerLine))) ∧
        (let rIn := gaugeF uIn r Vflat / 2
            let rBg := gaugeF uIn r V0 / 2
            (∀ ρ ∈ Icc 0 rIn,
              initialScalar n uIn V0 r φ ρ =
                φ (uIn,Function.invFunOn (gaugeF uIn r) (Icc (b0VGamma n uIn) V0) (2 * ρ))) ∧
            ContDiffOn ℝ 3 (initialScalar n uIn V0 r φ) (Icc 0 rIn) ∧
            ContDiffOn ℝ 3 (initialScalar n uIn V0 r φ) (Icc 0 rBg) ∧
            (Vflat < V0 → rIn < rBg) ∧
            derivWithin (initialScalar n uIn V0 r φ) (Icc 0 rIn) 0 = b0c n / |uIn|) ∧
        (let rIn := gaugeF uIn r Vflat / 2
            let D := gaugeD rIn (gaugeF uIn r 0)
            IsDevelopment 3 Λ rIn (initialScalar n uIn V0 r φ) D
              (gaugeLapse n uIn V0 Ω2 r) (gaugeRadius n uIn V0 r) (gaugeScalar n uIn V0 r φ)) ∧
        (let f := gaugef n uIn r
            let fi := Function.invFunOn f (Ico uIn 0)
            let vStar := gaugeF uIn r 0
            (∀ s ∈ Ico 0 vStar,
              gaugeScalar n uIn V0 r φ (s,s) = -b0c n * Real.log (-fi s)) ∧
            Tendsto (fun s => gaugeScalar n uIn V0 r φ (s,s)) (𝓝[<] vStar) atTop) ∧
        (let rIn := gaugeF uIn r Vflat / 2
            let D := gaugeD rIn (gaugeF uIn r 0)
            ∀ (D' : Set (ℝ × ℝ)) (Ω' r' φ' : ℝ × ℝ → ℝ),
              IsDevelopment 3 Λ rIn (initialScalar n uIn V0 r φ) D' Ω' r' φ' → D ⊆ D' →
              EqOn (gaugeLapse n uIn V0 Ω2 r) Ω' D →
              EqOn (gaugeRadius n uIn V0 r) r' D →
              EqOn (gaugeScalar n uIn V0 r φ) φ' D → D' = D) ∧
        (let rIn := gaugeF uIn r Vflat / 2
            let D := gaugeD rIn (gaugeF uIn r 0)
            ∀ (D' : Set (ℝ × ℝ)) (Ω' r' φ' : ℝ × ℝ → ℝ),
              IsMaximalDevelopment 3 Λ rIn (initialScalar n uIn V0 r φ) D' Ω' r' φ' →
              D' = D ∧ EqOn Ω' (gaugeLapse n uIn V0 Ω2 r) D ∧
              EqOn r' (gaugeRadius n uIn V0 r) D ∧ EqOn φ' (gaugeScalar n uIn V0 r φ) D) ∧
        (ContDiffOn ℝ ∞ (paperLapse n Ω2) (b0D uIn) ∧
            ContDiffOn ℝ ∞ (fun p => r (toUV n p)) (b0D uIn) ∧
            ContDiffOn ℝ ∞ (fun p => φ (toUV n p)) (b0D uIn)) ∧
        (let I := Ico uIn 0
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
              ContDiffOn ℝ ∞ (initialScalar n uIn V0 r φ) (Icc 0 ρ1)) ∧
        (let rIn := gaugeF uIn r Vflat / 2
         let D := gaugeD rIn (gaugeF uIn r 0)
         IsMaximalDevelopment 3 Λ rIn (initialScalar n uIn V0 r φ) D
           (gaugeLapse n uIn V0 Ω2 r) (gaugeRadius n uIn V0 r)
           (gaugeScalar n uIn V0 r φ)) := by
  refine ⟨min (1 / 2) ((κ / (4 * (C * (κ / 2)))) ^ (1 / (2 - b0alpha n))), b0Extpos_threshold_pos n κ C hκ hC, rfl, ?_⟩
  intro uIn V0 Ω2 r φ Ωminus rminus φminus huIn hV0 hsmall hB0SOL hB0IN51 Vflat hVflat
  refine ⟨b0Extpos_fromSource_of_inputs κ C hκ hC hsmall hB0IN51 hn, ?_⟩
  refine ⟨b0Rpos_fromSource_of_inputs κ C hκ hC hsmall hB0IN51 hn hΛ huIn hB0SOL hV0, ?_⟩
  refine ⟨b0GaugeFf_fromSource_of_inputs κ C hκ hC hsmall hB0IN51 hn hΛ huIn hB0SOL hV0, ?_⟩
  refine ⟨b0GaugePsiImage_fromSource_of_inputs κ C hκ hC hsmall hB0IN51 hn hΛ huIn hB0SOL hVflat, ?_⟩
  refine ⟨b0GaugeModelFields_fromSource_of_inputs κ C hκ hC hsmall hB0IN51 hn hΛ huIn hB0SOL hVflat, ?_⟩
  refine ⟨b0Gauge_fromSource_of_inputs κ C hκ hC hsmall hB0IN51 hn hΛ huIn hB0SOL hVflat, ?_⟩
  refine ⟨b0Data_fromSource_of_inputs κ C hκ hC hsmall hB0IN51 hn hΛ huIn hB0SOL hVflat, ?_⟩
  refine ⟨b0Dev_fromSource_of_inputs κ C hκ hC hsmall hB0IN51 hn hΛ huIn hB0SOL hVflat, ?_⟩
  refine ⟨b0Blowup_fromSource_of_inputs κ C hκ hC hsmall hB0IN51 hn hΛ huIn hB0SOL hV0, ?_⟩
  refine ⟨b0Max_fromSource_of_inputs κ C hκ hC hsmall hB0IN51 hn hΛ huIn hB0SOL hVflat, ?_⟩
  refine ⟨b0Allmax_fromSource_of_inputs κ C hκ hC hsmall hB0IN51 hn hΛ huIn hB0SOL hVflat, ?_⟩
  refine ⟨b0ClassA1_fromSolution_of_inputs hB0SOL, ?_⟩
  refine ⟨b0ClassA2_actualFields_fromSource_of_inputs κ C hκ hC hsmall hB0IN51 hn hΛ huIn hB0SOL hV0, ?_⟩
  exact ⟨b0Dev_fromSource_of_inputs κ C hκ hC hsmall hB0IN51 hn hΛ huIn hB0SOL hVflat,
    b0Max_fromSource_of_inputs κ C hκ hC hsmall hB0IN51 hn hΛ huIn hB0SOL hVflat⟩

end CriticalCollapse.B0ChainB
