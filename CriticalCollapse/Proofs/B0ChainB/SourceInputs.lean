module

public import CriticalCollapse.Proofs.B0ChainB.Positivity
public import CriticalCollapse.Proofs.B0ChainB.Data
public import CriticalCollapse.Proofs.B0ChainB.DirectRegularity
public import CriticalCollapse.Proofs.B0ChainB.Steps

@[expose] public section

namespace CriticalCollapse.B0ChainB

open Set Filter Topology B0 B0x287 DoubleNull Elem
open scoped ContDiff

/-- Graph node B0-CLASS-a#a2-gauge-change:
the past-of-centre domain is both the strict-v part of the development and the
union of all past boxes of centre points below the same fixed vStar. -/
theorem classA2_modelPast_geometry {rIn vStar : ℝ} (hbound : vStar ≤ 2 * rIn) :
    modelPast vStar = gaugeD rIn vStar ∩ {p | p.2 < vStar} ∧
    modelPast vStar = ⋃ s ∈ Ico 0 vStar, Geom.pastBox rIn (s,s) := by
  constructor
  · ext p
    constructor
    · intro hp
      exact ⟨⟨⟨hp.1,hp.2.1,hp.2.2.le.trans hbound⟩,
        hp.2.1.trans_lt hp.2.2⟩,hp.2.2⟩
    · intro hp
      exact ⟨hp.1.1.1,hp.1.1.2.1,hp.2⟩
  · ext p
    constructor
    · intro hp
      refine mem_iUnion.mpr ⟨p.2,mem_iUnion.mpr ⟨?_,?_⟩⟩
      · exact ⟨hp.1.trans hp.2.1,hp.2.2⟩
      · exact ⟨⟨hp.1,hp.2.1,hp.2.2.le.trans hbound⟩,hp.2.1,le_rfl⟩
    · intro hp
      obtain ⟨s,hp⟩ := mem_iUnion.mp hp
      obtain ⟨hs,hp⟩ := mem_iUnion.mp hp
      exact ⟨hp.1.1,hp.1.2.1,hp.2.2.trans_lt hs.2⟩

section

variable {n : ℕ} {Λ : ℝ} (κ C : ℝ) (hκ : 0 < κ) (hC : 0 < C)
variable {uIn V0 : ℝ} {Ω2 r φ Ωminus rminus φminus : ℝ × ℝ → ℝ}
variable
    (hsmall : |uIn| ≤ min (1 / 2)
      ((κ / (4 * (C * (κ / 2)))) ^ (1 / (2 - b0alpha n))))
    (hB0IN51 :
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
            C * |p.1| ^ ((j : ℝ) * (b0c n ^ 2 + 1) - 1)))

include hκ hC hsmall hB0IN51 in
/-- Graph node B0-EXTPOS (corrected graph
threshold): derive exterior positivity from every selected IN51 clause, with
H7 in the relative-error form of its producer. The absolute error coefficient
is C times kappa/2. All constants precede the cone and width. -/
theorem b0Extpos_fromSource_of_inputs (hn : 4 ≤ n) :
    ∀ p ∈ regionExt uIn V0,
      κ / 4 * |p.1| ^ (b0c n ^ 2 + 2) ≤ partialV (regionExt uIn V0) r p ∧
      0 < κ / 4 * |p.1| ^ (b0c n ^ 2 + 2) := by
  intro p hp
  have hu : p.1 < 0 := hp.2.1
  have hui : uIn < 0 := hp.1.trans_lt hu
  have habs : |p.1| ≤ |uIn| := by
    rw [abs_of_neg hu, abs_of_neg hui]
    linarith [hp.1]
  have hβ : 0 < 2 - b0alpha n := (b0Par_two_sub_alpha n hn).2.1
  have hCabs : 0 < C * (κ / 2) := mul_pos hC (by positivity)
  have herr := B0x287.b0Extpos_threshold hκ hCabs hβ (abs_nonneg p.1)
    (habs.trans (hsmall.trans (min_le_right _ _)))
  have hpow : 0 < |p.1| ^ (b0c n ^ 2 + 2) :=
    Real.rpow_pos_of_pos (abs_pos.mpr hu.ne) _
  have hH7 := (hB0IN51.2.2.2.2 p hp).2.2.2.2.2.2.2.2.1
  rw [abs_of_pos (mul_pos (by positivity) hpow)] at hH7
  have hmul := mul_le_mul_of_nonneg_right herr hpow.le
  constructor
  · nlinarith [show C * (κ / 2 * |p.1| ^ (b0c n ^ 2 + 2) *
        |p.1| ^ (2 - b0alpha n)) =
        (C * (κ / 2) * |p.1| ^ (2 - b0alpha n)) *
          |p.1| ^ (b0c n ^ 2 + 2) by ring,
      (abs_le.mp hH7).1]
  · exact mul_pos (by positivity) hpow

variable (hn : 4 ≤ n) (hΛ : Λ < 0) (huIn : uIn < 0)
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

include hn hΛ huIn hκ hC hsmall hB0SOL hB0IN51

/-- Graph node B0-RPOS:
complete source conclusion, deriving EXTPOS internally from the full IN51
conclusion. Only the full SOL and IN51 upstream conclusions remain assumed. -/
theorem b0Rpos_fromSource_of_inputs (hV0 : 0 < V0) :
    (∀ p ∈ b0P n uIn V0 \ B0x287.gammaP n uIn, 0 < r p) ∧
    ∀ p ∈ regionExt uIn V0,
      r (p.1, 0) ≤ r p ∧ |p.1| / 2 ≤ r (p.1, 0) ∧ 0 < |p.1| / 2 := by
  have hExt := b0Extpos_fromSource_of_inputs κ C hκ hC hsmall hB0IN51 hn
  exact b0Rpos_fromSolution_of_inputs hn hΛ huIn hB0SOL hExt hV0

/-- Graph node B0-GAUGE#F-f-diffeo:
complete source conclusion, deriving EXTPOS internally from the full IN51
conclusion. Only the full SOL and IN51 upstream conclusions remain assumed. -/
theorem b0GaugeFf_fromSource_of_inputs (hV0 : 0 < V0) :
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
    Tendsto (derivWithin f (Ico uIn 0)) (𝓝[<] 0) atTop := by
  have hExt := b0Extpos_fromSource_of_inputs κ C hκ hC hsmall hB0IN51 hn
  exact b0GaugeFf_fromSolution_of_inputs hn hΛ huIn hB0SOL hExt hV0

/-- Graph node B0-GAUGE#Psi-image:
complete source conclusion, deriving EXTPOS internally from the full IN51
conclusion. Only the full SOL and IN51 upstream conclusions remain assumed. -/
theorem b0GaugePsiImage_fromSource_of_inputs {Vflat : ℝ} (hVflat : Vflat ∈ Ioc 0 V0) :
    let F := gaugeF uIn r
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
      {p : ℝ × ℝ | p.1 = vStar ∧ p.2 ∈ Icc vStar (2 * rIn)} := by
  have hExt := b0Extpos_fromSource_of_inputs κ C hκ hC hsmall hB0IN51 hn
  exact b0GaugePsiImage_fromSolution_of_inputs hn hΛ huIn hVflat hB0SOL hExt

/-- Graph node B0-GAUGE#model-fields:
complete source conclusion, deriving EXTPOS internally from the full IN51
conclusion. Only the full SOL and IN51 upstream conclusions remain assumed. -/
theorem b0GaugeModelFields_fromSource_of_inputs {Vflat : ℝ} (hVflat : Vflat ∈ Ioc 0 V0) :
    let rIn := gaugeF uIn r Vflat / 2
      let D := gaugeD rIn (gaugeF uIn r 0)
      ContDiffOn ℝ 3 (gaugeLapse n uIn V0 Ω2 r) D ∧
      ContDiffOn ℝ 4 (gaugeRadius n uIn V0 r) D ∧
      ContDiffOn ℝ 3 (gaugeScalar n uIn V0 r φ) D ∧
      (∀ v ∈ Icc 0 (2 * rIn), gaugeRadius n uIn V0 r (0, v) = v / 2) ∧
      ∀ p ∈ D, 0 ≤ gaugeRadius n uIn V0 r p ∧
        (gaugeRadius n uIn V0 r p = 0 ↔ p ∈ centerLine) := by
  have hExt := b0Extpos_fromSource_of_inputs κ C hκ hC hsmall hB0IN51 hn
  exact b0GaugeModelFields_fromSolution_of_inputs hn hΛ huIn hVflat hB0SOL hExt

/-- Graph node B0-GAUGE:
complete source conclusion, deriving EXTPOS internally from the full IN51
conclusion. Only the full SOL and IN51 upstream conclusions remain assumed. -/
theorem b0Gauge_fromSource_of_inputs {Vflat : ℝ} (hVflat : Vflat ∈ Ioc 0 V0) :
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
        (gaugeRadius n uIn V0 r p = 0 ↔ p ∈ centerLine)) := by
  have hExt := b0Extpos_fromSource_of_inputs κ C hκ hC hsmall hB0IN51 hn
  exact b0Gauge_fromSolution_of_inputs hn hΛ huIn hVflat hB0SOL hExt

/-- Graph node B0-DATA:
complete source conclusion, deriving EXTPOS internally from the full IN51
conclusion. Only the full SOL and IN51 upstream conclusions remain assumed. -/
theorem b0Data_fromSource_of_inputs {Vflat : ℝ} (hVflat : Vflat ∈ Ioc 0 V0) :
    let rIn := gaugeF uIn r Vflat / 2
    let rBg := gaugeF uIn r V0 / 2
    (∀ ρ ∈ Icc 0 rIn,
      initialScalar n uIn V0 r φ ρ =
        φ (uIn,Function.invFunOn (gaugeF uIn r) (Icc (b0VGamma n uIn) V0) (2 * ρ))) ∧
    ContDiffOn ℝ 3 (initialScalar n uIn V0 r φ) (Icc 0 rIn) ∧
    ContDiffOn ℝ 3 (initialScalar n uIn V0 r φ) (Icc 0 rBg) ∧
    (Vflat < V0 → rIn < rBg) ∧
    derivWithin (initialScalar n uIn V0 r φ) (Icc 0 rIn) 0 = b0c n / |uIn| := by
  have hExt := b0Extpos_fromSource_of_inputs κ C hκ hC hsmall hB0IN51 hn
  exact b0Data_fromSolution_of_inputs hn hΛ huIn hVflat hB0SOL hExt

/-- Graph node B0-DEV:
complete source conclusion, deriving EXTPOS internally from the full IN51
conclusion. Only the full SOL and IN51 upstream conclusions remain assumed. -/
theorem b0Dev_fromSource_of_inputs {Vflat : ℝ} (hVflat : Vflat ∈ Ioc 0 V0) :
    let rIn := gaugeF uIn r Vflat / 2
    let D := gaugeD rIn (gaugeF uIn r 0)
    IsDevelopment 3 Λ rIn (initialScalar n uIn V0 r φ) D
      (gaugeLapse n uIn V0 Ω2 r) (gaugeRadius n uIn V0 r) (gaugeScalar n uIn V0 r φ) := by
  have hExt := b0Extpos_fromSource_of_inputs κ C hκ hC hsmall hB0IN51 hn
  exact b0Dev_fromSolution_of_inputs hn hΛ huIn hVflat hB0SOL hExt

/-- Graph node B0-BLOWUP:
complete source conclusion, deriving EXTPOS internally from the full IN51
conclusion. Only the full SOL and IN51 upstream conclusions remain assumed. -/
theorem b0Blowup_fromSource_of_inputs (hV0 : 0 < V0) :
    let f := gaugef n uIn r
    let fi := Function.invFunOn f (Ico uIn 0)
    let vStar := gaugeF uIn r 0
    (∀ s ∈ Ico 0 vStar,
      gaugeScalar n uIn V0 r φ (s,s) = -b0c n * Real.log (-fi s)) ∧
    Tendsto (fun s => gaugeScalar n uIn V0 r φ (s,s)) (𝓝[<] vStar) atTop := by
  have hExt := b0Extpos_fromSource_of_inputs κ C hκ hC hsmall hB0IN51 hn
  exact b0Blowup_fromSolution_of_inputs hn hΛ huIn hB0SOL hExt hV0

/-- Graph node B0-MAX:
complete source conclusion, deriving EXTPOS internally from the full IN51
conclusion. Only the full SOL and IN51 upstream conclusions remain assumed. -/
theorem b0Max_fromSource_of_inputs {Vflat : ℝ} (hVflat : Vflat ∈ Ioc 0 V0) :
    let rIn := gaugeF uIn r Vflat / 2
    let D := gaugeD rIn (gaugeF uIn r 0)
    ∀ (D' : Set (ℝ × ℝ)) (Ω' r' φ' : ℝ × ℝ → ℝ),
      IsDevelopment 3 Λ rIn (initialScalar n uIn V0 r φ) D' Ω' r' φ' → D ⊆ D' →
      EqOn (gaugeLapse n uIn V0 Ω2 r) Ω' D →
      EqOn (gaugeRadius n uIn V0 r) r' D →
      EqOn (gaugeScalar n uIn V0 r φ) φ' D → D' = D := by
  have hExt := b0Extpos_fromSource_of_inputs κ C hκ hC hsmall hB0IN51 hn
  exact b0Max_fromSolution_of_inputs hn hΛ huIn hVflat hB0SOL hExt

/-- Graph node B0-ALLMAX:
complete source conclusion, deriving EXTPOS internally from the full IN51
conclusion. Only the full SOL and IN51 upstream conclusions remain assumed. -/
theorem b0Allmax_fromSource_of_inputs {Vflat : ℝ} (hVflat : Vflat ∈ Ioc 0 V0) :
    let rIn := gaugeF uIn r Vflat / 2
    let D := gaugeD rIn (gaugeF uIn r 0)
    ∀ (D' : Set (ℝ × ℝ)) (Ω' r' φ' : ℝ × ℝ → ℝ),
      IsMaximalDevelopment 3 Λ rIn (initialScalar n uIn V0 r φ) D' Ω' r' φ' →
      D' = D ∧ EqOn Ω' (gaugeLapse n uIn V0 Ω2 r) D ∧
      EqOn r' (gaugeRadius n uIn V0 r) D ∧ EqOn φ' (gaugeScalar n uIn V0 r φ) D := by
  have hExt := b0Extpos_fromSource_of_inputs κ C hκ hC hsmall hB0IN51 hn
  exact b0Allmax_fromSolution_of_inputs hn hΛ huIn hVflat hB0SOL hExt

/-- Graph node B0-CLASS-a#a2-gauge-change:
complete source conclusion, deriving EXTPOS internally from the full IN51
conclusion. Only the full SOL and IN51 upstream conclusions remain assumed. -/
theorem b0ClassA2_fromSource_of_inputs (hV0 : 0 < V0) :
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
  have hExt := b0Extpos_fromSource_of_inputs κ C hκ hC hsmall hB0IN51 hn
  exact b0ClassA2_fromSolution_of_inputs hn hΛ huIn hV0 hB0SOL hExt

/-- Graph node B0-CLASS-a#a2-gauge-change:
the paper-chart model fields are exactly the previously constructed model
fields used by DEV and ALLMAX. This includes the lapse Jacobian cancellation,
so smoothness holds for the same fields throughout the past of the centre. -/
theorem b0ClassA2_actualFields_fromSource_of_inputs (hV0 : 0 < V0) :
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
  have hExt := b0Extpos_fromSource_of_inputs κ C hκ hC hsmall hB0IN51 hn
  exact b0ClassA2_actualFields_fromGauge_of_inputs hn huIn hV0
    (b0ClassA1_fromSolution_of_inputs hB0SOL)
    (b0GaugeFf_fromSolution_of_inputs hn hΛ huIn hB0SOL hExt hV0)

end

end CriticalCollapse.B0ChainB
