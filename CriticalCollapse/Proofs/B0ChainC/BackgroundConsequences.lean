module

public import CriticalCollapse.Proofs.B0ChainC.Background
public import CriticalCollapse.Proofs.B0ChainC.Main
public import CriticalCollapse.Proofs.B0ChainC.Covering

@[expose] public section

set_option autoImplicit false
namespace CriticalCollapse.B0ChainC
open Set Filter Topology B0 B0x287 B0ChainB DoubleNull Elem Geom GtMisc
open scoped ContDiff

section
variable {n : ℕ} {Λ κ C C_I uIn V0 : ℝ} {Ω2 r φ : ℝ × ℝ → ℝ}

-- This is the literal complete conclusion of b0Bg_of_inputs.
-- Both quantitative tables and every qualitative clause are retained.
variable (hB0BG :
    (IsDoubleNullSolution 3 Λ (b0P n uIn V0) Ω2 r φ ∧
      (∀ k : ℕ,
        ContDiffOn ℝ k (paperLapse n Ω2) (b0D uIn) ∧
        ContDiffOn ℝ k (fun p => r (toUV n p)) (b0D uIn) ∧
        ContDiffOn ℝ k (fun p => φ (toUV n p)) (b0D uIn)) ∧
      ∀ u ∈ Ico uIn 0,
        r (u, b0VGamma n u) = 0 ∧
        hawkingMass Λ (b0P n uIn V0) Ω2 r (u, b0VGamma n u) = 0 ∧
        φ (u, b0VGamma n u) = -b0c n * Real.log (-u) ∧
        partialV (b0P n uIn V0) r (u, b0VGamma n u) /
          (2 * (n : ℝ) * |b0VGamma n u| ^ (2 * (n : ℝ) - 1)) = 1 / 2) ∧
    (∀ p ∈ b0D uIn,
      partialV (b0D uIn) (fun q => r (toUV n q)) p = 1 / 2 + (|Λ| / 2) *
        ∫ u' in p.1..p.2, paperLapse n Ω2 (u',p.2) * r (toUV n (u',p.2)) ∧
      1 / 2 ≤ partialV (b0D uIn) (fun q => r (toUV n q)) p ∧
      (p.2 - p.1) / 2 ≤ r (toUV n p)) ∧
    (∀ p ∈ regionExt uIn V0,
      κ / 4 * |p.1| ^ (b0c n ^ 2 + 2) ≤ partialV (regionExt uIn V0) r p ∧
      0 < κ / 4 * |p.1| ^ (b0c n ^ 2 + 2)) ∧
    ((∀ p ∈ b0P n uIn V0 \ B0x287.gammaP n uIn, 0 < r p) ∧
      ∀ p ∈ regionExt uIn V0,
        r (p.1,0) ≤ r p ∧ |p.1| / 2 ≤ r (p.1,0) ∧ 0 < |p.1| / 2) ∧
    (∀ Vflat ∈ Ioc 0 V0,
      let rIn := gaugeF uIn r Vflat / 2
      let rBg := gaugeF uIn r V0 / 2
      (∀ ρ ∈ Icc 0 rIn, initialScalar n uIn V0 r φ ρ =
        φ (uIn,Function.invFunOn (gaugeF uIn r) (Icc (b0VGamma n uIn) V0) (2 * ρ))) ∧
      ContDiffOn ℝ 3 (initialScalar n uIn V0 r φ) (Icc 0 rIn) ∧
      ContDiffOn ℝ 3 (initialScalar n uIn V0 r φ) (Icc 0 rBg) ∧
      (Vflat < V0 → rIn < rBg) ∧
      derivWithin (initialScalar n uIn V0 r φ) (Icc 0 rIn) 0 = b0c n / |uIn|) ∧
    (0 < C_I ∧ 0 < C ∧ (let D := toUV n '' regionII n Λ uIn
      let uC := fun V => uCurve (b0c n) Λ (b0vOfV n V)
      let dVa := fun p : ℝ × ℝ =>
        (n : ℝ) * |p.2| ^ (2 * n - 1) + (n : ℝ) * (4 : ℝ) ^ (-2 * b0c n ^ 2 - 1 / 2) *
          (|Λ| / (b0c n ^ 2 + 2)) * |p.2| ^ (2 * (n : ℝ) - 1 - 2 * (n : ℝ) * b0c n ^ 2) *
            |p.1| ^ (b0c n ^ 2 + 2)
      let dU := partialU D
      let dV := partialV D
      let gammaQ := fun p => Ω2 p / dV r p
      let logQ := fun p => Real.log (Ω2 p)
      (∀ p ∈ D,
        -- `C0 estimates II`
        C_I⁻¹ * |p.1| ≤ r p ∧ r p ≤ C_I * |p.1| ∧
        C_I⁻¹ * (|p.1| ^ 2 + |p.2| ^ (2 * (n : ℝ) - 1) * |p.1| ^ (-(b0c n) ^ 2))⁻¹ ≤ gammaQ p ∧
        gammaQ p ≤ C_I * (|p.1| ^ 2 + |p.2| ^ (2 * (n : ℝ) - 1) * |p.1| ^ (-(b0c n) ^ 2))⁻¹ ∧
        C_I⁻¹ * (|p.1| ^ ((b0c n) ^ 2 + 2) + |p.2| ^ (2 * (n : ℝ) - 1)) ≤ dV r p ∧
        dV r p ≤ C_I * (|p.1| ^ ((b0c n) ^ 2 + 2) + |p.2| ^ (2 * (n : ℝ) - 1)) ∧
        C_I⁻¹ * |p.1| ^ ((b0c n) ^ 2) ≤ Ω2 p ∧ Ω2 p ≤ C_I * |p.1| ^ ((b0c n) ^ 2) ∧
        -- `du φ leading asymptotic`
        |dU φ p - (b0c n / |p.1|)| ≤ C_I * |p.1| ^ (1 - b0alpha n) ∧
        -- `bound for dV φ II`
        |dV φ p| ≤ C_I * (|p.2| ^ ((n : ℝ) - 1) * |p.1| ^ (-(1 / 2) : ℝ) + |p.1| ^ ((b0c n) ^ 2 + 1)) ∧
        |dU (dV φ) p| ≤ C_I * (|p.2| ^ ((n : ℝ) - 1) * |p.1| ^ (-(3 / 2) : ℝ) + |p.1| ^ ((b0c n) ^ 2)) ∧
        -- `bound for du Omega II`
        |dU logQ p| ≤ C_I * |p.1| ^ (-1 : ℝ) ∧
        -- `bound for dV Omega II`
        |dV logQ p| + |dV logQ (uC p.2, p.2)| ≤
          C_I * (|p.1| ^ ((b0c n) ^ 2 + 1) + |p.2| ^ ((n : ℝ) - 1) * |uC p.2| ^ (-(1 / 2) : ℝ)) ∧
        -- `bound for dV2 r II`
        |dV (dV r) p| ≤ C_I * (|p.1| ^ (2 * (b0c n) ^ 2 + 3) +
          |p.1| ^ ((b0c n) ^ 2 + 2) * |p.2| ^ ((n : ℝ) - 1) * |uC p.2| ^ (-(1 / 2) : ℝ) +
          |p.2| ^ (2 * (n : ℝ) - 2)) ∧
        -- L.1732
        |dU (dU r) p| ≤ C_I * |p.1| ∧
        -- `bound for dV2 φ II`
        |Real.sqrt (r p) * dV (dV φ) p| ≤ C_I * (|p.2| ^ ((n : ℝ) - 2) + |p.1| ^ (2 * (b0c n) ^ 2 + 5 / 2)) ∧
        |dU (dV (dV φ)) p| ≤
          C_I * (|p.1| ^ (-(3 / 2) : ℝ) * |p.2| ^ ((n : ℝ) - 2) + |p.1| ^ (2 * (b0c n) ^ 2 + 1)) ∧
        -- `bound for dudV Omega II`
        |dU (dV logQ) p| ≤ C_I * (|p.1| ^ ((b0c n) ^ 2) + |p.2| ^ ((n : ℝ) - 1) * |p.1| ^ (-(3 / 2) : ℝ)) ∧
        -- `bound for dV2 Omega II`
        |dV (dV logQ) p| ≤
          C_I * (|p.1| ^ (2 * (b0c n) ^ 2 + 2) + |p.2| ^ ((n : ℝ) - 2) * |uC p.2| ^ (-(1 / 2) : ℝ)) ∧
        -- `bound for 3 der of r II`
        |dU (dU (dV r)) p| ≤ C_I * |p.1| ^ ((b0c n) ^ 2) ∧
        |dU (dV (dV r)) p| ≤ C_I * (|p.1| ^ (2 * (b0c n) ^ 2 + 2) +
          |p.2| ^ ((n : ℝ) - 1) * |uC p.2| ^ (-(1 / 2) : ℝ) * |p.1| ^ ((b0c n) ^ 2 + 1)) ∧
        -- `bound for dV3 r II`
        |dV (dV (dV r)) p| ≤ C_I * (|p.1| ^ (3 * (b0c n) ^ 2 + 4) +
          |p.1| ^ ((b0c n) ^ 2 + 2) * |p.2| ^ ((n : ℝ) - 2) * |uC p.2| ^ (-(1 / 2) : ℝ) +
          |p.2| ^ (2 * (n : ℝ) - 3)) ∧
        -- `bound for dV3 φ II`
        |Real.sqrt (r p) * dV (dV (dV φ)) p| ≤
          C_I * (|p.1| ^ (3 * (b0c n) ^ 2 + 7 / 2) + |p.2| ^ ((n : ℝ) - 3) +
          |p.2| ^ ((n : ℝ) - 2) * |uC p.2| ^ (-(1 / 2) : ℝ) * |p.1| ^ ((b0c n) ^ 2 + 3 / 2)) ∧
        -- `bound for dV3 Omega II`
        |dV (dV (dV logQ)) p| ≤ C_I * (|p.1| ^ (3 * (b0c n) ^ 2 + 3) +
          |p.2| ^ ((n : ℝ) - 2) * |uC p.2| ^ (-(1 / 2) : ℝ) + |p.2| ^ ((n : ℝ) - 3) * |p.1| ^ (-(1 / 2) : ℝ)) ∧
        -- `bound for dV4 r II`
        |dV (dV (dV (dV r))) p| ≤ C_I * (|p.1| ^ (4 * (b0c n) ^ 2 + 5) +
          |p.1| ^ ((b0c n) ^ 2 + 2) * |p.2| ^ ((n : ℝ) - 2) * |uC p.2| ^ (-(1 / 2) : ℝ) + |p.2| ^ ((n : ℝ) - 3))) ∧
      (∀ p ∈ D,
        |r p+p.1/2| ≤ C_I*|p.1|^((b0c n)^2+2) ∧
        |dU r p+1/2| ≤ C_I*|p.1|^(2 : ℕ) ∧
        |dV r p-dVa p| ≤ C_I*|dVa p| *|p.1|^(2-b0alpha n)) ∧
      (let RI := B0.regionI n Λ uIn
       let thetaC := fun v =>
         let p := (uCurve (b0c n) Λ v,v)
         Real.sqrt (r (toUV n p))*partialV RI (φ ∘ toUV n) p /
           partialV RI (r ∘ toUV n) p
       let phiC := fun u => φ (u,b0VC n Λ u)
       let approx := phiA (b0c n) Λ thetaC phiC
       let psi := fun p : ℝ × ℝ => φ p-approx (p.1,b0vOfV n p.2)
       (∀ p ∈ D,
         |approx (p.1,b0vOfV n p.2)+b0c n*Real.log (-p.1)-2*b0c n*Real.log 2| ≤
           C_I*|p.1|^(2-b0alpha n) ∧
         let E := regionIIRect n (b0c n) Λ uIn p.1 p.2
         (∫ W in b0VC n Λ p.1..p.2, (partialV E psi (p.1,W))^2)+
           (∫ u' in p.1..uC p.2, ∫ W in b0VC n Λ u'..p.2,
             |u'|⁻¹*(partialV E psi (u',W))^2) ≤
               |p.1|^(2+(4*(n : ℝ)-1)/(8*(n : ℝ)^2))) ∧
       ∀ u ∈ Ico uIn 0, approx (u,Elem.b0vC n Λ u) = phiC u)) ∧
    (∀ p ∈ regionExt uIn V0,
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
            C * |p.1| ^ ((j : ℝ) * (b0c n ^ 2 + 1) - 1)))))

include hB0BG

/-- Graph node COV-BG-CONT: the entire fixed
background gives C4 on the closed-left exterior slice. The complete BG input
is retained; no separate SOL or IN51 premise is required. -/
theorem covBgCont_fromBackground_of_inputs {Vflat : ℝ}
    (hVflat : Vflat ∈ Ioo 0 V0) :
    ContDiffOn ℝ 4 (fun u => r (u,Vflat)) (Ico uIn 0) := by
  exact covBgCont_of_inputs hVflat hB0BG.1

/-- Graph node COV-BG-POS: the complete fixed
background yields the source lower bound |u|/2 on every exterior slice,
including the initial endpoint. No extra smallness threshold is used. -/
theorem covBgLowerBound_fromBackground_of_inputs {Vflat : ℝ}
    (hVflat : Vflat ∈ Ioo 0 V0) :
    ∀ u ∈ Ico uIn 0, |u| / 2 ≤ r (u,Vflat) := by
  intro u hu
  have hp : (u,Vflat) ∈ regionExt uIn V0 :=
    ⟨hu.1,hu.2,hVflat.1.le,hVflat.2.le⟩
  have hr := hB0BG.2.2.2.1.2 (u,Vflat) hp
  exact hr.2.1.trans hr.1

/-- Graph node COV-BG-POS: positivity on the
entire slice follows from the full fixed BG input, with no separate radius
or exterior-estimate premise. -/
theorem covBgPos_fromBackground_of_inputs {Vflat : ℝ}
    (hVflat : Vflat ∈ Ioo 0 V0) :
    ∀ u ∈ Ico uIn 0, 0 < r (u,Vflat) := by
  exact covBgPos_of_inputs hVflat hB0BG.2.2.2.1

/-- Graph node COV-R0: the initial radius is positive
before any target radius is quantified. The only open predecessor is the
complete BG conclusion on the selected background. -/
theorem covR0_fromBackground_of_inputs (huIn : uIn < 0) {Vflat : ℝ}
    (hVflat : Vflat ∈ Ioo 0 V0) :
    0 < r (uIn,Vflat) := by
  exact covR0_of_inputs huIn (covBgPos_fromBackground_of_inputs hB0BG hVflat)

variable (hn : 4 ≤ n) (hΛ : Λ < 0) (huIn : uIn < 0)
include hn hΛ huIn

/-- Graph node B0-MAIN:
all six source clauses hold for every positive cutoff of one fixed BG.
The whole predecessor is retained, including both quantitative tables;
SOL, EXTPOS, gauge, maximality and uniqueness are instantiated internally. -/
theorem b0Main_allCutoffs_fromBackground_of_inputs :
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
  exact b0Main_allCutoffs_of_inputs hn hΛ huIn hB0BG.1 hB0BG.2.2.1

variable {Vflat : ℝ} (hVflat : Vflat ∈ Ioc 0 V0)
include hVflat

/-- Graph node B0-CLASS-a#a4-centre-points-see-Cinf:
derive the full source conclusion from the entire fixed BG predecessor,
for the same fields and datum. No additional analytic input is assumed. -/
theorem b0ClassA4_fromBackground_of_inputs :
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
  exact b0ClassA4_of_inputs hn hΛ huIn hVflat hB0BG.1 hB0BG.2.2.1

/-- Graph node B0-CLASS-a#a5-C3-on-all-D:
derive the full source conclusion from the entire fixed BG predecessor,
for the same fields and datum. No additional analytic input is assumed. -/
theorem b0ClassA5_fromBackground_of_inputs :
    let D := gaugeD (gaugeF uIn r Vflat / 2) (gaugeF uIn r 0)
    ContDiffOn ℝ 3 (gaugeLapse n uIn V0 Ω2 r) D ∧
    ContDiffOn ℝ 4 (gaugeRadius n uIn V0 r) D ∧
    ContDiffOn ℝ 3 (gaugeScalar n uIn V0 r φ) D := by
  exact b0ClassA5_of_inputs hn hΛ huIn hVflat hB0BG.1 hB0BG.2.2.1

/-- Graph node B0-CLASS-a:
derive the full source conclusion from the entire fixed BG predecessor,
for the same fields and datum. No additional analytic input is assumed. -/
theorem b0ClassA_fromBackground_of_inputs :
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
  exact b0ClassA_of_inputs hn hΛ huIn hVflat hB0BG.1 hB0BG.2.2.1

/-- Graph node B0-NOTRAP:
derive the full source conclusion from the entire fixed BG predecessor,
for the same fields and datum. No additional analytic input is assumed. -/
theorem b0Notrap_fromBackground_of_inputs :
    let D := gaugeD (gaugeF uIn r Vflat / 2) (gaugeF uIn r 0)
    ∀ p ∈ D, 0 < partialV D (gaugeRadius n uIn V0 r) p := by
  exact b0Notrap_of_inputs hn hΛ huIn hVflat hB0BG.1 hB0BG.2.2.1

/-- Graph node B0-NOTRAP:
derive the full source conclusion from the entire fixed BG predecessor,
for the same fields and datum. No additional analytic input is assumed. -/
theorem b0Notrap_noTrappedCircle_fromBackground_of_inputs :
    let D := gaugeD (gaugeF uIn r Vflat / 2) (gaugeF uIn r 0)
    ¬ HasTrappedCircle D (gaugeRadius n uIn V0 r) := by
  exact b0Notrap_noTrappedCircle_of_inputs hn hΛ huIn hVflat hB0BG.1 hB0BG.2.2.1

/-- Graph node B0-MAIN:
derive the full source conclusion from the entire fixed BG predecessor,
for the same fields and datum. No additional analytic input is assumed. -/
theorem b0Main_locallyNaked_fromBackground_of_inputs :
    let rIn := gaugeF uIn r Vflat / 2
    let D := gaugeD rIn (gaugeF uIn r 0)
    IsLocallyNaked rIn D (gaugeRadius n uIn V0 r) := by
  exact b0Main_locallyNaked_of_inputs hn hΛ huIn hVflat hB0BG.1 hB0BG.2.2.1

end

end CriticalCollapse.B0ChainC
