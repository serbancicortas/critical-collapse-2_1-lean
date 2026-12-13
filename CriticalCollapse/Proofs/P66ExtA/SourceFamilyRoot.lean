module

public import CriticalCollapse.Proofs.P66ExtA.ExteriorAssembly
public import CriticalCollapse.Proofs.P66ExtA.ApplicationContracts
public import CriticalCollapse.Proofs.P66ExtA.Difference
public import CriticalCollapse.Proofs.P66ExtA.UniformSmallness

@[expose] public section
namespace CriticalCollapse.P66ExtA
open Set Geom LocRi191 C3xCont212

/-- Graph node P:exterior-region-epsilon-proposition (TeX L.2779–2849):
full natural-width existence, the prescribed actual strip/outgoing data,
all double-null and Bondi C3 rows, all four C1 differences, all six Bondi
C2 difference families and incoming same-radius C2 convergence.
The complete P66-APP E/A/P/BS3/N/TOP output is a named predecessor;
the other named predecessors retain their complete conclusions. The
coordinate is the actual source integral with the actual u_epsilon,
and the outgoing lapse datum has exactly the prescribed logarithmic
shift. Constants precede epsilon; the size constant precedes the cone.
This is a conditional exterior-family export. Instantiating its source
suppliers and identifying the rectangle development with Definition 6.2
remain explicit obligations. -/
theorem exteriorRegionEpsilonProposition_from_full_source_contracts
    : ∀ {q α Λ η CH CP CT CA CB CD : ℝ},
    0 < CH → 0 ≤ CP → 0 ≤ CT → 0 ≤ CA → 0 < CB → 0 < CD → 0 ≤ η →
    ∃ CS > 0, ∀ (a V₀ VSharp ε₀ CI U δ₁ δ₂ : ℝ),
    -1 ≤ a → VSharp ∈ Ioc (0 : ℝ) V₀ → 0 < ε₀ → 0 < CI →
    ∀ (D : ℝ → Set (ℝ × ℝ)) (Ω r φ : ℝ → ℝ × ℝ → ℝ)
      (Dbg : Set (ℝ × ℝ)) (Ωbg rbg φbg : ℝ × ℝ → ℝ)
      (Ωstrip rstrip φstrip : ℝ → ℝ × ℝ → ℝ),
    let b := fun ε => Elem.uEps ε
    let F := fun ε v => ∫ t in (0 : ℝ)..v,
      (2*|b ε|^q/Gt36.bondiGamma Dbg Ωbg rbg (b ε,t))^(ε*(2-ε))
    let width := fun ε => F ε V₀
    let inv := fun ε => Function.invFunOn (F ε) (Icc 0 V₀)
    let XB := fun ε u => (rstrip ε (u,0),Real.log (Ωstrip ε (u,0)),φstrip ε (u,0))
    let XL := fun ε w => (rbg (b ε,inv ε w),
      -ε*q*(2-ε)*Real.log |b ε|+Real.log (Ωbg (b ε,inv ε w)),
      (1-ε)*φbg (b ε,inv ε w))
    let Dev := fun ε => BackwardDevelopment 2 Λ
      (exteriorRectangle a (b ε) (width ε)) (dataR a (b ε) 0 (width ε)) ∅ (fun _ => 0)
      (fun p => Real.exp (rectangleDatum (b ε) (XB ε) (XL ε) p).2.1)
      (fun p => (rectangleDatum (b ε) (XB ε) (XL ε) p).1)
      (fun p => (rectangleDatum (b ε) (XB ε) (XL ε) p).2.2)
    ∀ (_hP66App : 0 < U ∧ U ≤ 1 ∧ ∀ ε ∈ Ioo 0 ε₀,
      a < b ε ∧ b ε < 0 ∧ 0 < width ε ∧ width ε ≤ 1 ∧
      exteriorRectangle a (b ε) (width ε) ⊆ D ε ∧
      (∃ d : Dev ε, IsMaximalBackwardDevelopment d ∧
        d.domain = exteriorRectangle a (b ε) (width ε) ∧
        EqOn d.lapse (Ω ε) d.domain ∧ EqOn d.radius (r ε) d.domain ∧
        EqOn d.scalar (φ ε) d.domain) ∧
      IsDoubleNullSolution 3 Λ (D ε) (Ω ε) (r ε) (φ ε) ∧
      (EqOn (Ω ε)
          (fun p => Real.exp (rectangleDatum (b ε) (XB ε) (XL ε) p).2.1)
          (dataR a (b ε) 0 (width ε)) ∧
        EqOn (r ε) (fun p => (rectangleDatum (b ε) (XB ε) (XL ε) p).1)
          (dataR a (b ε) 0 (width ε)) ∧
        EqOn (φ ε) (fun p => (rectangleDatum (b ε) (XB ε) (XL ε) p).2.2)
          (dataR a (b ε) 0 (width ε))) ∧
      (∀ p ∈ exteriorRectangle a (b ε) (width ε),
        (2 * CH)⁻¹ * |p.1| ^ (q+2) ≤ partialV ((D ε)) (r ε) p ∧
        partialV ((D ε)) (r ε) p ≤ 2 * CH * |p.1| ^ (q+2) ∧
        (2 * CH)⁻¹ * |p.1| ≤ (r ε) p ∧ (r ε) p ≤ 2 * CH * |p.1| ∧
        (2 * CH)⁻¹ ≤ -partialU ((D ε)) (r ε) p ∧
        -partialU ((D ε)) (r ε) p ≤ 2 * CH ∧
        (∀ m ∈ Icc (1 : ℕ) 3,
          |((partialV ((D ε)))^[m] (r ε)) p| ≤
            CP * |p.1| ^ ((m : ℝ)*(q+1)+1)) ∧
        (∀ i ≤ 1,
          |((partialV ((D ε)))^[i] (r ε)) p -
            ((partialV ((D ε)))^[i] (r ε)) (p.1,0)| ≤
              CP * p.2 * |p.1| ^ (((i : ℝ)+1)*(q+1)+1)) ∧
        (2 * CH)⁻¹ * |p.1| ^ q ≤ (Ω ε) p ∧ (Ω ε) p ≤ 2 * CH * |p.1| ^ q ∧
        (∀ j ∈ Icc (1 : ℕ) 2,
          |((partialV ((D ε)))^[j] (fun p => Real.log ((Ω ε) p))) p| ≤
            CP * |p.1| ^ ((j : ℝ)*(q+1))) ∧
        (∀ j ∈ Icc (1 : ℕ) 2,
          |((partialV ((D ε)))^[j] (φ ε)) p| ≤
            CP * |p.1| ^ ((j : ℝ)*(q+1))) ∧
        |partialU ((D ε)) (φ ε) p| ≤ CP * |p.1| ^ (-1 : ℝ) ∧
        (∀ i ≤ 1,
          |partialU ((D ε))
              ((partialV ((D ε)))^[i] (φ ε)) p -
            partialU ((D ε))
              ((partialV ((D ε)))^[i] (φ ε)) (p.1,0)| ≤
                CP * p.2 * |p.1| ^ (((i : ℝ)+1)*(q+1)-1)) ∧
        (∀ i ≤ 1,
          |partialU ((D ε))
              ((partialV ((D ε)))^[i] (r ε)) p -
            partialU ((D ε))
              ((partialV ((D ε)))^[i] (r ε)) (p.1,0)| ≤
                CP * p.2 * |p.1| ^ (((i : ℝ)+1)*(q+1)))) ∧
      (IsDoubleNullSolution 3 Λ ((D ε)) (Ω ε) (r ε) (φ ε) ∧
      ∀ p ∈ exteriorRectangle a (b ε) (width ε),
        |((partialV ((D ε)))^[3] (φ ε)) p| ≤ CT * |p.1| ^ (3*(q+1)) ∧
        |((partialV ((D ε)))^[3] (fun p => Real.log ((Ω ε) p))) p| ≤
          CT * |p.1| ^ (3*(q+1)) ∧
        |((partialV ((D ε)))^[4] (r ε)) p| ≤ CT * |p.1| ^ (4*(q+1)+1) ∧
        |partialU ((D ε))
          ((partialV ((D ε)))^[2] (φ ε)) p| ≤ CT * |p.1| ^ (2*(q+1)-1)) ∧
      (∀ p ∈ exteriorRectangle a (b ε) (width ε),
        |r ε p+p.1/2| ≤ CA*|p.1|^(q+2) ∧
        |partialU (D ε) (r ε) p+1/2| ≤ CA*|p.1|^(q+1)) ∧
      (∀ j, ∀ p ∈ exteriorRectangle a (b ε) (width ε),
        exteriorBootstrapQ (D ε) (Ω ε) (r ε) (φ ε) (q+1) δ₁ δ₂ (b ε) j p ≤ 1/2) ∧
      (∀ G, IsCompact G → IsBPast (exteriorRectangle a (b ε) (width ε)) G →
        G ⊆ exteriorRectangle a (b ε) (width ε) →
        (∀ j, ∀ p ∈ G,
          exteriorBootstrapQ (D ε) (Ω ε) (r ε) (φ ε) (q+1) δ₁ δ₂ (b ε) j p ≤ 1) →
        ∀ p ∈ G, (2*CH)⁻¹*|b ε| ≤ r ε p ∧
          (2*CH)⁻¹*|b ε|^(q+2) ≤ partialV (D ε) (r ε) p ∧ Ω ε p ≤ 2*CH) ∧
      (∀ j, ContinuousOn
        (exteriorBootstrapQ (D ε) (Ω ε) (r ε) (φ ε) (q+1) δ₁ δ₂ (b ε) j)
        (exteriorRectangle a (b ε) (width ε))) ∧
      (∀ p ∈ exteriorRectangle a (b ε) (width ε), ∃ M ≥ 0,
        ∀ z ∈ exteriorRectangle p.1 (b ε) p.2,
          |((partialV (D ε))^[2] (exteriorRenormalized (D ε) (φ ε))) z| ≤ M*z.2))
    (_hCommonRectangle : ∀ ε ∈ Ioo 0 ε₀,
      (exteriorRectangle a (b ε) VSharp ⊆ Dbg ∩ D ε) ∧
      MapsTo (inv ε) (Icc 0 VSharp) (Icc 0 V₀) ∧ VSharp ≤ width ε)
    (_hBondiC3 : ∀ ε ∈ Ioo 0 ε₀,
      let Q := D ε
      let Γ := Gt36.bondiGamma Q (Ω ε) (r ε)
      let G := Gt36.bondiGammabar Q (r ε)
      let N := partialU Q (φ ε)
      (∀ u ∈ Icc a (b ε),
        let J := (fun v => r ε (u,v)) '' BondiConv2.fixedUSlice Q u
        ContDiffOn ℝ 3 (exteriorBondiRadialAt Q (r ε) Γ 0 u) J ∧
        ContDiffOn ℝ 3 (exteriorBondiRadialAt Q (r ε) G 0 u) J ∧
        ContDiffOn ℝ 3 (exteriorBondiRadialAt Q (r ε) (φ ε) 0 u) J ∧
        ContDiffOn ℝ 3 (exteriorBondiRadialAt Q (r ε) N 0 u) J) ∧
      ∀ p ∈ exteriorRectangle a (b ε) (width ε),
        CB⁻¹*|p.1|^(-2 : ℝ) ≤ Γ p ∧ Γ p ≤ CB*|p.1|^(-2 : ℝ) ∧
        (∀ j ∈ Icc (1 : ℕ) 3,
          |exteriorBondiRadialAt Q (r ε) Γ j p.1 (r ε p)| ≤ CB*|p.1|^(-2-(j : ℝ))) ∧
        |G p| ≤ CB ∧
        (∀ j ∈ Icc (1 : ℕ) 3,
          |exteriorBondiRadialAt Q (r ε) G j p.1 (r ε p)| ≤ CB*|p.1|^(-(j : ℝ))) ∧
        (∀ j ∈ Icc (1 : ℕ) 3,
          |exteriorBondiRadialAt Q (r ε) (φ ε) j p.1 (r ε p)| ≤ CB*|p.1|^(-(j : ℝ))) ∧
        |N p| ≤ CB*|p.1|^(-1 : ℝ) ∧
        (∀ j ∈ Icc (1 : ℕ) 3,
          |exteriorBondiRadialAt Q (r ε) N j p.1 (r ε p)| ≤ CB*|p.1|^(-1-(j : ℝ))))
    (_hExtC1 : ∀ ε ∈ Ioo 0 ε₀,
      ∀ p ∈ exteriorRectangle a (b ε) VSharp,
        |r ε p-rbg p| ≤ CD*ε*|p.1|^(q+2-η) ∧
        |partialU (D ε) (r ε) p-partialU Dbg rbg p| ≤
          CD*ε*(|p.1|^(2-η)+p.2*|p.1|^(q+1-η)) ∧
        |partialU (D ε) (φ ε) p-(1-ε)*partialU Dbg φbg p| ≤ CD*ε*|p.1|^(1-α-η) ∧
        |partialV (D ε) (φ ε) p-(1-ε)*partialV Dbg φbg p| ≤ CD*ε*|p.1|^(q+1-η))
    (_hExtBD2 : ∀ ε ∈ Ioo 0 ε₀,
      let Q := D ε
      let Γ := Gt36.bondiGamma Q (Ω ε) (r ε)
      let Γ₀ := Gt36.bondiGamma Dbg Ωbg rbg
      let G := Gt36.bondiGammabar Q (r ε)
      let G₀ := Gt36.bondiGammabar Dbg rbg
      let N := partialU Q (φ ε)
      let N₀ := partialU Dbg φbg
      ∀ p ∈ exteriorRectangle a (b ε) VSharp,
        (∀ i ≤ 2,
          |exteriorBondiRadialAt Q (r ε) Γ i p.1 (r ε p)-
            exteriorBondiRadialAt Dbg rbg Γ₀ i p.1 (rbg p)| ≤ CD*ε*|p.1|^(-2-(i : ℝ)-η)) ∧
        |G p-G₀ p| ≤ CD*ε*(|p.1|^(2-η)+p.2*|p.1|^(q+1-η)) ∧
        (∀ j ∈ Icc (1 : ℕ) 2,
          |exteriorBondiRadialAt Q (r ε) G j p.1 (r ε p)-
            exteriorBondiRadialAt Dbg rbg G₀ j p.1 (rbg p)| ≤ CD*ε*|p.1|^(-(j : ℝ)-η)) ∧
        (∀ j ∈ Icc (1 : ℕ) 2,
          |exteriorBondiRadialAt Q (r ε) (φ ε) j p.1 (r ε p)-
            (1-ε)*exteriorBondiRadialAt Dbg rbg φbg j p.1 (rbg p)| ≤ CD*ε*|p.1|^(-(j : ℝ)-η)) ∧
        |N p-(1-ε)*N₀ p| ≤ CD*ε*|p.1|^(1-α-η) ∧
        |exteriorBondiRadialAt Q (r ε) N 1 p.1 (r ε p)-
          (1-ε)*exteriorBondiRadialAt Dbg rbg N₀ 1 p.1 (rbg p)| ≤ CD*ε*|p.1|^(-2-η))
    (_hBnasMCInExt : ∀ ε ∈ Ioo 0 ε₀,
      (∀ w ∈ Icc 0 VSharp, ∃ v, (a,v) ∈ Dbg ∧ r ε (a,w) = rbg (a,v)) ∧
      (∀ w v, w ∈ Icc 0 VSharp → (a,v) ∈ Dbg → r ε (a,w) = rbg (a,v) →
        ∀ i ≤ 2,
          |exteriorBondiRadialAt (D ε) (r ε) (φ ε) i a (r ε (a,w))-
            exteriorBondiRadialAt Dbg rbg φbg i a (r ε (a,w))| ≤ CI*ε)),
    VSharp ∈ Ioc (0 : ℝ) V₀ ∧ ∃ δ > 0, ∀ ε ∈ Ioo 0 δ,
      (∃ d : Dev ε, IsMaximalBackwardDevelopment d ∧
        d.domain = exteriorRectangle a (b ε) (width ε) ∧
        EqOn d.lapse (Ω ε) d.domain ∧ EqOn d.radius (r ε) d.domain ∧
        EqOn d.scalar (φ ε) d.domain) ∧
      (EqOn (Ω ε)
          (fun p => Real.exp (rectangleDatum (b ε) (XB ε) (XL ε) p).2.1)
          (dataR a (b ε) 0 (width ε)) ∧
        EqOn (r ε) (fun p => (rectangleDatum (b ε) (XB ε) (XL ε) p).1)
          (dataR a (b ε) 0 (width ε)) ∧
        EqOn (φ ε) (fun p => (rectangleDatum (b ε) (XB ε) (XL ε) p).2.2)
          (dataR a (b ε) 0 (width ε))) ∧
      MapsTo (inv ε) (Icc 0 VSharp) (Icc 0 V₀) ∧
      (a < b ε ∧ b ε < 0 ∧ 0 < width ε ∧ VSharp ≤ width ε ∧
      exteriorRectangle a (b ε) (width ε) ⊆ D ε ∧ exteriorRectangle a (b ε) VSharp ⊆ Dbg) ∧
      (IsDoubleNullSolution 3 Λ (D ε) (Ω ε) (r ε) (φ ε) ∧
      ∀ p ∈ exteriorRectangle a (b ε) (width ε),
        |(r ε) p + p.1/2| ≤ CS * |p.1| ^ (q+2) ∧
        |partialU (D ε) (r ε) p + 1/2| ≤ CS * |p.1| ^ (q+1) ∧
        CS⁻¹ * |p.1| ^ (q+2) ≤ partialV (D ε) (r ε) p ∧
        partialV (D ε) (r ε) p ≤ CS * |p.1| ^ (q+2) ∧
        (∀ i ≤ 4, |((partialV (D ε))^[i] (r ε)) p| ≤
          CS * |p.1| ^ ((i : ℝ)*(q+1)+1)) ∧
        CS⁻¹ * |p.1| ^ q ≤ (Ω ε) p ∧ (Ω ε) p ≤ CS * |p.1| ^ q ∧
        (∀ j ∈ Icc (1 : ℕ) 3,
          |((partialV (D ε))^[j] (fun p => Real.log ((Ω ε) p))) p| ≤
            CS * |p.1| ^ ((j : ℝ)*(q+1))) ∧
        (∀ j ∈ Icc (1 : ℕ) 3,
          |((partialV (D ε))^[j] (φ ε)) p| ≤
            CS * |p.1| ^ ((j : ℝ)*(q+1))) ∧
        |partialU (D ε) (φ ε) p| ≤ CS * |p.1| ^ (-1 : ℝ)) ∧
      (let Q := D ε
      let Γ := Gt36.bondiGamma Q (Ω ε) (r ε)
      let G := Gt36.bondiGammabar Q (r ε)
      let N := partialU Q (φ ε)
      (∀ u ∈ Icc a (b ε),
        let J := (fun v => r ε (u,v)) '' BondiConv2.fixedUSlice Q u
        ContDiffOn ℝ 3 (exteriorBondiRadialAt Q (r ε) Γ 0 u) J ∧
        ContDiffOn ℝ 3 (exteriorBondiRadialAt Q (r ε) G 0 u) J ∧
        ContDiffOn ℝ 3 (exteriorBondiRadialAt Q (r ε) (φ ε) 0 u) J ∧
        ContDiffOn ℝ 3 (exteriorBondiRadialAt Q (r ε) N 0 u) J) ∧
      ∀ p ∈ exteriorRectangle a (b ε) (width ε),
        CB⁻¹*|p.1|^(-2 : ℝ) ≤ Γ p ∧ Γ p ≤ CB*|p.1|^(-2 : ℝ) ∧
        (∀ j ∈ Icc (1 : ℕ) 3,
          |exteriorBondiRadialAt Q (r ε) Γ j p.1 (r ε p)| ≤ CB*|p.1|^(-2-(j : ℝ))) ∧
        |G p| ≤ CB ∧
        (∀ j ∈ Icc (1 : ℕ) 3,
          |exteriorBondiRadialAt Q (r ε) G j p.1 (r ε p)| ≤ CB*|p.1|^(-(j : ℝ))) ∧
        (∀ j ∈ Icc (1 : ℕ) 3,
          |exteriorBondiRadialAt Q (r ε) (φ ε) j p.1 (r ε p)| ≤ CB*|p.1|^(-(j : ℝ))) ∧
        |N p| ≤ CB*|p.1|^(-1 : ℝ) ∧
        (∀ j ∈ Icc (1 : ℕ) 3,
          |exteriorBondiRadialAt Q (r ε) N j p.1 (r ε p)| ≤ CB*|p.1|^(-1-(j : ℝ)))) ∧
      (∀ p ∈ exteriorRectangle a (b ε) VSharp,
        |r ε p-rbg p| ≤ CD*ε*|p.1|^(q+2-2*η) ∧
        |partialU (D ε) (r ε) p-partialU Dbg rbg p| ≤
          CD*ε*(|p.1|^(2-2*η)+p.2*|p.1|^(q+1-2*η)) ∧
        |partialU (D ε) (φ ε) p-(1-ε)*partialU Dbg φbg p| ≤ CD*ε*|p.1|^(1-α-2*η) ∧
        |partialV (D ε) (φ ε) p-(1-ε)*partialV Dbg φbg p| ≤ CD*ε*|p.1|^(q+1-2*η)) ∧
      (let Q := D ε
      let Γ := Gt36.bondiGamma Q (Ω ε) (r ε)
      let Γ₀ := Gt36.bondiGamma Dbg Ωbg rbg
      let G := Gt36.bondiGammabar Q (r ε)
      let G₀ := Gt36.bondiGammabar Dbg rbg
      let N := partialU Q (φ ε)
      let N₀ := partialU Dbg φbg
      ∀ p ∈ exteriorRectangle a (b ε) VSharp,
        (∀ i ≤ 2,
          |exteriorBondiRadialAt Q (r ε) Γ i p.1 (r ε p)-
            exteriorBondiRadialAt Dbg rbg Γ₀ i p.1 (rbg p)| ≤ CD*ε*|p.1|^(-2-(i : ℝ)-2*η)) ∧
        |G p-G₀ p| ≤ CD*ε*(|p.1|^(2-2*η)+p.2*|p.1|^(q+1-2*η)) ∧
        (∀ j ∈ Icc (1 : ℕ) 2,
          |exteriorBondiRadialAt Q (r ε) G j p.1 (r ε p)-
            exteriorBondiRadialAt Dbg rbg G₀ j p.1 (rbg p)| ≤ CD*ε*|p.1|^(-(j : ℝ)-2*η)) ∧
        (∀ j ∈ Icc (1 : ℕ) 2,
          |exteriorBondiRadialAt Q (r ε) (φ ε) j p.1 (r ε p)-
            (1-ε)*exteriorBondiRadialAt Dbg rbg φbg j p.1 (rbg p)| ≤ CD*ε*|p.1|^(-(j : ℝ)-2*η)) ∧
        |N p-(1-ε)*N₀ p| ≤ CD*ε*|p.1|^(1-α-2*η) ∧
        |exteriorBondiRadialAt Q (r ε) N 1 p.1 (r ε p)-
          (1-ε)*exteriorBondiRadialAt Dbg rbg N₀ 1 p.1 (rbg p)| ≤ CD*ε*|p.1|^(-2-2*η)) ∧
      ((∀ w ∈ Icc 0 VSharp, ∃ v, (a,v) ∈ Dbg ∧ r ε (a,w) = rbg (a,v)) ∧
      (∀ w v, w ∈ Icc 0 VSharp → (a,v) ∈ Dbg → r ε (a,w) = rbg (a,v) →
        ∀ i ≤ 2,
          |exteriorBondiRadialAt (D ε) (r ε) (φ ε) i a (r ε (a,w))-
            exteriorBondiRadialAt Dbg rbg φbg i a (r ε (a,w))| ≤ CI*ε)) := by
  intro q α Λ η CH CP CT CA CB CD hCH hCP hCT hCA hCB hCD hη
  let CS := 2*CH+CP+CT+CA+1
  have hCS : 0 < CS := by dsimp [CS]; linarith
  have hHC : 2*CH ≤ CS := by dsimp [CS]; linarith
  have hPC : CP ≤ CS := by dsimp [CS]; linarith
  have hTC : CT ≤ CS := by dsimp [CS]; linarith
  have hAC : CA ≤ CS := by dsimp [CS]; linarith
  have hInv : CS⁻¹ ≤ (2*CH)⁻¹ := (inv_le_inv₀ hCS (by positivity)).mpr hHC
  refine ⟨CS,hCS,?_⟩
  intro a V₀ VSharp ε₀ CI U δ₁ δ₂ ha hSharp hε₀ hCI D Ω r φ Dbg Ωbg rbg φbg Ωstrip rstrip φstrip
  dsimp only
  intro hApp hCommon hBondi hC1 hBD hCin
  refine ⟨hSharp,ε₀,hε₀,?_⟩
  intro ε hε
  have he0 : 0 < ε := hε.1
  obtain ⟨hab,hb,hW,hW1,hDomain,hExist,hSol,hData,hPoints,hTop,hAsym,hA,hBS,hN,hRate⟩ := hApp.2.2 ε hε
  let b := fun ε => Elem.uEps ε
  let F := fun ε v => ∫ t in (0 : ℝ)..v,
    (2*|b ε|^q/Gt36.bondiGamma Dbg Ωbg rbg (b ε,t))^(ε*(2-ε))
  let width := fun ε => F ε V₀
  have mono {z x A : ℝ} (hh : |z| ≤ A*x) (hA : A ≤ CS) (hx : 0 ≤ x) :
      |z| ≤ CS*x := hh.trans (mul_le_mul_of_nonneg_right hA hx)
  refine ⟨hExist,hData,(hCommon ε hε).2.1,?_,?_,hBondi ε hε,?_,?_,hCin ε hε⟩
  · exact ⟨hab,hb,hW,(hCommon ε hε).2.2,hDomain,
      fun p hp => ((hCommon ε hε).1 hp).1⟩
  · refine ⟨hSol,?_⟩
    intro p hp
    obtain ⟨hvL,hvU,hrL,hrU,huL,huU,hrRows,hrDiff,hΩL,hΩU,hω,hφ,hφu,hmφ,hmr⟩ := hPoints p hp
    refine ⟨mono (hAsym p hp).1 hAC (by positivity),mono (hAsym p hp).2 hAC (by positivity),
      (mul_le_mul_of_nonneg_right hInv (by positivity)).trans hvL,
      hvU.trans (mul_le_mul_of_nonneg_right hHC (by positivity)),?_,
      (mul_le_mul_of_nonneg_right hInv (by positivity)).trans hΩL,
      hΩU.trans (mul_le_mul_of_nonneg_right hHC (by positivity)),?_,?_,
      mono hφu hPC (by positivity)⟩
    · intro i hi
      by_cases hi0 : i = 0
      · subst i
        have hr0 : 0 ≤ r ε p := (by positivity : 0 ≤ (2*CH)⁻¹*|p.1|).trans hrL
        simpa only [Function.iterate_zero,id_eq,Nat.cast_zero,zero_mul,zero_add,
          Real.rpow_one,abs_of_nonneg hr0] using
          hrU.trans (mul_le_mul_of_nonneg_right hHC (abs_nonneg p.1))
      · by_cases hi4 : i = 4
        · subst i
          exact mono (hTop.2 p hp).2.2.1 hTC (by positivity)
        · exact mono (hrRows i ⟨by omega,by omega⟩) hPC (by positivity)
    · intro j hj
      have hjhi := hj.2
      by_cases hj3 : j = 3
      · subst j
        exact mono (hTop.2 p hp).2.1 hTC (by positivity)
      · exact mono (hω j ⟨hj.1,by omega⟩) hPC (by positivity)
    · intro j hj
      have hjhi := hj.2
      by_cases hj3 : j = 3
      · subst j
        exact mono (hTop.2 p hp).1 hTC (by positivity)
      · exact mono (hφ j ⟨hj.1,by omega⟩) hPC (by positivity)
  · intro p hp
    have hu : p.1 < 0 := hp.1.2.trans_lt hb
    have hu1 : -1 ≤ p.1 := ha.trans hp.1.1
    have ht (s : ℝ) : |p.1|^(s-η) ≤ |p.1|^(s-2*η) := loss_weaken hu hu1 hη
    have hCoef : 0 ≤ CD*ε := by positivity
    obtain ⟨hr,hru,hfu,hfv⟩ := hC1 ε hε p hp
    refine ⟨hr.trans (mul_le_mul_of_nonneg_left (ht (q+2)) hCoef),?_,
      hfu.trans (mul_le_mul_of_nonneg_left (ht (1-α)) hCoef),
      hfv.trans (mul_le_mul_of_nonneg_left (ht (q+1)) hCoef)⟩
    exact hru.trans (mul_le_mul_of_nonneg_left
      (add_le_add (ht 2) (mul_le_mul_of_nonneg_left (ht (q+1)) hp.2.1)) hCoef)
  · intro p hp
    have hu : p.1 < 0 := hp.1.2.trans_lt hb
    have hu1 : -1 ≤ p.1 := ha.trans hp.1.1
    have ht (s : ℝ) : |p.1|^(s-η) ≤ |p.1|^(s-2*η) := loss_weaken hu hu1 hη
    have hCoef : 0 ≤ CD*ε := by positivity
    obtain ⟨hΓ,hG,hGr,hφr,hNφ,hNr⟩ := hBD ε hε p hp
    refine ⟨?_,?_,?_,?_,hNφ.trans (mul_le_mul_of_nonneg_left (ht (1-α)) hCoef),
      hNr.trans (mul_le_mul_of_nonneg_left (ht (-2)) hCoef)⟩
    · intro i hi
      exact (hΓ i hi).trans (mul_le_mul_of_nonneg_left (ht (-2-(i : ℝ))) hCoef)
    · exact hG.trans (mul_le_mul_of_nonneg_left
        (add_le_add (ht 2) (mul_le_mul_of_nonneg_left (ht (q+1)) hp.2.1)) hCoef)
    · intro j hj
      exact (hGr j hj).trans (mul_le_mul_of_nonneg_left (ht (-(j : ℝ))) hCoef)
    · intro j hj
      exact (hφr j hj).trans (mul_le_mul_of_nonneg_left (ht (-(j : ℝ))) hCoef)

end CriticalCollapse.P66ExtA
