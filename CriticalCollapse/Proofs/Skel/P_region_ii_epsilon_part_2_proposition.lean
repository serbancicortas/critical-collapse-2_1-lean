module

public import CriticalCollapse.Proofs.Prio12.Strip2PrescribedSourceRun
public import CriticalCollapse.Proofs.CondP_region_i_epsilon_proposition.FrozenCarriers
public import CriticalCollapse.Proofs.BdFam.Families
public import CriticalCollapse.Proofs.BondiConv2.Formulas
public import CriticalCollapse.Proofs.RiiEps.BackgroundClosed

@[expose] public section

namespace CriticalCollapse.Skel

open Set B0 B0x287 BdFam DoubleNull Elem Eps290 GammaCe Gcc258 Geom Gt36 LocRi191
  NCData Rrx294 RrChainA RrChainC RrChainD
open scoped ContDiff

set_option autoImplicit false

/-- Proposition 6.5 on the prescribed mixed development, with the printed
pointwise and Bondi estimates and the reviewed closed-strip jets. -/
def P_region_ii_epsilon_part_2_proposition : Prop :=
  ∀ (n : ℕ), 4 ≤ n → ∀ (Λ : ℝ), Λ < 0 →
    let c := b0c n
    let α := alphaC c
    let a₀ := c^2
    let m := (n : ℝ)
    ∀ η ∈ Ioc (0 : ℝ) (min (1 / (4 * m)) ((2 - α) / 40)),
    ∀ Cbg > (0 : ℝ),
    ∃ U > 0, U ≤ 1 ∧
    ∃ ε₅ > 0, ε₅ ≤ 1 / (200 * m^2) ∧
    ∃ C ≥ (1 : ℝ), ∃ CJ > 0,
    ∀ uIn ∈ Ico (-U) 0, ∃ C_in > 0,
    ∀ V₀ ∈ Ioc (0 : ℝ) 1,
    ∃ εIn > 0, εIn ≤ min ε₅ (eps1 uIn) ∧
    ∀ Ωb rb φb : ℝ × ℝ → ℝ,
    let DB := b0P n uIn V₀
    IsSection3to5Background n c Λ uIn V₀ Cbg
      (paperLapse n Ωb) (rb ∘ toUV n) (φb ∘ toUV n) Ωb rb φb →
    IsDoubleNullSolution 3 Λ DB Ωb rb φb →
    ∀ ε ∈ Ioo 0 εIn,
    let t := uEps ε
    let v := epsilonSeam c Λ ε
    let Vε := epsilonVSeam n c Λ ε
    let L := b0VGamma n t
    let a := phiCenterLog (cEps c ε)
    ∃ K J O G : ℝ → ℝ, ∃ XL : ℝ → ℝ × ℝ × ℝ,
    let X := K V₀
    ∃ d : BackwardDevelopment 3 Λ (kM uIn t X) (dataM uIn t X) centerLine a
      (fun p => Real.exp (mixedDatum t a XL p).2.1)
      (fun p => (mixedDatum t a XL p).1) (fun p => (mixedDatum t a XL p).2.2),
    IsMaximalBackwardDevelopment d ∧
    (∀ V, HasDerivAt K (J V) V ∧ 0 < J V) ∧
    EqOn K (GammaCe.inverseOutgoingChart n) (Icc L (b0VC n Λ t)) ∧
    IsIncrDiffeoOn 4 K (Function.invFunOn K (Icc L V₀)) (Icc L V₀) (Icc t X) ∧
    (∃ ηMixed > 0, MixedData 3 Λ uIn t X ηMixed a XL d.lapse d.radius d.scalar) ∧
    (∀ V ∈ Icc L V₀,
      d.radius (t,K V) = rb (t,V) ∧ d.lapse (t,K V)*J V = G V ∧
      d.scalar (t,K V) = (1-ε)*φb (t,V)) ∧
    (∀ V ∈ Ico L 0,
      G V = 2*(n:ℝ)*|V|^((2*n-1:ℕ):ℝ)*O (GammaCe.inverseOutgoingChart n V)) ∧
    ContDiffOn ℝ ∞ O (Ico t 0) ∧ (∀ x ∈ Ico t 0, 0 < O x) ∧ O t = 1 ∧
    (∀ x ∈ Ico t 0, HasDerivWithinAt (fun s => Real.log (O s))
      (interiorLapseCoefficient t ε (fun s => rb (t,b0Vchart n s))
        (fun s => φb (t,b0Vchart n s)) x) (Ico t 0) x) ∧
    ∃ D : NonCollapsingInteriorData t ε Λ,
    ∃ E : NonCollapsingExteriorData D v Vε V₀,
    D.domain = b0D uIn ∧ D.OmegaSq = paperLapse n Ωb ∧
    D.radius = rb ∘ toUV n ∧ D.phi = φb ∘ toUV n ∧
    E.domain = DB ∧ E.OmegaSq = Ωb ∧ E.radius = rb ∧ E.phi = φb ∧
    (∀ V ∈ Icc Vε V₀, E.OmegaEpsSq (t, V) = d.lapse (t, K V) * J V) ∧
    let B := strip2 uIn t Vε
    let map := fun p : ℝ × ℝ => (p.1, K p.2)
    let Ω := fun p : ℝ × ℝ => d.lapse (map p) * derivWithin K (Icc Vε 0) p.2
    let R := d.radius ∘ map
    let P := d.scalar ∘ map
    let T := |t|
    let γ := fun V => Gt36.bondiGamma DB Ωb rb (t, V)
    let χ := tildeV ε a₀ T γ
    let Wε := χ Vε
    let inv := Function.invFunOn χ (Icc Vε 0)
    let S₂ := strip2 uIn t Wε
    let changeCoord := fun p : ℝ × ℝ => (p.1, inv p.2)
    let Ω₂ := fun p : ℝ × ℝ => Ω (changeCoord p) * Real.exp (-coneLogJacobian E a₀ (inv p.2))
    let r₂ := R ∘ changeCoord
    let φ₂ := P ∘ changeCoord
    let logΩ₂ := fun p => Real.log (Ω₂ p)
    let γ₂ := Gt36.bondiGamma S₂ Ω₂ r₂
    let g₂ := Gt36.bondiGammabar S₂ r₂
    let n₂ := partialU S₂ φ₂
    let dv := partialV S₂
    let dr := BdBondi.radial S₂ r₂
    uIn < t ∧ t < v ∧ Vε < 0 ∧ Wε < 0 ∧ K Vε = v ∧
    B ⊆ DB ∩ closure (interior DB) ∧
    B ⊆ map ⁻¹' d.domain ∧
    IsDoubleNullSolution 3 Λ B Ω R P ∧
    IsDoubleNullSolution 3 Λ S₂ Ω₂ r₂ φ₂ ∧
    (∀ V ∈ Icc Vε 0,
      R (t, V) = E.radiusEps (t, V) ∧ Ω (t, V) = E.OmegaEpsSq (t, V) ∧
      P (t, V) = E.phiEps (t, V)) ∧
    IsIncrDiffeoOn 4 χ inv (Icc Vε 0) (Icc Wε 0) ∧
    (∀ V ∈ Icc Vε 0,
      let j := (2 * T^a₀ / γ V)^(ε * (2 - ε))
      HasDerivWithinAt χ j (Icc Vε 0) V ∧ j ∈ Icc C⁻¹ C) ∧
    (∀ w ∈ Icc Wε 0,
      Ω₂ (t, w) = T^(-ε * a₀ * (2 - ε)) * Ωb (t, inv w)) ∧
    (let b := (cEps c ε)^2
     let mB := (2 * m - 1) * (1 - ε)^2
     let gEnd := fun z => E.OmegaEpsSq (t, z) / partialV E.domainEps E.radiusEps (t, z)
     let rVEnd := fun z => partialV E.domain E.radius (t, z)
     let ψ := stripPsi t Vε P
     let f := partialU B ψ
     let g := partialV B ψ
     ∀ p ∈ B,
       let x := |p.1|
       let weight := x^(2 - α - η) * (|p.2|^mB + x^(b + 2))
       let γP := Gt36.bondiGamma B Ω R p
       ((∫ z in Vε..p.2, g (p.1, z)^2) +
        (∫ s in p.1..t, ∫ z in Vε..p.2, |s|⁻¹ * g (s, z)^2) ≤
         C * x^(2 + (4 * m - 1) / (8 * m^2) - 2 * η)) ∧
       (∫ s in p.1..t, |s|^a₀ * f (s, p.2)^2) ≤ C * x^((5 * m - 1) / (4 * m^2) - 2 * η) ∧
       |x^b / γP - stripInvGammaWeight Λ b t gEnd p| ≤ C * weight ∧
       |partialV B R p - stripDvRA Λ b t gEnd rVEnd p| ≤ C * weight) ∧
    ContDiffOn ℝ 3 φ₂ S₂ ∧ ContDiffOn ℝ 3 logΩ₂ S₂ ∧ ContDiffOn ℝ 4 r₂ S₂ ∧
    (∀ p ∈ S₂,
      let x := |p.1|
      let w := |p.2|
      let h := a₀ + 2
      let y := x^h + w^(2 * m - 1)
      let j₃ := |(dv^[3]) logΩ₂ p|
      let j₄ := |(dv^[4]) r₂ p|
      x / C ≤ r₂ p ∧ r₂ p ≤ C * x ∧
      y / C ≤ dv r₂ p ∧ dv r₂ p ≤ C * y ∧
      (x^a₀ / y) / C ≤ γ₂ p ∧ γ₂ p ≤ C * (x^a₀ / y) ∧
      x^a₀ / C ≤ Ω₂ p ∧ Ω₂ p ≤ C * x^a₀ ∧
      |dv φ₂ p| ≤ C * (x^(a₀ + 1) + w^(m - 1) * x^(-(1 / 2 : ℝ))) ∧
      |dv logΩ₂ p| ≤ C * (x^(a₀ + 1) + w^(m - 1 - m / h)) ∧
      |(dv^[2]) r₂ p| ≤ C * (x^(2 * a₀ + 3) + x^h * w^(m - 1 - m / h) + w^(2 * m - 2)) ∧
      |(dv^[2]) φ₂ p| ≤ C * (x^(2 * a₀ + 2) + w^(m - 2) * x^(-(1 / 2 : ℝ))) ∧
      |(dv^[2]) logΩ₂ p| ≤ C * (x^(2 * a₀ + 2) + w^(m - 2 - m / h)) ∧
      |(dv^[3]) r₂ p| ≤ C * (x^(3 * a₀ + 4) + x^h * w^(m - 2 - m / h) + w^(2 * m - 3)) ∧
      |(dv^[3]) φ₂ p| ≤ C *
        (x^(3 * a₀ + 3) + w^(m - 3) * x^(-(1 / 2 : ℝ)) + w^(m - 2 - m / h) * x^(a₀ + 1)) ∧
      j₃ ≤ C * T^(-1 / (4 * m - 2)) *
        (x^(3 * a₀ + 3) + w^(m - 2 - m / h) + w^(m - 3) * T^(-(1 / 2 : ℝ))) ∧
      j₄ ≤ C * T^(-1 / (4 * m - 2)) *
        (x^(4 * a₀ + 5) + x^h * w^(m - 2 - m / h) + w^(m - 3) + y * w^(m - 3) * T^(-(1 / 2 : ℝ))) ∧
      (∀ εa ∈ Ioc (0 : ℝ) ε,
        j₃ + j₄ ≤ CJ * (2 : ℝ)^(m / ((2 * m - 1) * εa)) ∧
        CJ * (2 : ℝ)^(m / ((2 * m - 1) * εa)) ≤ CJ * (2 : ℝ)^(4 / (7 * εa))) ∧
      |g₂ p| ≤ C ∧ |n₂ p| ≤ C * x^(-1 : ℝ) ∧
      ∀ j ∈ Icc (1 : ℕ) 3,
        let rem := w^(1 / 2 : ℝ) * x^(-20 : ℝ)
        |(dr^[j]) γ₂ p| ≤ C * (x^(-2 - (j : ℝ)) + rem) ∧
        |(dr^[j]) g₂ p| ≤ C * (x^(-(j : ℝ)) + rem) ∧
        |(dr^[j]) φ₂ p| ≤ C * (x^(-(j : ℝ)) + rem) ∧
        |(dr^[j]) n₂ p| ≤ C * (x^(-1 - (j : ℝ)) + rem)) ∧
    (let diff := fun (q : KFamily) (u V W : ℝ) =>
       q.value S₂ Ω₂ r₂ φ₂ (u, W) - q.scale ε * q.value DB Ωb rb φb (u, V)
     (∀ u ∈ Icc uIn t, ∀ V ∈ Icc Vε 0,
       let x := |u|
       (∀ q : KFamily, |diff q u V (χ V)| ≤ C *
         (ε * x^(-q.weight - η) + ε * |Wε|^(1 / 2 : ℝ) * x^(-20 : ℝ))) ∧
       |g₂ (u, χ V) - Gt36.bondiGammabar DB rb (u, V)| ≤ C * ε * x^(2 - η) ∧
       |n₂ (u, χ V) - (1 - ε) * partialU DB φb (u, V)| ≤ C * ε * x^(1 - α - η)) ∧
     (∀ u ∈ Icc uIn t,
       let x := |u|
       (∀ q : KFamily, |diff q u 0 0| ≤ C * ε * x^(-q.weight - η)) ∧
       |g₂ (u, 0) - Gt36.bondiGammabar DB rb (u, 0)| ≤ C * ε * x^(2 - η) ∧
       |n₂ (u, 0) - (1 - ε) * partialU DB φb (u, 0)| ≤ C * ε * x^(1 - α - η))) ∧
    let J := Icc 0 (rb (uIn, V₀))
    let f := RiiEps.backgroundConeData n uIn V₀ rb φb
    let B₂ := bondiMap r₂
    let J₂ := BondiConv2.fixedUSlice (B₂ '' S₂) uIn
    let f₂ := fun ρ => φ₂ (Function.invFunOn B₂ S₂ (uIn, ρ))
    J₂ ⊆ J ∧ ∀ ρ ∈ J₂, ∀ i : ℕ, i ≤ 2 →
      |iteratedDerivWithin i f₂ J₂ ρ - iteratedDerivWithin i f J ρ| ≤ C_in * ε

end CriticalCollapse.Skel
