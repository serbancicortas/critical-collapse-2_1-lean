module

public import CriticalCollapse.Proofs.BnChainD.RetainedCornerEstimates

@[expose] public section
set_option autoImplicit false

namespace CriticalCollapse.BnChainD

open Set B0 B0x287 B0ChainB Bnc181 Gcc258 CentreExt GGGou2 Elem B03265 Loc4
  Bnc04b Bnc04d SmallSet2.Unique BnChainA BnChainB BnChainC GtCt14 YClass DoubleNull

/-- Graph node BNC09-06. Put the complete BN-05
member on the fixed chart only on the compact parameter window.
The interior BNC-04 comparison supplies the incoming jets directly,
and the standing background supplies the exterior slope and the outgoing
trace for landed BNC09-03. -/
theorem bnc0906_corner_estimates_on_compact_family_of_full_bn05 (N : ℕ) (hn : 4 ≤ N) (Λ : ℝ) (hΛ : Λ < 0)
    {uIn V0 κ C C_I : ℝ} (huIn : uIn < 0) (hu1 : |uIn| < 1) (hV0 : 0 < V0)
    {Ω2 rbg φbg : ℝ × ℝ → ℝ}
    (hB0Bg :
    (IsDoubleNullSolution 3 Λ (b0P N uIn V0) Ω2 rbg φbg ∧
      (∀ k : ℕ,
        ContDiffOn ℝ k (paperLapse N Ω2) (b0D uIn) ∧
        ContDiffOn ℝ k (fun p => rbg (toUV N p)) (b0D uIn) ∧
        ContDiffOn ℝ k (fun p => φbg (toUV N p)) (b0D uIn)) ∧
      ∀ u ∈ Ico uIn 0,
        rbg (u, b0VGamma N u) = 0 ∧
        hawkingMass Λ (b0P N uIn V0) Ω2 rbg (u, b0VGamma N u) = 0 ∧
        φbg (u, b0VGamma N u) = -b0c N * Real.log (-u) ∧
        partialV (b0P N uIn V0) rbg (u, b0VGamma N u) /
          (2 * (N : ℝ) * |b0VGamma N u| ^ (2 * (N : ℝ) - 1)) = 1 / 2) ∧
    (∀ p ∈ b0D uIn,
      partialV (b0D uIn) (fun q => rbg (toUV N q)) p = 1 / 2 + (|Λ| / 2) *
        ∫ u' in p.1..p.2, paperLapse N Ω2 (u',p.2) * rbg (toUV N (u',p.2)) ∧
      1 / 2 ≤ partialV (b0D uIn) (fun q => rbg (toUV N q)) p ∧
      (p.2 - p.1) / 2 ≤ rbg (toUV N p)) ∧
    (∀ p ∈ regionExt uIn V0,
      κ / 4 * |p.1| ^ (b0c N ^ 2 + 2) ≤ partialV (regionExt uIn V0) rbg p ∧
      0 < κ / 4 * |p.1| ^ (b0c N ^ 2 + 2)) ∧
    ((∀ p ∈ b0P N uIn V0 \ B0x287.gammaP N uIn, 0 < rbg p) ∧
      ∀ p ∈ regionExt uIn V0,
        rbg (p.1,0) ≤ rbg p ∧ |p.1| / 2 ≤ rbg (p.1,0) ∧ 0 < |p.1| / 2) ∧
    (∀ Vflat ∈ Ioc 0 V0,
      let rIn := gaugeF uIn rbg Vflat / 2
      let rBg := gaugeF uIn rbg V0 / 2
      (∀ ρ ∈ Icc 0 rIn, initialScalar N uIn V0 rbg φbg ρ =
        φbg (uIn,Function.invFunOn (gaugeF uIn rbg) (Icc (b0VGamma N uIn) V0) (2 * ρ))) ∧
      ContDiffOn ℝ 3 (initialScalar N uIn V0 rbg φbg) (Icc 0 rIn) ∧
      ContDiffOn ℝ 3 (initialScalar N uIn V0 rbg φbg) (Icc 0 rBg) ∧
      (Vflat < V0 → rIn < rBg) ∧
      derivWithin (initialScalar N uIn V0 rbg φbg) (Icc 0 rIn) 0 = b0c N / |uIn|) ∧
    (0 < C_I ∧ 0 < C ∧ (let D := toUV N '' regionII N Λ uIn
      let uC := fun V => uCurve (b0c N) Λ (b0vOfV N V)
      let dVa := fun p : ℝ × ℝ =>
        (N : ℝ) * |p.2| ^ (2 * N - 1) + (N : ℝ) * (4 : ℝ) ^ (-2 * b0c N ^ 2 - 1 / 2) *
          (|Λ| / (b0c N ^ 2 + 2)) * |p.2| ^ (2 * (N : ℝ) - 1 - 2 * (N : ℝ) * b0c N ^ 2) *
            |p.1| ^ (b0c N ^ 2 + 2)
      let dU := partialU D
      let dV := partialV D
      let gammaQ := fun p => Ω2 p / dV rbg p
      let logQ := fun p => Real.log (Ω2 p)
      (∀ p ∈ D,
        -- `C0 estimates II`
        C_I⁻¹ * |p.1| ≤ rbg p ∧ rbg p ≤ C_I * |p.1| ∧
        C_I⁻¹ * (|p.1| ^ 2 + |p.2| ^ (2 * (N : ℝ) - 1) * |p.1| ^ (-(b0c N) ^ 2))⁻¹ ≤ gammaQ p ∧
        gammaQ p ≤ C_I * (|p.1| ^ 2 + |p.2| ^ (2 * (N : ℝ) - 1) * |p.1| ^ (-(b0c N) ^ 2))⁻¹ ∧
        C_I⁻¹ * (|p.1| ^ ((b0c N) ^ 2 + 2) + |p.2| ^ (2 * (N : ℝ) - 1)) ≤ dV rbg p ∧
        dV rbg p ≤ C_I * (|p.1| ^ ((b0c N) ^ 2 + 2) + |p.2| ^ (2 * (N : ℝ) - 1)) ∧
        C_I⁻¹ * |p.1| ^ ((b0c N) ^ 2) ≤ Ω2 p ∧ Ω2 p ≤ C_I * |p.1| ^ ((b0c N) ^ 2) ∧
        -- `du φ leading asymptotic`
        |dU φbg p - (b0c N / |p.1|)| ≤ C_I * |p.1| ^ (1 - b0alpha N) ∧
        -- `bound for dV φ II`
        |dV φbg p| ≤ C_I * (|p.2| ^ ((N : ℝ) - 1) * |p.1| ^ (-(1 / 2) : ℝ) + |p.1| ^ ((b0c N) ^ 2 + 1)) ∧
        |dU (dV φbg) p| ≤ C_I * (|p.2| ^ ((N : ℝ) - 1) * |p.1| ^ (-(3 / 2) : ℝ) + |p.1| ^ ((b0c N) ^ 2)) ∧
        -- `bound for du Omega II`
        |dU logQ p| ≤ C_I * |p.1| ^ (-1 : ℝ) ∧
        -- `bound for dV Omega II`
        |dV logQ p| + |dV logQ (uC p.2, p.2)| ≤
          C_I * (|p.1| ^ ((b0c N) ^ 2 + 1) + |p.2| ^ ((N : ℝ) - 1) * |uC p.2| ^ (-(1 / 2) : ℝ)) ∧
        -- `bound for dV2 r II`
        |dV (dV rbg) p| ≤ C_I * (|p.1| ^ (2 * (b0c N) ^ 2 + 3) +
          |p.1| ^ ((b0c N) ^ 2 + 2) * |p.2| ^ ((N : ℝ) - 1) * |uC p.2| ^ (-(1 / 2) : ℝ) +
          |p.2| ^ (2 * (N : ℝ) - 2)) ∧
        -- L.1732
        |dU (dU rbg) p| ≤ C_I * |p.1| ∧
        -- `bound for dV2 φ II`
        |Real.sqrt (rbg p) * dV (dV φbg) p| ≤ C_I * (|p.2| ^ ((N : ℝ) - 2) + |p.1| ^ (2 * (b0c N) ^ 2 + 5 / 2)) ∧
        |dU (dV (dV φbg)) p| ≤
          C_I * (|p.1| ^ (-(3 / 2) : ℝ) * |p.2| ^ ((N : ℝ) - 2) + |p.1| ^ (2 * (b0c N) ^ 2 + 1)) ∧
        -- `bound for dudV Omega II`
        |dU (dV logQ) p| ≤ C_I * (|p.1| ^ ((b0c N) ^ 2) + |p.2| ^ ((N : ℝ) - 1) * |p.1| ^ (-(3 / 2) : ℝ)) ∧
        -- `bound for dV2 Omega II`
        |dV (dV logQ) p| ≤
          C_I * (|p.1| ^ (2 * (b0c N) ^ 2 + 2) + |p.2| ^ ((N : ℝ) - 2) * |uC p.2| ^ (-(1 / 2) : ℝ)) ∧
        -- `bound for 3 der of r II`
        |dU (dU (dV rbg)) p| ≤ C_I * |p.1| ^ ((b0c N) ^ 2) ∧
        |dU (dV (dV rbg)) p| ≤ C_I * (|p.1| ^ (2 * (b0c N) ^ 2 + 2) +
          |p.2| ^ ((N : ℝ) - 1) * |uC p.2| ^ (-(1 / 2) : ℝ) * |p.1| ^ ((b0c N) ^ 2 + 1)) ∧
        -- `bound for dV3 r II`
        |dV (dV (dV rbg)) p| ≤ C_I * (|p.1| ^ (3 * (b0c N) ^ 2 + 4) +
          |p.1| ^ ((b0c N) ^ 2 + 2) * |p.2| ^ ((N : ℝ) - 2) * |uC p.2| ^ (-(1 / 2) : ℝ) +
          |p.2| ^ (2 * (N : ℝ) - 3)) ∧
        -- `bound for dV3 φ II`
        |Real.sqrt (rbg p) * dV (dV (dV φbg)) p| ≤
          C_I * (|p.1| ^ (3 * (b0c N) ^ 2 + 7 / 2) + |p.2| ^ ((N : ℝ) - 3) +
          |p.2| ^ ((N : ℝ) - 2) * |uC p.2| ^ (-(1 / 2) : ℝ) * |p.1| ^ ((b0c N) ^ 2 + 3 / 2)) ∧
        -- `bound for dV3 Omega II`
        |dV (dV (dV logQ)) p| ≤ C_I * (|p.1| ^ (3 * (b0c N) ^ 2 + 3) +
          |p.2| ^ ((N : ℝ) - 2) * |uC p.2| ^ (-(1 / 2) : ℝ) + |p.2| ^ ((N : ℝ) - 3) * |p.1| ^ (-(1 / 2) : ℝ)) ∧
        -- `bound for dV4 r II`
        |dV (dV (dV (dV rbg))) p| ≤ C_I * (|p.1| ^ (4 * (b0c N) ^ 2 + 5) +
          |p.1| ^ ((b0c N) ^ 2 + 2) * |p.2| ^ ((N : ℝ) - 2) * |uC p.2| ^ (-(1 / 2) : ℝ) + |p.2| ^ ((N : ℝ) - 3))) ∧
      (∀ p ∈ D,
        |rbg p+p.1/2| ≤ C_I*|p.1|^((b0c N)^2+2) ∧
        |dU rbg p+1/2| ≤ C_I*|p.1|^(2 : ℕ) ∧
        |dV rbg p-dVa p| ≤ C_I*|dVa p| *|p.1|^(2-b0alpha N)) ∧
      (let RI := B0.regionI N Λ uIn
       let thetaC := fun v =>
         let p := (uCurve (b0c N) Λ v,v)
         Real.sqrt (rbg (toUV N p))*partialV RI (φbg ∘ toUV N) p /
           partialV RI (rbg ∘ toUV N) p
       let phiC := fun u => φbg (u,b0VC N Λ u)
       let approx := phiA (b0c N) Λ thetaC phiC
       let psi := fun p : ℝ × ℝ => φbg p-approx (p.1,b0vOfV N p.2)
       (∀ p ∈ D,
         |approx (p.1,b0vOfV N p.2)+b0c N*Real.log (-p.1)-2*b0c N*Real.log 2| ≤
           C_I*|p.1|^(2-b0alpha N) ∧
         let E := regionIIRect N (b0c N) Λ uIn p.1 p.2
         (∫ W in b0VC N Λ p.1..p.2, (partialV E psi (p.1,W))^2)+
           (∫ u' in p.1..uC p.2, ∫ W in b0VC N Λ u'..p.2,
             |u'|⁻¹*(partialV E psi (u',W))^2) ≤
               |p.1|^(2+(4*(N : ℝ)-1)/(8*(N : ℝ)^2))) ∧
       ∀ u ∈ Ico uIn 0, approx (u,Elem.b0vC N Λ u) = phiC u)) ∧
    (∀ p ∈ regionExt uIn V0,
        C⁻¹ * |Real.log (-p.1)| ≤ |φbg p| ∧ |φbg p| ≤ C * |Real.log (-p.1)| ∧
        C⁻¹ * |p.1|⁻¹ ≤ |partialU (regionExt uIn V0) φbg p| ∧
        |partialU (regionExt uIn V0) φbg p| ≤ C * |p.1|⁻¹ ∧
        (∀ j : ℕ, 1 ≤ j → j ≤ 3 →
          |((partialV (regionExt uIn V0))^[j] φbg) p| ≤
            C * |p.1| ^ ((j : ℝ) * (b0c N ^ 2 + 1))) ∧
        (∀ j : ℕ, 1 ≤ j → j ≤ 3 →
          |((partialV (regionExt uIn V0))^[j - 1]
            (partialU (regionExt uIn V0) (partialV (regionExt uIn V0) φbg))) p| ≤
              C * |p.1| ^ ((j : ℝ) * (b0c N ^ 2 + 1) - 1)) ∧
        |rbg p + p.1 / 2| ≤ C * |p.1| ^ (b0c N ^ 2 + 2) ∧
        |partialU (regionExt uIn V0) rbg p + 1 / 2| ≤
          C * |p.1| ^ (b0c N ^ 2 + 1) ∧
        |partialV (regionExt uIn V0) rbg p - κ / 2 * |p.1| ^ (b0c N ^ 2 + 2)| ≤
          C * (|κ / 2 * |p.1| ^ (b0c N ^ 2 + 2)| * |p.1| ^ (2 - b0alpha N)) ∧
        (∀ i : ℕ, i ≤ 4 → |((partialV (regionExt uIn V0))^[i] rbg) p| ≤
          C * |p.1| ^ ((i : ℝ) * (b0c N ^ 2 + 1) + 1)) ∧
        |partialU (regionExt uIn V0) rbg p| ≤ C ∧
        (∀ i : ℕ, 1 ≤ i → i ≤ 4 →
          |((partialV (regionExt uIn V0))^[i - 1]
            (partialU (regionExt uIn V0) (partialV (regionExt uIn V0) rbg))) p| ≤
              C * |p.1| ^ ((i : ℝ) * (b0c N ^ 2 + 1))) ∧
        C⁻¹ * |p.1| ^ (b0c N ^ 2) ≤ Ω2 p ∧ Ω2 p ≤ C * |p.1| ^ (b0c N ^ 2) ∧
        |partialU (regionExt uIn V0) Ω2 p| ≤ C * |p.1| ^ (b0c N ^ 2 - 1) ∧
        (∀ j : ℕ, 1 ≤ j → j ≤ 3 →
          |((partialV (regionExt uIn V0))^[j] (fun q => Real.log (Ω2 q))) p| ≤
            C * |p.1| ^ ((j : ℝ) * (b0c N ^ 2 + 1))) ∧
        (∀ j : ℕ, 1 ≤ j → j ≤ 3 →
          |((partialV (regionExt uIn V0))^[j - 1]
            (partialU (regionExt uIn V0)
              (partialV (regionExt uIn V0) (fun q => Real.log (Ω2 q))))) p| ≤
            C * |p.1| ^ ((j : ℝ) * (b0c N ^ 2 + 1) - 1)))) ) :
    ∀ {εa εb ε₂ εStar Vsharp : ℝ} {P : ℝ → Prop},
    εa ≤ εb →
    Icc εa εb ⊆ Ioo 0 (bncFamilyCutoff (eps1 uIn) ε₂ εStar P) →
    0 < Vsharp →
    (∀ ε ∈ Icc εa εb, Vsharp ≤ bnTildeV N uIn V0 Ω2 rbg ε V0) →
    let Vcut := fun ε => Function.invFunOn (bnTildeV N uIn V0 Ω2 rbg ε) (Icc 0 V0) Vsharp
    ∀ {κ₁ : ℝ} {Ω r φ : ℝ → ℝ × ℝ → ℝ} {Dmax : ℝ → Set (ℝ × ℝ)},
    let Oold := fun e => bnc09PhysicalConeLapse N uIn V0 e Ω2 rbg
    let chart := bnc01CommonCoordinate N (uEps εa/4)
    let X := chart ∘ Vcut
    let Jv := fun e => Icc (b0VGamma N (uEps e)) (Vcut e)
    let toXi := fun (p : ℝ × ℝ) => (p.1,chart p.2)
    let D := fun e => bnc04Domain uIn (uEps e) (X e)
    let Dv := fun e => (Icc uIn (uEps e) ×ˢ Jv e) ∩ toXi ⁻¹' D e
    let Ωv := fun e (p : ℝ × ℝ) => Ω e (toXi p) * derivWithin chart (Jv e) p.2
    let rv := fun e p => r e (toXi p)
    let φv := fun e p => φ e (toXi p)
    let initialXi := fun e => {p ∈ D e | p.1=uIn}
    let initialV := fun e => {p ∈ Dv e | p.1=uIn}
    let inv := fun e => Function.invFunOn chart (Icc (b0VGamma N (uEps e)) (Vcut e))
    let Ωd := fun e (p : ℝ × ℝ) =>
      derivWithin (inv e) (Icc (uEps e) (X e)) p.2 * Oold e (inv e p.2)
    let rd := fun e (p : ℝ × ℝ) => rbg (uEps e,inv e p.2)
    let φd := fun e (p : ℝ × ℝ) => (1-e)*φbg (uEps e,inv e p.2)
    ∀ (_hBn05 : ∃ c₀ > 0, ∀ ε ∈ Icc εa εb,
      D ε ⊆ Dmax ε ∧
      IsDoubleNullSolution 3 Λ (bnc04Domain uIn (Elem.uEps ε) (X ε)) (Ω ε) (r ε) (φ ε) ∧
      IsDoubleNullSolution 3 Λ (Dv ε) (Ωv ε) (rv ε) (φv ε) ∧
      (∀ p ∈ {p : ℝ × ℝ | p.1=Elem.uEps ε ∧ p.2 ∈ Icc (Elem.uEps ε) (X ε)}, Ω ε p=Ωd ε p ∧ r ε p=rd ε p ∧ φ ε p=φd ε p) ∧
      (∀ p ∈ bnc04Domain uIn (Elem.uEps ε) (X ε) ∩ centerLine,
        r ε p=0 ∧ Ω ε p=1 ∧
        partialV (bnc04Domain uIn (Elem.uEps ε) (X ε)) (r ε) p=1/2 ∧
        hawkingMass Λ (bnc04Domain uIn (Elem.uEps ε) (X ε)) (Ω ε) (r ε) p=0 ∧
        φ ε p=(1-ε)*(-(Elem.b0c N)*Real.log (-p.1))) ∧
      (∀ p ∈ bnc04Domain uIn (Elem.uEps ε) (X ε),
        0 < partialV (bnc04Domain uIn (Elem.uEps ε) (X ε)) (r ε) p) ∧
      (∀ p ∈ bnc04Domain uIn (Elem.uEps ε) (X ε), p ∉ centerLine → 0 < r ε p) ∧
      (∀ p ∈ initialXi ε, c₀ ≤ partialV (bnc04Domain uIn (Elem.uEps ε) (X ε)) (r ε) p) ∧
      (∀ p ∈ initialV ε, c₀*κ₁ ≤ partialV (Dv ε) (rv ε) p)),
    ∃ C > 0, ∃ η > 0, η ≤ bncCornerEta0 (b0c N) Λ uIn εa εb ∧
      ∀ ε ∈ Icc εa εb,
      let c := uEps ε
      let Q := Bnc04b.bncQuadrant c η
      let ω := fun p => Real.log (Ω ε p)
      uIn + η ≤ c ∧ c+η ≤ X ε ∧
      (∀ t ∈ Icc 0 η,
        r ε (c,c+t) = rbg (toUV N (c,c+t)) ∧
        φ ε (c,c+t) = (1-ε)*φbg (toUV N (c,c+t)) ∧
        ω (c,c+t) =
          (1-ε)^2 * Real.log (paperLapse N Ω2 (c,c+t) /
            partialV (b0D uIn) (fun p => rbg (toUV N p)) (c,c+t)) +
          Real.log (partialV (b0D uIn) (fun p => rbg (toUV N p)) (c,c+t)) +
          ε*(2-ε)*Real.log 2) ∧
      CriticalCollapse.Inv.fieldCkNorm 2 Q (φ ε) + CriticalCollapse.Inv.fieldCkNorm 2 Q ω +
        CriticalCollapse.Inv.fieldCkNorm 3 Q (r ε) ≤ C ∧
      (∀ p ∈ Q, (1/4 : ℝ) ≤ -partialU Q (r ε) p ∧ -partialU Q (r ε) p ≤ 1 ∧
        (1/4 : ℝ) ≤ partialV Q (r ε) p ∧ partialV Q (r ε) p ≤ 1) ∧
      (∀ p ∈ Q, (p.2-p.1)/4 ≤ r ε p) ∧
      (∀ p ∈ Q, C⁻¹ ≤ Ω ε p ∧ Ω ε p ≤ C) := by
  intro εa εb ε₂ εStar Vsharp P hab hJ hVsharp hWidth Vcut
    κ₁ Ω r φ Dmax Oold chart X Jv toXi D Dv Ωv rv φv initialXi initialV inv Ωd rd φd hBn05
  have hbg := hB0Bg.1
  have hExterior (p : ℝ × ℝ) (hp : p ∈ regionExt uIn V0) :
      0 < partialV (regionExt uIn V0) rbg p :=
    (hB0Bg.2.2.1 p hp).2.trans_le (hB0Bg.2.2.1 p hp).1
  let δ := bncCornerEta0 (b0c N) Λ uIn εa εb
  have hRef (ε : ℝ) (he : ε ∈ Icc εa εb) :=
    bnc0903_reference_interval (q := b0c N) hΛ hab hJ huIn hu1 he
  have hδ : 0 < δ := (hRef εa ⟨le_rfl,hab⟩).1
  obtain ⟨KC,hKC,hNorm⟩ :=
    bnc09_compact_source_cone_norm hn hΛ hab hJ huIn hu1 hV0 hbg
  obtain ⟨C,hC,η₂,hη₂,_,_,hcorner⟩ := bnc0906_quadrant_bounds_from_landed_bnc0903
    (b0Par_c_pos N hn).le hΛ hab hJ huIn hu1 hKC
  let η := min δ (η₂/2)
  have hη : 0 < η := lt_min hδ (half_pos hη₂)
  have hηδ : η ≤ δ := min_le_left _ _
  have hηsrc : η ≤ bncCornerEta0 (b0c N) Λ uIn εa εb := hηδ
  have hsize : η+η ≤ η₂ := by linarith [min_le_right δ (η₂/2)]
  have hεa : 0 < εa := (hJ ⟨le_rfl,hab⟩).1
  have hLeft (ε : ℝ) (he : ε ∈ Icc εa εb) : uIn+η ≤ uEps ε := by
    linarith [(hRef ε he).2.1,hηsrc]
  have hCut := (bncdR_actual_cutoff_continuous hab hεa hV0 hVsharp.le
    (fun ε he => ⟨by linarith [hLeft ε he],uEps_neg (hJ he).1⟩)
    hbg.1 hExterior hWidth).1
  have hChart := bnc09_prescribed_corner_chart (q := b0c N)
    (by omega : 1 ≤ N) hΛ hab huIn hu1 hJ
  refine ⟨C,hC,η,hη,hηsrc,?_⟩
  intro ε he c Q ω
  have hRight : c+η ≤ X ε := (hChart.2.2 ε he η hηsrc _ (hCut he).1).1.le
  have hBelow : c+η < uEps εa/4 := by
    have hAnti := bn01_strictAntiOn.antitoneOn hεa (hJ he).1 he.1
    dsimp [c]
    linarith [(hRef ε he).2.2.1,hηsrc,uEps_neg hεa]
  obtain ⟨_,_,hfamily⟩ := hBn05
  obtain ⟨_,hs,_,hTrace,hCentre,_,hPos,_,_⟩ := hfamily ε he
  have hQ : Q ⊆ D ε := by
    intro p hp
    exact ⟨by linarith [hp.1.1,hLeft ε he],hp.1.2,hp.1.2.trans hp.2.1,hp.2.2.trans hRight⟩
  let T := centreTriangle (c-δ) c
  let S := centreTriangle (c-δ) (c+δ)
  let R := bncCornerSigma (b0c N) Λ uIn εa εb ε
  let O := fun p => Real.exp (toNullField R.2.1 p)
  let A := toNullField R.1
  let Φ := toNullField R.2.2
  have hT_D : T ⊆ D ε := fun p hp =>
    ⟨((hRef ε he).2.1).trans hp.1,hp.2.1.trans hp.2.2,hp.2.1,
      hp.2.2.trans (le_add_of_nonneg_right hη.le |>.trans hRight)⟩
  have hT_S : T ⊆ S := fun p hp =>
    ⟨hp.1,hp.2.1,hp.2.2.trans (le_add_of_nonneg_right hδ.le)⟩
  have hT : UniqueDiffOn ℝ T := uniqueDiffOn_centreTriangle (by linarith)
  have hActual := GtMisc.gt19_solution_two (Model2.isDoubleNullSolution_mono hs hT_D hT)
  have hReference : IsDoubleNullSolution 2 Λ S O A Φ :=
    (bnc0903_reference_spec (b0Par_c_pos N hn).le hΛ hab hJ huIn hu1 he).1
  have hReferenceT := Model2.isDoubleNullSolution_mono hReference hT_S hT
  obtain ⟨hDatum,hN,_⟩ := bnc0901S_datumBounds (b0Par_c_pos N hn).le he hJ hu1
    (show 0 < 2*δ by positivity) (hRef ε he).2.1 (hRef ε he).2.2.1
  have hWidthδ : 2*δ ≤ Bnc238.delta14' (bncFamilyRadius (b0c N) Λ εa) :=
    (hRef ε he).2.2.2.trans (min_le_left _ _)
  have hClass : R ∈ classUJ Λ (bncCentreDatum (b0c N) ε) (c-δ) (2*δ) :=
    (bnc0901S_sigma_spec hΛ (by positivity : 0 < 2*δ) hWidthδ hDatum hN).1
  have hSum : c-δ+2*δ = c+δ := by ring
  have hRC := LocexFrozen208.nullCentreData (by positivity : 0 < 2*δ) hClass
  have hWave := gtCt14_waveSystem hΛ (by positivity : 0 < 2*δ) hClass
  rw [hSum] at hRC hWave
  have actualCentre (t : ℝ) (ht : t ∈ Icc (c-δ) c) :
      r ε (t,t) = 0 ∧ partialV T (r ε) (t,t) = 1/2 ∧
      Ω ε (t,t) = 1 ∧ φ ε (t,t) = bncCentreDatum (b0c N) ε t := by
    have hpt : (t,t) ∈ T := ⟨ht.1,le_rfl,ht.2⟩
    obtain ⟨hr,hΩ,hrv,_,hφ⟩ := hCentre (t,t) ⟨hT_D hpt,rfl⟩
    refine ⟨hr,?_,hΩ,?_⟩
    · rw [Model2.partialV_subset hT_D hT hpt
        (hs.2.2.2.1.differentiableOn (by norm_num) _ (hT_D hpt))]
      exact hrv
    · rw [hφ]
      unfold bncCentreDatum
      ring
  have referenceCentre (t : ℝ) (ht : t ∈ Icc (c-δ) c) :
      A (t,t) = 0 ∧ partialV T A (t,t) = 1/2 ∧
      O (t,t) = 1 ∧ Φ (t,t) = bncCentreDatum (b0c N) ε t := by
    have hpt : (t,t) ∈ T := ⟨ht.1,le_rfl,ht.2⟩
    have hts : t ∈ Icc (c-δ) (c+δ) := ⟨ht.1,ht.2.trans (le_add_of_nonneg_right hδ.le)⟩
    have hJets := GT14p2.gt14p_centre_first_jets (by linarith : c-δ < c+δ) hWave hRC hts
    refine ⟨(hRC t hts).1,?_,hJets.2.2.2.2,(hRC t hts).2.2.2.2.1⟩
    rw [Model2.partialV_subset hT_S hT hpt
      (hReference.2.2.2.1.differentiableOn (by norm_num) _ (hT_S hpt))]
    exact hJets.2.1
  have agreement := Bnc181.bnc04_centreTriangle_eq hΛ (by linarith : c-δ < c)
    hActual hReferenceT
    (fun p hp hlt => hPos p (hT_D hp) hlt.ne)
    (fun p hp hlt => by
      apply hClass.2.2.2.1 (rhoTMap p)
      have hp' : p ∈ centreTriangle (c-δ) ((c-δ)+2*δ) := by
        rw [hSum]
        exact hT_S hp
      exact ⟨gtCt14Uniqueness_nullMaps hp',by change ¬ (p.2-p.1)/2 = 0; linarith⟩)
    (fun t ht => (actualCentre t ht).1) (fun t ht => (referenceCentre t ht).1)
    (fun t ht => (actualCentre t ht).2.1) (fun t ht => (referenceCentre t ht).2.1)
    (fun t ht => (actualCentre t ht).2.2.1) (fun t ht => (referenceCentre t ht).2.2.1)
    (fun t ht => (actualCentre t ht).2.2.2.trans (referenceCentre t ht).2.2.2.symm)
  have hEdge := bnc0906_reference_incoming_jets (b0Par_c_pos N hn).le hΛ hab hJ huIn hu1 he
    hη hηδ (show δ ≤ bncCornerEta0 (b0c N) Λ uIn εa εb from le_rfl)
    (GtMisc.gt19_solution_two hs) hT_D hQ (fun p hp => by
      refine ⟨agreement.2.1 hp,?_,agreement.2.2 hp⟩
      change Real.log (Ω ε p) = _
      rw [agreement.1 hp]
      exact Real.log_exp _)
  let slope := partialV (b0D uIn) (fun p => rbg (toUV N p))
  let w (t : ℝ) :=
    (1-ε)^2 * Real.log (paperLapse N Ω2 (c,c+t) / slope (c,c+t)) +
      Real.log (slope (c,c+t)) + ε*(2-ε)*Real.log 2
  have htop (t : ℝ) (ht : t ∈ Icc 0 η) :
      r ε (c,c+t) = rbg (toUV N (c,c+t)) ∧
      φ ε (c,c+t) = (1-ε)*φbg (toUV N (c,c+t)) ∧ ω (c,c+t) = w t := by
    have hv : c+t ∈ Icc c (uEps εa/4) :=
      ⟨by linarith [ht.1],by linarith [ht.2]⟩
    have hCv : c < uEps εa/4 := by linarith
    have hdata := bndO1_common_cone_negative_trace hn hCv hChart.2.1 (hCut he).1
      (r := fun V => rbg (c,V)) (Ω := Oold ε) (φ := fun V => (1-ε)*φbg (c,V))
      (R := fun v => rbg (toUV N (c,v))) (O := fun v => Real.exp (w (v-c)))
      (P := fun v => (1-ε)*φbg (toUV N (c,v)))
      (fun v hv => by
        have hv0 := hv.2.trans_lt hChart.2.1
        refine ⟨rfl,?_,rfl⟩
        dsimp only [Oold,bnc09PhysicalConeLapse,c]
        rw [ite_eq_left (b0Vchart_neg hv0),bnc01_power_inverse (by omega) hv0]
        dsimp only [w,slope,c]
        rw [show uEps ε+(v-uEps ε)=v by ring]) (c+t) hv
    obtain ⟨hΩ,hr,hφ⟩ := hTrace (c,c+t)
      ⟨rfl,hv.1,by linarith [ht.2]⟩
    have htEq : c+t-c = t := by ring
    exact ⟨hr.trans hdata.1,hφ.trans hdata.2.2,
      (congrArg Real.log hΩ).trans (by
        simpa only [Real.log_exp,htEq,Ωd,inv,X,chart,Function.comp_apply,Vcut,c] using hdata.2.1)⟩
  have hs2 : IsDoubleNullSolution 2 Λ Q (Ω ε) (r ε) (φ ε) := by
    obtain ⟨_,hu,hΩ,hr,hφ,hpos,heq⟩ := hs
    exact Model2.isDoubleNullSolution_mono
      ⟨by decide,hu,hΩ.of_le (by norm_num),hr.of_le (by norm_num),
        hφ.of_le (by norm_num),hpos,heq⟩ hQ (bnc0904_closed_calculus c hη).1
  obtain ⟨hr,hφ,hw,_,_,_,hNormBound⟩ := hNorm η hη hηsrc ε he
  have eqr : EqOn (fun t => rbg (toUV N (c,c+t))) (fun t => r ε (c,c+t)) (Icc 0 η) :=
    fun t ht => (htop t ht).1.symm
  have eqφ : EqOn (fun t => (1-ε)*φbg (toUV N (c,c+t))) (fun t => φ ε (c,c+t)) (Icc 0 η) :=
    fun t ht => (htop t ht).2.1.symm
  have eqw : EqOn w (fun t => ω (c,c+t)) (Icc 0 η) :=
    fun t ht => (htop t ht).2.2.symm
  have normCongr {f g : ℝ → ℝ} {j : ℕ} (h : EqOn f g (Icc 0 η)) :
      ckNorm j η f = ckNorm j η g := by
    unfold ckNorm
    congr 1
    ext x
    constructor
    · rintro ⟨l,hl,t,ht,rfl⟩
      exact ⟨l,hl,t,ht,by rw [iteratedDerivWithin_congr h ht]⟩
    · rintro ⟨l,hl,t,ht,rfl⟩
      exact ⟨l,hl,t,ht,by rw [iteratedDerivWithin_congr h ht]⟩
  have hK : ckNorm 3 η (fun t => φ ε (c,c+t)) +
      ckNorm 3 η (fun t => ω (c,c+t)) +
      ckNorm 4 η (fun t => r ε (c,c+t)) ≤ KC + 1 := by
    rw [← normCongr eqr,← normCongr eqφ,← normCongr eqw]
    exact hNormBound.trans (by linarith)
  exact ⟨hLeft ε he,hRight,htop,
    (hcorner η hη hsize ε he _ _ _ hs2 hEdge
      (hφ.congr eqφ.symm) (hw.congr eqw.symm) (hr.congr eqr.symm) hK).1⟩

end CriticalCollapse.BnChainD
