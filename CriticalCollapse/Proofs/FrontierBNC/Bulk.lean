module

public import CriticalCollapse.Proofs.BnChainD.CompactChartBulkLimits
public import CriticalCollapse.Proofs.Tr215.RadiusPositivity

@[expose] public section
set_option autoImplicit false

namespace CriticalCollapse.FrontierBNC

open BnChainD Set Filter Topology B0 B0x287 B0ChainB Elem BnChainA BnChainB BnChainC Bnc181
  B03265 Gcc258 DoubleNull Geom GGGou2 NCData GtCt14 GtCore148


/-- BNC09-07 on the one-sided closed bulk. The initial values used in
the transport are the actual near-centre values of the sequence. For
each member the automatic outgoing lower bound is the minimum of the
centre slope and the infimum of its prescribed outgoing slope. -/
theorem bnc0907 {n : ℕ} (hn : 4 ≤ n)
    {Λ uIn V0 κ C C_I εa εb ε₂ εStar : ℝ} {P : ℝ → Prop}
    (hΛ : Λ < 0) (huIn : uIn < 0) (hu1 : |uIn| < 1) (hV0 : 0 < V0)
    (hab : εa ≤ εb)
    (hJ : Icc εa εb ⊆ Ioo 0 (bncFamilyCutoff (eps1 uIn) ε₂ εStar P))
    {Ω2 rbg φbg : ℝ × ℝ → ℝ}
    (hB0Bg :
    (IsDoubleNullSolution 3 Λ (b0P n uIn V0) Ω2 rbg φbg ∧
      (∀ k : ℕ,
        ContDiffOn ℝ k (paperLapse n Ω2) (b0D uIn) ∧
        ContDiffOn ℝ k (fun p => rbg (toUV n p)) (b0D uIn) ∧
        ContDiffOn ℝ k (fun p => φbg (toUV n p)) (b0D uIn)) ∧
      ∀ u ∈ Ico uIn 0,
        rbg (u, b0VGamma n u) = 0 ∧
        hawkingMass Λ (b0P n uIn V0) Ω2 rbg (u, b0VGamma n u) = 0 ∧
        φbg (u, b0VGamma n u) = -b0c n * Real.log (-u) ∧
        partialV (b0P n uIn V0) rbg (u, b0VGamma n u) /
          (2 * (n : ℝ) * |b0VGamma n u| ^ (2 * (n : ℝ) - 1)) = 1 / 2) ∧
    (∀ p ∈ b0D uIn,
      partialV (b0D uIn) (fun q => rbg (toUV n q)) p = 1 / 2 + (|Λ| / 2) *
        ∫ u' in p.1..p.2, paperLapse n Ω2 (u',p.2) * rbg (toUV n (u',p.2)) ∧
      1 / 2 ≤ partialV (b0D uIn) (fun q => rbg (toUV n q)) p ∧
      (p.2 - p.1) / 2 ≤ rbg (toUV n p)) ∧
    (∀ p ∈ regionExt uIn V0,
      κ / 4 * |p.1| ^ (b0c n ^ 2 + 2) ≤ partialV (regionExt uIn V0) rbg p ∧
      0 < κ / 4 * |p.1| ^ (b0c n ^ 2 + 2)) ∧
    ((∀ p ∈ b0P n uIn V0 \ B0x287.gammaP n uIn, 0 < rbg p) ∧
      ∀ p ∈ regionExt uIn V0,
        rbg (p.1,0) ≤ rbg p ∧ |p.1| / 2 ≤ rbg (p.1,0) ∧ 0 < |p.1| / 2) ∧
    (∀ Vflat ∈ Ioc 0 V0,
      let rIn := gaugeF uIn rbg Vflat / 2
      let rBg := gaugeF uIn rbg V0 / 2
      (∀ ρ ∈ Icc 0 rIn, initialScalar n uIn V0 rbg φbg ρ =
        φbg (uIn,Function.invFunOn (gaugeF uIn rbg) (Icc (b0VGamma n uIn) V0) (2 * ρ))) ∧
      ContDiffOn ℝ 3 (initialScalar n uIn V0 rbg φbg) (Icc 0 rIn) ∧
      ContDiffOn ℝ 3 (initialScalar n uIn V0 rbg φbg) (Icc 0 rBg) ∧
      (Vflat < V0 → rIn < rBg) ∧
      derivWithin (initialScalar n uIn V0 rbg φbg) (Icc 0 rIn) 0 = b0c n / |uIn|) ∧
    (0 < C_I ∧ 0 < C ∧ (let D := toUV n '' regionII n Λ uIn
      let uC := fun V => uCurve (b0c n) Λ (b0vOfV n V)
      let dVa := fun p : ℝ × ℝ =>
        (n : ℝ) * |p.2| ^ (2 * n - 1) + (n : ℝ) * (4 : ℝ) ^ (-2 * b0c n ^ 2 - 1 / 2) *
          (|Λ| / (b0c n ^ 2 + 2)) * |p.2| ^ (2 * (n : ℝ) - 1 - 2 * (n : ℝ) * b0c n ^ 2) *
            |p.1| ^ (b0c n ^ 2 + 2)
      let dU := partialU D
      let dV := partialV D
      let gammaQ := fun p => Ω2 p / dV rbg p
      let logQ := fun p => Real.log (Ω2 p)
      (∀ p ∈ D,
        -- `C0 estimates II`
        C_I⁻¹ * |p.1| ≤ rbg p ∧ rbg p ≤ C_I * |p.1| ∧
        C_I⁻¹ * (|p.1| ^ 2 + |p.2| ^ (2 * (n : ℝ) - 1) * |p.1| ^ (-(b0c n) ^ 2))⁻¹ ≤ gammaQ p ∧
        gammaQ p ≤ C_I * (|p.1| ^ 2 + |p.2| ^ (2 * (n : ℝ) - 1) * |p.1| ^ (-(b0c n) ^ 2))⁻¹ ∧
        C_I⁻¹ * (|p.1| ^ ((b0c n) ^ 2 + 2) + |p.2| ^ (2 * (n : ℝ) - 1)) ≤ dV rbg p ∧
        dV rbg p ≤ C_I * (|p.1| ^ ((b0c n) ^ 2 + 2) + |p.2| ^ (2 * (n : ℝ) - 1)) ∧
        C_I⁻¹ * |p.1| ^ ((b0c n) ^ 2) ≤ Ω2 p ∧ Ω2 p ≤ C_I * |p.1| ^ ((b0c n) ^ 2) ∧
        -- `du φ leading asymptotic`
        |dU φbg p - (b0c n / |p.1|)| ≤ C_I * |p.1| ^ (1 - b0alpha n) ∧
        -- `bound for dV φ II`
        |dV φbg p| ≤ C_I * (|p.2| ^ ((n : ℝ) - 1) * |p.1| ^ (-(1 / 2) : ℝ) + |p.1| ^ ((b0c n) ^ 2 + 1)) ∧
        |dU (dV φbg) p| ≤ C_I * (|p.2| ^ ((n : ℝ) - 1) * |p.1| ^ (-(3 / 2) : ℝ) + |p.1| ^ ((b0c n) ^ 2)) ∧
        -- `bound for du Omega II`
        |dU logQ p| ≤ C_I * |p.1| ^ (-1 : ℝ) ∧
        -- `bound for dV Omega II`
        |dV logQ p| + |dV logQ (uC p.2, p.2)| ≤
          C_I * (|p.1| ^ ((b0c n) ^ 2 + 1) + |p.2| ^ ((n : ℝ) - 1) * |uC p.2| ^ (-(1 / 2) : ℝ)) ∧
        -- `bound for dV2 r II`
        |dV (dV rbg) p| ≤ C_I * (|p.1| ^ (2 * (b0c n) ^ 2 + 3) +
          |p.1| ^ ((b0c n) ^ 2 + 2) * |p.2| ^ ((n : ℝ) - 1) * |uC p.2| ^ (-(1 / 2) : ℝ) +
          |p.2| ^ (2 * (n : ℝ) - 2)) ∧
        -- L.1732
        |dU (dU rbg) p| ≤ C_I * |p.1| ∧
        -- `bound for dV2 φ II`
        |Real.sqrt (rbg p) * dV (dV φbg) p| ≤ C_I * (|p.2| ^ ((n : ℝ) - 2) + |p.1| ^ (2 * (b0c n) ^ 2 + 5 / 2)) ∧
        |dU (dV (dV φbg)) p| ≤
          C_I * (|p.1| ^ (-(3 / 2) : ℝ) * |p.2| ^ ((n : ℝ) - 2) + |p.1| ^ (2 * (b0c n) ^ 2 + 1)) ∧
        -- `bound for dudV Omega II`
        |dU (dV logQ) p| ≤ C_I * (|p.1| ^ ((b0c n) ^ 2) + |p.2| ^ ((n : ℝ) - 1) * |p.1| ^ (-(3 / 2) : ℝ)) ∧
        -- `bound for dV2 Omega II`
        |dV (dV logQ) p| ≤
          C_I * (|p.1| ^ (2 * (b0c n) ^ 2 + 2) + |p.2| ^ ((n : ℝ) - 2) * |uC p.2| ^ (-(1 / 2) : ℝ)) ∧
        -- `bound for 3 der of r II`
        |dU (dU (dV rbg)) p| ≤ C_I * |p.1| ^ ((b0c n) ^ 2) ∧
        |dU (dV (dV rbg)) p| ≤ C_I * (|p.1| ^ (2 * (b0c n) ^ 2 + 2) +
          |p.2| ^ ((n : ℝ) - 1) * |uC p.2| ^ (-(1 / 2) : ℝ) * |p.1| ^ ((b0c n) ^ 2 + 1)) ∧
        -- `bound for dV3 r II`
        |dV (dV (dV rbg)) p| ≤ C_I * (|p.1| ^ (3 * (b0c n) ^ 2 + 4) +
          |p.1| ^ ((b0c n) ^ 2 + 2) * |p.2| ^ ((n : ℝ) - 2) * |uC p.2| ^ (-(1 / 2) : ℝ) +
          |p.2| ^ (2 * (n : ℝ) - 3)) ∧
        -- `bound for dV3 φ II`
        |Real.sqrt (rbg p) * dV (dV (dV φbg)) p| ≤
          C_I * (|p.1| ^ (3 * (b0c n) ^ 2 + 7 / 2) + |p.2| ^ ((n : ℝ) - 3) +
          |p.2| ^ ((n : ℝ) - 2) * |uC p.2| ^ (-(1 / 2) : ℝ) * |p.1| ^ ((b0c n) ^ 2 + 3 / 2)) ∧
        -- `bound for dV3 Omega II`
        |dV (dV (dV logQ)) p| ≤ C_I * (|p.1| ^ (3 * (b0c n) ^ 2 + 3) +
          |p.2| ^ ((n : ℝ) - 2) * |uC p.2| ^ (-(1 / 2) : ℝ) + |p.2| ^ ((n : ℝ) - 3) * |p.1| ^ (-(1 / 2) : ℝ)) ∧
        -- `bound for dV4 r II`
        |dV (dV (dV (dV rbg))) p| ≤ C_I * (|p.1| ^ (4 * (b0c n) ^ 2 + 5) +
          |p.1| ^ ((b0c n) ^ 2 + 2) * |p.2| ^ ((n : ℝ) - 2) * |uC p.2| ^ (-(1 / 2) : ℝ) + |p.2| ^ ((n : ℝ) - 3))) ∧
      (∀ p ∈ D,
        |rbg p+p.1/2| ≤ C_I*|p.1|^((b0c n)^2+2) ∧
        |dU rbg p+1/2| ≤ C_I*|p.1|^(2 : ℕ) ∧
        |dV rbg p-dVa p| ≤ C_I*|dVa p| *|p.1|^(2-b0alpha n)) ∧
      (let RI := B0.regionI n Λ uIn
       let thetaC := fun v =>
         let p := (uCurve (b0c n) Λ v,v)
         Real.sqrt (rbg (toUV n p))*partialV RI (φbg ∘ toUV n) p /
           partialV RI (rbg ∘ toUV n) p
       let phiC := fun u => φbg (u,b0VC n Λ u)
       let approx := phiA (b0c n) Λ thetaC phiC
       let psi := fun p : ℝ × ℝ => φbg p-approx (p.1,b0vOfV n p.2)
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
        C⁻¹ * |Real.log (-p.1)| ≤ |φbg p| ∧ |φbg p| ≤ C * |Real.log (-p.1)| ∧
        C⁻¹ * |p.1|⁻¹ ≤ |partialU (regionExt uIn V0) φbg p| ∧
        |partialU (regionExt uIn V0) φbg p| ≤ C * |p.1|⁻¹ ∧
        (∀ j : ℕ, 1 ≤ j → j ≤ 3 →
          |((partialV (regionExt uIn V0))^[j] φbg) p| ≤
            C * |p.1| ^ ((j : ℝ) * (b0c n ^ 2 + 1))) ∧
        (∀ j : ℕ, 1 ≤ j → j ≤ 3 →
          |((partialV (regionExt uIn V0))^[j - 1]
            (partialU (regionExt uIn V0) (partialV (regionExt uIn V0) φbg))) p| ≤
              C * |p.1| ^ ((j : ℝ) * (b0c n ^ 2 + 1) - 1)) ∧
        |rbg p + p.1 / 2| ≤ C * |p.1| ^ (b0c n ^ 2 + 2) ∧
        |partialU (regionExt uIn V0) rbg p + 1 / 2| ≤
          C * |p.1| ^ (b0c n ^ 2 + 1) ∧
        |partialV (regionExt uIn V0) rbg p - κ / 2 * |p.1| ^ (b0c n ^ 2 + 2)| ≤
          C * (|κ / 2 * |p.1| ^ (b0c n ^ 2 + 2)| * |p.1| ^ (2 - b0alpha n)) ∧
        (∀ i : ℕ, i ≤ 4 → |((partialV (regionExt uIn V0))^[i] rbg) p| ≤
          C * |p.1| ^ ((i : ℝ) * (b0c n ^ 2 + 1) + 1)) ∧
        |partialU (regionExt uIn V0) rbg p| ≤ C ∧
        (∀ i : ℕ, 1 ≤ i → i ≤ 4 →
          |((partialV (regionExt uIn V0))^[i - 1]
            (partialU (regionExt uIn V0) (partialV (regionExt uIn V0) rbg))) p| ≤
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
            C * |p.1| ^ ((j : ℝ) * (b0c n ^ 2 + 1) - 1)))) )
    {W : ℝ} (hW : 0 < W)
    (hWidth : ∀ ε ∈ Icc εa εb, W ≤ bnTildeV n uIn V0 Ω2 rbg ε V0) :
    ∀ {κ₁ : ℝ} {Ω r φ : ℝ → ℝ × ℝ → ℝ} {Dmax : ℝ → Set (ℝ × ℝ)}
      {memberChart : ℝ → ℝ → ℝ},
    let Vcut := fun ε => Function.invFunOn (bnTildeV n uIn V0 Ω2 rbg ε) (Icc 0 V0) W
    let Oold := fun e => bnc09PhysicalConeLapse n uIn V0 e Ω2 rbg
    let chart := fun e => if e ∈ Icc εa εb then bnc01CommonCoordinate n (uEps εa/4)
      else memberChart e
    let X := fun e => chart e (Vcut e)
    let Jv := fun e => Icc (b0VGamma n (uEps e)) (Vcut e)
    let toXi := fun e (p : ℝ × ℝ) => (p.1,chart e p.2)
    let D := fun e => bnc04Domain uIn (uEps e) (X e)
    let Dv := fun e => (Icc uIn (uEps e) ×ˢ Jv e) ∩ toXi e ⁻¹' D e
    let Ωv := fun e (p : ℝ × ℝ) => Ω e (toXi e p) * derivWithin (chart e) (Jv e) p.2
    let rv := fun e p => r e (toXi e p)
    let φv := fun e p => φ e (toXi e p)
    let cone := fun e => {p : ℝ × ℝ | p.1 = uEps e ∧ p.2 ∈ Icc (uEps e) (X e)}
    let initialXi := fun e => {p ∈ D e | p.1=uIn}
    let initialV := fun e => {p ∈ Dv e | p.1=uIn}
    let inv := fun e => Function.invFunOn (chart e) (Icc (b0VGamma n (uEps e)) (Vcut e))
    let Ωd := fun e (p : ℝ × ℝ) =>
      derivWithin (inv e) (Icc (uEps e) (X e)) p.2 * Oold e (inv e p.2)
    let rd := fun e (p : ℝ × ℝ) => rbg (uEps e,inv e p.2)
    let φd := fun e (p : ℝ × ℝ) => (1-e)*φbg (uEps e,inv e p.2)
    ∀ (_hBn05 : ∃ c₀ > 0, ∀ ε ∈ Ioo (0 : ℝ) εStar,
      D ε ⊆ Dmax ε ∧
      IsDoubleNullSolution 3 Λ (D ε) (Ω ε) (r ε) (φ ε) ∧
      IsDoubleNullSolution 3 Λ (Dv ε) (Ωv ε) (rv ε) (φv ε) ∧
      (∀ p ∈ cone ε, Ω ε p=Ωd ε p ∧ r ε p=rd ε p ∧ φ ε p=φd ε p) ∧
      (∀ p ∈ bnc04Domain uIn (Elem.uEps ε) (X ε) ∩ centerLine,
        r ε p=0 ∧ Ω ε p=1 ∧
        partialV (bnc04Domain uIn (Elem.uEps ε) (X ε)) (r ε) p=1/2 ∧
        hawkingMass Λ (bnc04Domain uIn (Elem.uEps ε) (X ε)) (Ω ε) (r ε) p=0 ∧
        φ ε p=(1-ε)*(-(Elem.b0c n)*Real.log (-p.1))) ∧
      (∀ p ∈ bnc04Domain uIn (Elem.uEps ε) (X ε),
        0 < partialV (bnc04Domain uIn (Elem.uEps ε) (X ε)) (r ε) p) ∧
      (∀ p ∈ bnc04Domain uIn (Elem.uEps ε) (X ε), p ∉ centerLine → 0 < r ε p) ∧
      (∀ p ∈ initialXi ε, c₀ ≤ partialV (bnc04Domain uIn (Elem.uEps ε) (X ε)) (r ε) p) ∧
      (∀ p ∈ initialV ε, c₀*κ₁ ≤ partialV (Dv ε) (rv ε) p)),

    let J := Icc εa εb
    let S := fun i ε => bncdClosedPiece n Λ uIn (uEps εa/4) ε (X ε) i
    let ω := fun ε p => Real.log (Ω ε p)
    ∃ w₀ > 0, ∀ η ∈ Ioc 0 w₀,
    ∀ (_hBncD : (∃ K > 0, ∀ ε ∈ J, ∀ i : Fin 6, i.val < 4 → ∀ p ∈ S i ε,
        K⁻¹ ≤ Ω ε p ∧ Ω ε p ≤ K ∧ 0 ≤ r ε p ∧ r ε p ≤ K ∧ |φ ε p| ≤ K ∧
        ∀ f ∈ [r ε,φ ε,ω ε,Ω ε],
          (|partialU (S i ε) f p| + |partialV (S i ε) f p| ≤ K) ∧
          (η/2 ≤ p.2-p.1 →
            (∀ j : ℕ, 1 ≤ j → j ≤ 3 → |((partialV (S i ε))^[j] f) p| ≤ K) ∧
            (∀ j : ℕ, j ≤ 2 → |partialU (S i ε) ((partialV (S i ε))^[j] f) p| ≤ K))) ∧
      (∃ K > 0, ∀ ε ∈ J, ∀ i : Fin 6, ∀ p ∈ S i ε,
        K⁻¹ ≤ Ω ε p ∧ Ω ε p ≤ K ∧ 0 ≤ r ε p ∧ r ε p ≤ K ∧ |φ ε p| ≤ K ∧
        (∀ f ∈ [r ε,φ ε,ω ε,Ω ε],
          (|partialU (S i ε) f p| + |partialV (S i ε) f p| ≤ K) ∧
          (η/2 ≤ p.2-p.1 →
            (∀ j : ℕ, 1 ≤ j → j ≤ 3 → |((partialV (S i ε))^[j] f) p| ≤ K) ∧
            (∀ j : ℕ, j ≤ 2 → |partialU (S i ε) ((partialV (S i ε))^[j] f) p| ≤ K))) ∧
        (4 ≤ i.val → |((partialV (S i ε))^[3] (ω ε)) p| ≤ K)) ∧
      AntitoneOn (fun U : ℝ => U^(-20 : ℝ)) (Ioi 0) ∧
      (∀ ε ∈ J, |uEps ε|^(-20 : ℝ) ≤ (2 : ℝ)^(20/εa) ∧
        ∀ U, |uEps ε| ≤ U → U⁻¹ ≤ (2 : ℝ)^(1/εa) ∧
          U^(-(1/2 : ℝ)) ≤ (2 : ℝ)^(1/(2*εa)))),
    ∀ (_hBnc08Steps13 : ∃ B > 0, ∀ ε ∈ Icc εa εb, ∀ p ∈ D ε,
        |partialU (D ε) (partialU (D ε) (r ε)) p| ≤ B ∧
        |partialU (D ε) (partialU (D ε) (partialU (D ε) (r ε))) p| ≤ B ∧
        (η/2 < p.2-p.1 → |partialU (D ε) (partialU (D ε) (φ ε)) p| ≤ B) ∧
        |partialU (D ε) (partialU (D ε) (fun q => Real.log (Ω ε q))) p| ≤ B),
      ∃ m > 0, ∃ C > 0, ∃ L : NNReal, ∀ {ε₀ : ℝ} {εn : ℕ → ℝ},
      ε₀ ∈ Icc εa εb → (∀ n, εn n ∈ Icc εa εb) → Tendsto εn atTop (𝓝 ε₀) →
      let Dn := fun n => D (εn n)
      let S := fun n => Dn n ∩ {p : ℝ × ℝ | η/2 ≤ p.2-p.1}
      let ω := fun n p => Real.log (Ω (εn n) p)
      let y := fun n => partialU (Dn n) (partialU (Dn n) (φ (εn n)))
      let z := fun n => partialU (Dn n) (partialU (Dn n) (ω n))
    (∀ n p, p ∈ S n →
      let I := Icc (uEps (εn n)) (X (εn n))
      let Slope := (fun ξ => derivWithin (fun t => r (εn n) (uEps (εn n),t)) I ξ) '' I
      0 < min (1/2 : ℝ) (sInf Slope) ∧
        min (1/2 : ℝ) (sInf Slope) ≤ partialV (Dn n) (r (εn n)) p) ∧
    (∀ n p, p ∈ S n →
      C⁻¹ ≤ Ω (εn n) p ∧ m ≤ partialV (Dn n) (r (εn n)) p ∧ m*(η/2) ≤ r (εn n) p ∧
      ∀ f ∈ [Ω (εn n),r (εn n),φ (εn n),ω n], ∀ w : List Bool, w.length ≤ 2 →
        |wordPartial (Dn n) w f p| ≤ C) ∧
    (∀ n p, p ∈ S n →
      let G := -(partialU (Dn n) (r (εn n)) p * partialV (Dn n) (φ (εn n)) p +
        partialV (Dn n) (r (εn n)) p * partialU (Dn n) (φ (εn n)) p)/(2*r (εn n) p)
      partialU (Dn n) (partialV (Dn n) (r (εn n))) p ≤ 0 ∧
      partialV (Dn n) (y n) p =
        -(partialV (Dn n) (r (εn n)) p/(2*r (εn n) p))*y n p -
        (3*partialU (Dn n) (r (εn n)) p*G +
          partialU (Dn n) (partialU (Dn n) (r (εn n))) p*partialV (Dn n) (φ (εn n)) p +
          partialU (Dn n) (partialV (Dn n) (r (εn n))) p*partialU (Dn n) (φ (εn n)) p)/
          (2*r (εn n) p) ∧
      partialV (Dn n) (z n) p =
        -(y n p*partialV (Dn n) (φ (εn n)) p + partialU (Dn n) (φ (εn n)) p*G) +
          Λ/2*partialU (Dn n) (Ω (εn n)) p) ∧
    (∀ n,
      LipschitzOnWith L (partialV (Dn n) (partialV (Dn n) (φ (εn n)))) (S n) ∧
      LipschitzOnWith L (partialV (Dn n) (partialV (Dn n) (ω n))) (S n) ∧
      LipschitzOnWith L (partialU (Dn n) (partialV (Dn n) (ω n))) (S n) ∧
      LipschitzOnWith L (fun p =>
        -(partialU (Dn n) (r (εn n)) p*partialV (Dn n) (φ (εn n)) p+
          partialV (Dn n) (r (εn n)) p*partialU (Dn n) (φ (εn n)) p)/(2*r (εn n) p)) (S n) ∧
      LipschitzOnWith L (partialU (Dn n) (partialU (Dn n) (r (εn n)))) (S n) ∧
      LipschitzOnWith L (partialU (Dn n) (partialV (Dn n) (r (εn n)))) (S n) ∧
      LipschitzOnWith L (partialV (Dn n) (partialV (Dn n) (r (εn n)))) (S n)) ∧
    ∀ ε > 0, ∃ d > 0, ∀ n, ∀ p ∈ S n, ∀ q ∈ S n, dist p q < d →
      |y n p-y n q| < ε ∧ |z n p-z n q| < ε := by
  intro κ₁ Ω r φ Dmax memberChart Vcut Oold chart X Jv toXi D Dv Ωv rv φv cone initialXi initialV inv Ωd rd φd
    hBn05 J pieces ω
  obtain ⟨d,hd,hBulk⟩ := bnc0907_bulk_at_compact_chart_of_full_inputs hn
    hΛ huIn hu1 hV0 hab hJ hB0Bg hW hWidth
    (κ₁ := κ₁) (Ω := Ω) (r := r) (φ := φ) (Dmax := Dmax) (memberChart := memberChart) hBn05
  refine ⟨d,hd,?_⟩
  intro η hη hD hSteps
  obtain ⟨m,hm,C,hC,L,hEst⟩ := hBulk η hη hD hSteps
  refine ⟨m,hm,C,hC,L,?_⟩
  intro ε₀ εn hε₀ hmem hlim Dn S ωn y z
  obtain ⟨hBound,hEq,hLip,hMod⟩ := hEst hε₀ hmem hlim
  obtain ⟨_,_,hf⟩ := hBn05
  refine ⟨?_,hBound,hEq,hLip,?_⟩
  · intro k p hp
    let ε := εn k
    let c := uEps ε
    let I := Icc c (X ε)
    have he := hJ (hmem k)
    have heStar : ε ∈ Ioo 0 εStar := ⟨he.1,he.2.trans_le
      ((min_le_left _ _).trans (min_le_right _ _))⟩
    have heCap : ε < eps1 uIn := he.2.trans_le (by simp [bncFamilyCutoff,min_le_iff])
    have hLeft : uIn < c :=
      ((bn01_between_iff huIn (lt_of_lt_of_le (neg_lt_neg hu1) (neg_abs_le _)) he.1).mpr heCap).1
    have hRight : c < X ε := by
      have hX' : X ε = bnc01CommonCoordinate n (uEps εa/4) (Vcut ε) := by
        have heJ : ε ∈ Icc εa εb := hmem k
        simp only [X,chart,ite_eq_left heJ]
      have hTime (t : ℝ) (ht : t ∈ J) : uEps t ∈ Ico uIn 0 := by
        have ht' := hJ ht
        have hcap : t < eps1 uIn := ht'.2.trans_le (by simp [bncFamilyCutoff,min_le_iff])
        exact ⟨((bn01_between_iff huIn (lt_of_lt_of_le (neg_lt_neg hu1) (neg_abs_le _)) ht'.1).mpr
          hcap).1.le,uEps_neg ht'.1⟩
      have hExt : ∀ p ∈ regionExt uIn V0, 0 < partialV (regionExt uIn V0) rbg p :=
        fun p hp => (hB0Bg.2.2.1 p hp).2.trans_le (hB0Bg.2.2.1 p hp).1
      have hea := (hJ ⟨le_rfl,hab⟩).1
      obtain ⟨hc,_⟩ := bncdR_actual_cutoff_continuous hab hea hV0 hW.le
        hTime hB0Bg.1.1 hExt hWidth
      rw [hX']
      exact bncdThm_common_cut_after_centre (by omega : 1 ≤ n) hea (hmem k).1 (hc (hmem k)).1
    have hs : IsDoubleNullSolution 3 Λ (D ε) (Ω ε) (r ε) (φ ε) := (hf ε heStar).2.1
    have hTop (ξ : ℝ) (hξ : ξ ∈ I) : (c,ξ) ∈ D ε := ⟨hLeft.le,le_rfl,hξ.1,hξ.2⟩
    let dr := fun ξ => derivWithin (fun t => r ε (c,t)) I ξ
    have hd (ξ : ℝ) (hξ : ξ ∈ I) : dr ξ = partialV (D ε) (r ε) (c,ξ) :=
      (GammaCe.trace_hasDerivWithinAt hTop
        (hs.2.2.2.1.differentiableOn (by norm_num) _ (hTop ξ hξ))).derivWithin
          (uniqueDiffOn_Icc hRight ξ hξ)
    have hc : ContinuousOn dr I := by
      apply ((Calc.contDiffOn_partialV hs.2.1 hs.2.2.2.1).continuousOn.comp
        (continuousOn_const.prodMk continuousOn_id) hTop).congr
      intro ξ hξ
      exact hd ξ hξ
    obtain ⟨ξ,hξ,hMin⟩ := (isCompact_Icc (α := ℝ)).exists_isMinOn
      (nonempty_Icc.mpr hRight.le) hc
    have hPos (t : ℝ) (ht : t ∈ I) : 0 < dr t := by
      rw [hd t ht]
      exact (hf ε heStar).2.2.2.2.2.1 (c,t) (hTop t ht)
    have hb : BddBelow (dr '' I) := (isCompact_Icc.image_of_continuousOn hc).bddBelow
    have hInf : 0 < sInf (dr '' I) := (hPos ξ hξ).trans_le
      (le_csInf (show (dr '' I).Nonempty from ⟨dr ξ,mem_image_of_mem dr hξ⟩) (by
        rintro _ ⟨t,ht,rfl⟩
        exact hMin ht))
    have lower := Tr215.bndPosp hΛ hLeft hRight hInf hs
      (a := fun t => (1-ε)*(-(b0c n)*Real.log (-t)))
      (fun q hq hdiag =>
        let hh := (hf ε heStar).2.2.2.2.1 q ⟨hq,hdiag⟩
        ⟨hh.1,hh.2.2.1,hh.2.1,hh.2.2.2.2⟩)
      (fun t ht => csInf_le hb (mem_image_of_mem dr ht))
    exact ⟨lt_min (by norm_num) hInf,(lower p hp.1).2⟩

  · intro e he
    obtain ⟨d,hd,hLate⟩ := hMod e he
    obtain ⟨N,hN⟩ := eventually_atTop.mp hLate
    have hAt (k : ℕ) : ∃ t > 0, ∀ p ∈ S k, ∀ q ∈ S k, dist p q < t →
        |y k p-y k q| < e ∧ |z k p-z k q| < e := by
      have hk : εn k ∈ Ioo 0 εStar := ⟨(hJ (hmem k)).1,(hJ (hmem k)).2.trans_le
        ((min_le_left _ _).trans (min_le_right _ _))⟩
      have hs := (hf (εn k) hk).2.1
      have hy : ContinuousOn (y k) (Dn k) := by
        change ContinuousOn (wordPartial (Dn k) [true,true] (φ (εn k))) (Dn k)
        exact (Gt10Ck.contDiffOn_wordPartial hs.2.1 [true,true] 0
          (hs.2.2.2.2.1.of_le (by norm_num))).continuousOn
      have hz : ContinuousOn (z k) (Dn k) := by
        have hw := hs.2.2.1.log (fun p hp => (hs.2.2.2.2.2.1 p hp).ne')
        change ContinuousOn (wordPartial (Dn k) [true,true] (ωn k)) (Dn k)
        exact (Gt10Ck.contDiffOn_wordPartial hs.2.1 [true,true] 0
          (hw.of_le (by norm_num))).continuousOn
      have hCompact : IsCompact (Dn k) := bnc05_polygon_compact _ _ _
      obtain ⟨t,ht,hUniform⟩ :=
        Metric.uniformContinuousOn_iff.mp (hCompact.uniformContinuousOn_of_continuous
          (hy.prodMk hz)) e he
      refine ⟨t,ht,fun p hp q hq hd => ?_⟩
      have hh := hUniform p hp.1 q hq.1 hd
      rw [Prod.dist_eq,max_lt_iff] at hh
      exact hh
    have hFinite (n : ℕ) : ∃ t > 0, ∀ k < n, ∀ p ∈ S k, ∀ q ∈ S k, dist p q < t →
        |y k p-y k q| < e ∧ |z k p-z k q| < e := by
      induction n with
      | zero => exact ⟨1,one_pos,fun k hk => (Nat.not_lt_zero k hk).elim⟩
      | succ n ih =>
        obtain ⟨t,ht,hold⟩ := ih
        obtain ⟨s,hs,hnew⟩ := hAt n
        refine ⟨min t s,lt_min ht hs,?_⟩
        intro k hk p hp q hq ht'
        rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hk' | rfl
        · exact hold k hk' p hp q hq (ht'.trans_le (min_le_left _ _))
        · exact hnew p hp q hq (ht'.trans_le (min_le_right _ _))
    obtain ⟨t,ht,hEarly⟩ := hFinite N
    refine ⟨min t d,lt_min ht hd,?_⟩
    intro k p hp q hq hr
    rcases lt_or_ge k N with hk | hk
    · exact hEarly k hk p hp q hq (hr.trans_le (min_le_left _ _))
    · exact hN k hk p hp q hq (hr.trans_le (min_le_right _ _))

end CriticalCollapse.FrontierBNC
