module

public import CriticalCollapse.Proofs.BnChainD.CompactWindowCornerEstimates
public import CriticalCollapse.Proofs.BnChainD.ParameterQuadrantLimit

@[expose] public section
set_option autoImplicit false

namespace CriticalCollapse.BnChainD

open Set Filter Topology B0 B0x287 B0ChainB Bnc181 Gcc258 CentreExt GGGou2 Elem
  B03265 Loc4 Bnc04b Bnc04d SmallSet2.Unique BnChainA BnChainB BnChainC GtCt14
  YClass DoubleNull AxcK3Verified

private theorem retainedVerticalJetLimit {a b H ε₀ : ℝ} {εn : ℕ → ℝ}
    {k : ℕ} {F : ℝ × ℝ → ℝ} (hH : 0 < H)
    (hε₀ : ε₀ ∈ Icc a b) (hmem : ∀ l, εn l ∈ Icc a b)
    (hl : Tendsto εn atTop (𝓝 ε₀))
    (hF : ContDiffOn ℝ k F (Icc a b ×ˢ Icc 0 H)) :
    ∀ j ≤ k, TendstoUniformlyOn
      (fun l => iteratedDerivWithin j (fun t => F (εn l,t)) (Icc 0 H))
      (iteratedDerivWithin j (fun t => F (ε₀,t)) (Icc 0 H)) atTop (Icc 0 H) := by
  intro j hj
  rcases lt_or_ge a b with hab | hba
  · let S := Icc a b ×ˢ Icc (0 : ℝ) H
    have hI := uniqueDiffOn_Icc hH
    have hS : UniqueDiffOn ℝ S := (uniqueDiffOn_Icc hab).prod hI
    have hFj : ContDiffOn ℝ j F S := hF.of_le (by exact_mod_cast hj)
    let G := ((partialV S)^[j] F)
    have hG : ContinuousOn G S := by
      apply (Loc4.contDiffOn_iterate_dirD (e := (0,1)) hS j 0 _).continuousOn
      simpa using hFj
    rw [Metric.tendstoUniformlyOn_iff]
    intro ρ hρ
    obtain ⟨δ,hδ,hclose⟩ := Metric.uniformContinuousOn_iff.mp
      ((isCompact_Icc.prod isCompact_Icc).uniformContinuousOn_of_continuous hG) ρ hρ
    filter_upwards [Metric.tendsto_nhds.mp hl δ hδ] with l hnear t ht
    rw [Prio9.bn06_null_line_jets hS hI _ (fun v hv => ⟨hε₀,hv⟩) j hFj t ht,
      Prio9.bn06_null_line_jets hS hI _ (fun v hv => ⟨hmem l,hv⟩) j hFj t ht]
    apply hclose _ ⟨hε₀,ht⟩ _ ⟨hmem l,ht⟩
    simpa [Prod.dist_eq, dist_comm] using hnear
  · rw [Metric.tendstoUniformlyOn_iff]
    intro ρ hρ
    filter_upwards [] with l t _
    have he : εn l = ε₀ :=
      (le_antisymm ((hmem l).2.trans hba) (hmem l).1).trans
        (le_antisymm (hε₀.2.trans hba) hε₀.1).symm
    simpa [he] using hρ

/-- Graph node BNC09-06. The family is represented
in the one fixed chart on its compact reference window. Outside that
window each member retains its own chart. Apply the full BN-05
conclusion and obtain the translated limits and the fixed-left limit
for widths up to the common quadrant width. -/
theorem bnc0906_window_at_compact_chart_of_full_bn05 (N : ℕ) (hn : 4 ≤ N) (Λ : ℝ) (hΛ : Λ < 0)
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
    ∀ {κ₁ : ℝ} {Ω r φ : ℝ → ℝ × ℝ → ℝ} {Dmax : ℝ → Set (ℝ × ℝ)}
      {memberChart : ℝ → ℝ → ℝ},
    let Oold := fun e => bnc09PhysicalConeLapse N uIn V0 e Ω2 rbg
    let chart := fun e => if e ∈ Icc εa εb then bnc01CommonCoordinate N (uEps εa/4)
      else memberChart e
    let X := fun e => chart e (Vcut e)
    let Jv := fun e => Icc (b0VGamma N (uEps e)) (Vcut e)
    let toXi := fun e (p : ℝ × ℝ) => (p.1,chart e p.2)
    let D := fun e => bnc04Domain uIn (uEps e) (X e)
    let Dv := fun e => (Icc uIn (uEps e) ×ˢ Jv e) ∩ toXi e ⁻¹' D e
    let Ωv := fun e (p : ℝ × ℝ) => Ω e (toXi e p) * derivWithin (chart e) (Jv e) p.2
    let rv := fun e p => r e (toXi e p)
    let φv := fun e p => φ e (toXi e p)
    let initialXi := fun e => {p ∈ D e | p.1=uIn}
    let initialV := fun e => {p ∈ Dv e | p.1=uIn}
    let inv := fun e => Function.invFunOn (chart e) (Icc (b0VGamma N (uEps e)) (Vcut e))
    let Ωd := fun e (p : ℝ × ℝ) =>
      derivWithin (inv e) (Icc (uEps e) (X e)) p.2 * Oold e (inv e p.2)
    let rd := fun e (p : ℝ × ℝ) => rbg (uEps e,inv e p.2)
    let φd := fun e (p : ℝ × ℝ) => (1-e)*φbg (uEps e,inv e p.2)
    ∀ (_hBn05 : ∃ c₀ > 0, ∀ ε ∈ Ioo (0 : ℝ) εStar,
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
    ∃ d > 0, (∀ ε ∈ Icc εa εb, uIn+d ≤ uEps ε ∧ uEps ε+d ≤ X ε) ∧
    ∀ δL ∈ Ioc 0 d, ∀ θ ∈ Ioc 0 d, ∀ s ∈ Ioo 0 (uEps εb-uIn),
      ∀ {ε₀ : ℝ} {εn : ℕ → ℝ},
      ε₀ ∈ Icc εa εb → (∀ k, εn k ∈ Icc εa εb) → Tendsto εn atTop (𝓝 ε₀) →
      let W := {p : ℝ × ℝ | p.2 ≤ 0 ∧ 0 ≤ p.1+p.2 ∧ p.1+p.2 ≤ min δL θ ∧ p.1 ≤ s} ∪
        (Icc 0 θ ×ˢ Icc 0 θ)
      let τ := fun ε => bnc0906Translate (uEps ε)
      let L := leftStrip uIn (uEps ε₀) δL ∩ {p | p.1 ≤ uEps ε₀-s/2}
      UniformJetLimit 3 W (fun k => r (εn k) ∘ τ (εn k)) (r ε₀ ∘ τ ε₀) ∧
      UniformJetLimit 2 W (fun k => Ω (εn k) ∘ τ (εn k)) (Ω ε₀ ∘ τ ε₀) ∧
      UniformJetLimit 2 W (fun k => φ (εn k) ∘ τ (εn k)) (φ ε₀ ∘ τ ε₀) ∧
      UniformJetLimit 2 L (fun k => Ω (εn k)) (Ω ε₀) ∧
      UniformJetLimit 2 L (fun k => r (εn k)) (r ε₀) ∧
      UniformJetLimit 2 L (fun k => φ (εn k)) (φ ε₀) := by
  intro εa εb ε₂ εStar Vsharp P hab hJ hVsharp hWidth Vcut
    κ₁ Ω r φ Dmax memberChart Oold chart X Jv toXi D Dv Ωv rv φv initialXi initialV inv Ωd rd φd hBn05
  let J := Icc εa εb
  have hbg := hB0Bg.1
  have hRange (ε : ℝ) (he : ε ∈ J) : ε ∈ Ioo (0 : ℝ) εStar :=
    ⟨(hJ he).1,(hJ he).2.trans_le ((min_le_left _ _).trans (min_le_right _ _))⟩
  obtain ⟨C,hC,η,hη,hηsrc,hGeoFixed⟩ :=
    bnc0906_corner_estimates_on_compact_family_of_full_bn05 N hn Λ hΛ huIn hu1 hV0
      hB0Bg hab hJ hVsharp hWidth (κ₁ := κ₁) (Ω := Ω) (r := r) (φ := φ)
      (Dmax := Dmax) (by
        obtain ⟨c₀,hc₀,hFamily⟩ := hBn05
        refine ⟨c₀,hc₀,?_⟩
        intro ε he
        have h := hFamily ε (hRange ε he)
        simpa only [D,Dv,X,toXi,Ωv,rv,φv,initialXi,initialV,inv,Ωd,rd,φd,
          Vcut,chart,Oold,ite_eq_left he,Function.comp_apply] using h)
  have hGeo (ε : ℝ) (he : ε ∈ J) :
      let c := uEps ε
      let Q := bncQuadrant c η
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
    have he' : ε ∈ Icc εa εb := he
    simpa only [X,chart,ite_eq_left he',Vcut,Function.comp_apply] using hGeoFixed ε he
  let Q := fun ε : J => bncQuadrant (uEps ε) η
  have hεa : 0 < εa := (hJ ⟨le_rfl,hab⟩).1
  have hε (ε : ℝ) (he : ε ∈ J) : ε ∈ Ioo (0 : ℝ) εStar :=
    ⟨(hJ he).1,(hJ he).2.trans_le ((min_le_left _ _).trans (min_le_right _ _))⟩
  have hfull := hBn05
  obtain ⟨_,_,hfamily⟩ := hBn05
  have hsol (ε : ℝ) (he : ε ∈ J) :
      IsDoubleNullSolution 3 Λ (D ε) (Ω ε) (r ε) (φ ε) :=
    (hfamily ε (hε ε he)).2.1
  have hSub (ε : J) : Q ε ⊆ D ε := by
    intro p hp
    exact ⟨by linarith [hp.1.1,(hGeo ε ε.2).1],hp.1.2,hp.1.2.trans hp.2.1,
      hp.2.2.trans (hGeo ε ε.2).2.1⟩
  have hsolQ (ε : J) : IsDoubleNullSolution 2 Λ (Q ε) (Ω ε) (r ε) (φ ε) := by
    obtain ⟨_,hu,hΩ,hr,hφ,hpos,heq⟩ := hsol ε ε.2
    exact Model2.isDoubleNullSolution_mono
      ⟨by decide,hu,hΩ.of_le (by norm_num),hr.of_le (by norm_num),
        hφ.of_le (by norm_num),hpos,heq⟩ (hSub ε) (bnc0904_closed_calculus (uEps ε) hη).1
  have hvertex (ε : J) :
      r ε (uEps ε,uEps ε) = 0 ∧ partialU (Q ε) (r ε) (uEps ε,uEps ε) = -(1/2 : ℝ) ∧
      partialV (Q ε) (r ε) (uEps ε,uEps ε) = 1/2 :=
    bnc0906_quadrant_vertex_of_centre hη (hGeo ε ε.2).1 (hGeo ε ε.2).2.1
      (hsol ε ε.2) (fun p hp => by
        obtain ⟨hr,hΩ,hV,hm,_⟩ := (hfamily ε (hε ε ε.2)).2.2.2.2.1 p hp
        exact ⟨hr,hΩ,hV,hm⟩)
  obtain ⟨d,hd,hlimit⟩ := bnc0906_uniform_quadrant_from_corner_estimates
    (c := fun ε : J => uEps ε) hΛ hη hC.le hsolQ hvertex (fun ε => (hGeo ε ε.2).2.2.2)
  have hηL : η ≤ bncLeftWidth (b0c N) Λ uIn εa εb := by
    have h := hηsrc.trans (min_le_left _ _)
    have hwidth : 0 < bncLeftWidth (b0c N) Λ uIn εa εb := by linarith
    linarith
  let S := J ×ˢ Icc 0 η
  let edge (ε t : ℝ) := (uEps ε,uEps ε+t)
  let E (p : ℝ × ℝ) := edge p.1 p.2
  let rB (p : ℝ × ℝ) := rbg (toUV N p)
  let φB (p : ℝ × ℝ) := φbg (toUV N p)
  let slope := partialV (b0D uIn) rB
  let R (p : ℝ × ℝ) := rB (E p)
  let F (p : ℝ × ℝ) := (1-p.1)*φB (E p)
  let W (p : ℝ × ℝ) := (1-p.1)^2 *
    Real.log (paperLapse N Ω2 (E p) / slope (E p)) +
    Real.log (slope (E p)) + p.1*(2-p.1)*Real.log 2
  have hEB : MapsTo E S (b0D uIn) := by
    intro p hp
    have hRef := (bnc0903_reference_interval (q := b0c N) hΛ hab hJ huIn hu1 hp.1).2.2.1
    have hAnti := bn01_strictAntiOn.antitoneOn hεa (hJ hp.1).1 hp.1.1
    change uIn ≤ uEps p.1 ∧ uEps p.1 ≤ uEps p.1+p.2 ∧ uEps p.1+p.2 < 0
    exact ⟨by linarith [(hGeo p.1 hp.1).1],by linarith [hp.2.1],
      by linarith [hp.2.2,hηsrc,uEps_neg hεa]⟩
  have hu : ContDiffOn ℝ 4 (fun p : ℝ × ℝ => uEps p.1) S := by
    unfold uEps
    exact ((contDiffOn_const.rpow ((contDiffOn_const.div contDiffOn_fst
      (fun p hp => (hJ hp.1).1.ne')).neg) (fun _ _ => by norm_num))).neg
  have hE4 : ContDiffOn ℝ 4 E S := hu.prodMk (hu.add contDiffOn_snd)
  have hE3 : ContDiffOn ℝ 3 E S := hE4.of_le (by norm_num)
  have hR : ContDiffOn ℝ 4 R S := (hbg.2.1 4).2.1.comp hE4 hEB
  have hF : ContDiffOn ℝ 3 F S :=
    (contDiffOn_const.sub contDiffOn_fst).mul ((hbg.2.1 3).2.2.comp hE3 hEB)
  obtain ⟨hpSol,_,_⟩ := Prio9.bn06_backgroundChart hn huIn hV0 hbg.1
  have hMono := b0Mono_fromSolution_of_inputs hn hΛ huIn hV0 hbg
  have hSlope (p : ℝ × ℝ) (hp : p ∈ S) : 0 < slope (E p) :=
    (by norm_num : (0:ℝ) < 1/2).trans_le (hMono _ (hEB hp)).2.1
  have hSl : ContDiffOn ℝ 3 (slope ∘ E) S :=
    (DoubleNull.contDiffOn_partialV (n := 3) (hbg.2.1 4).2.1 hpSol.2.1).comp hE3 hEB
  have hLog : ContDiffOn ℝ 3 (fun p => Real.log (paperLapse N Ω2 (E p) / slope (E p))) S :=
    ((((hbg.2.1 3).1.comp hE3 hEB).div hSl (fun p hp => (hSlope p hp).ne')).log
      (fun p hp => (div_pos (hpSol.2.2.2.2.2.1 _ (hEB hp)) (hSlope p hp)).ne'))
  have hW : ContDiffOn ℝ 3 W S :=
    (((show ContDiffOn ℝ 3 (fun p : ℝ × ℝ => (1-p.1)^2) S by fun_prop).mul hLog).add
      (hSl.log fun p hp => (hSlope p hp).ne')).add (by fun_prop)
  have hDeta (ε : ℝ) (he : ε ∈ J) : uEps ε+η ≤ X ε := (hGeo ε he).2.1
  have hGap : d ≤ uEps εb-uIn := by
    linarith [hd.2,(hGeo εb ⟨hab,le_rfl⟩).1]
  refine ⟨d,hd.1,fun ε he => ⟨?_,?_⟩,?_⟩
  · linarith [hd.2,(hGeo ε he).1]
  · linarith [hd.2,hDeta ε he]
  intro δL hδL θ hθ s hs ε₀ εn hε₀ hmem hl
  let T := quadrant η
  let τ := fun ε => bnc0906Translate (uEps ε)
  let ω := fun ε p => Real.log (Ω ε p)
  let A := ({0} : Set ℝ) ×ˢ Icc 0 η
  have hA : A ⊆ T := by
    intro p hp
    exact ⟨by rw [mem_singleton_iff.mp hp.1]; exact ⟨le_rfl,hη.le⟩,hp.2⟩
  have hτ (ε : ℝ) (he : ε ∈ J) : MapsTo (τ ε) T (D ε) := by
    intro p hp
    obtain ⟨⟨hx,hx'⟩,⟨hy,hy'⟩⟩ := hp
    change uIn ≤ uEps ε-p.1 ∧ uEps ε-p.1 ≤ uEps ε ∧
      uEps ε-p.1 ≤ uEps ε+p.2 ∧ uEps ε+p.2 ≤ X ε
    exact ⟨by linarith [(hGeo ε he).1],by linarith,by linarith,by linarith [hDeta ε he]⟩
  have hword (U : Set (ℝ × ℝ)) (f : ℝ × ℝ → ℝ) (j : ℕ) :
      wordPartial U (List.replicate j false) f = (partialV U)^[j] f := by
    induction j with
    | zero => rfl
    | succ j ih => rw [List.replicate_succ,wordPartial,ih,Function.iterate_succ_apply']
  have traceLimit {f : ℝ → ℝ × ℝ → ℝ} {G : ℝ × ℝ → ℝ} {k : ℕ}
      (hf : ∀ ε ∈ J, ContDiffOn ℝ k (f ε) (D ε)) (hG : ContDiffOn ℝ k G S)
      (hEq : ∀ ε ∈ J, EqOn (fun t => G (ε,t)) (fun t => f ε (edge ε t)) (Icc 0 η)) :
      ∀ j ≤ k, TendstoUniformlyOn
        (fun l => wordPartial T (List.replicate j false) (f (εn l) ∘ τ (εn l)))
        (wordPartial T (List.replicate j false) (f ε₀ ∘ τ ε₀)) atTop A := by
    intro j hj
    have hreg (ε : ℝ) (he : ε ∈ J) : ContDiffOn ℝ j (f ε) (D ε) :=
      (hf ε he).of_le (by exact_mod_cast hj)
    have hJet (ε : ℝ) (he : ε ∈ J) (t : ℝ) (ht : t ∈ Icc 0 η) :
        iteratedDerivWithin j (fun y => G (ε,y)) (Icc 0 η) t =
          ((partialV (D ε))^[j] (f ε)) (edge ε t) :=
      (iteratedDerivWithin_congr (hEq ε he) ht).trans
        (Bnc293.bnc09RpLoc_trace_v (hsol ε he).2.1 hη
          (fun t ht => by
            change uIn ≤ uEps ε ∧ uEps ε ≤ uEps ε ∧ uEps ε ≤ uEps ε+t ∧ uEps ε+t ≤ X ε
            exact ⟨by linarith [(hGeo ε he).1],le_rfl,
              by linarith [ht.1],by linarith [ht.2,hDeta ε he]⟩)
          j (hreg ε he) t ht)
    have hlim := ((retainedVerticalJetLimit hη hε₀ hmem hl hG j hj).congr
      (Eventually.of_forall fun l t ht => hJet _ (hmem l) t ht)).congr_right
      (fun t ht => hJet _ hε₀ t ht)
    apply bnc0906_reflected_edge_words hη hA _
      (fun l => (hsol _ (hmem l)).2.1) (hsol _ hε₀).2.1
      (fun l => hτ _ (hmem l)) (hτ _ hε₀)
      (fun l => by simpa using hreg _ (hmem l)) (by simpa using hreg _ hε₀)
    rw [Metric.tendstoUniformlyOn_iff] at hlim ⊢
    intro ρ hρ
    filter_upwards [hlim ρ hρ] with l hl p hp
    have hp₁ : p.1 = 0 := mem_singleton_iff.mp hp.1
    simpa only [Function.comp_apply,hword,τ,bnc0906Translate,hp₁,sub_zero,edge] using hl p.2 hp.2
  have hlog (ε : ℝ) (he : ε ∈ J) : ContDiffOn ℝ 3 (ω ε) (D ε) :=
    ((hsol ε he).2.2.1.log (fun p hp => ((hsol ε he).2.2.2.2.2.1 p hp).ne'))
  have outR := traceLimit (fun ε he => (hsol ε he).2.2.2.1) hR
    (fun ε he t ht => ((hGeo ε he).2.2.1 t ht).1.symm)
  have outF := traceLimit (fun ε he => (hsol ε he).2.2.2.2.1) hF
    (fun ε he t ht => ((hGeo ε he).2.2.1 t ht).2.1.symm)
  have outW := traceLimit hlog hW
    (fun ε he t ht => ((hGeo ε he).2.2.1 t ht).2.2.symm)
  have hq := (b0Par_c_pos N hn).le
  have hin := bnc0906_actual_reflected_left_edge_of_bn05 (q := b0c N)
    (a := uIn) (X := X) (Ω := Ω) (r := r) (φ := φ)
    (cone := fun ε => {p : ℝ × ℝ | p.1 = uEps ε ∧ p.2 ∈ Icc (uEps ε) (X ε)})
    hq hΛ huIn hu1 hJ hε₀ hmem hl hη hηL hDeta hfull
  have lowerEdge := hlimit d ⟨hd.1,le_rfl⟩ (i₀ := ⟨ε₀,hε₀⟩) (i := fun k => ⟨εn k,hmem k⟩)
    (by
      intro w hw g hg
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hg
      rcases hg with rfl | rfl | rfl
      · exact hin.1 w (hw.trans (by decide))
      · exact hin.2.1 w hw
      · exact hin.2.2 w hw)
    (by
      intro j hj g hg
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hg
      rcases hg with rfl | rfl | rfl
      · exact outR j (hj.trans (by decide))
      · exact outW j (hj.trans (by decide))
      · exact outF j (hj.trans (by decide)))
  exact bnc0906_full_left_window_of_quadrant_of_inputs
    (q := b0c N) (a := uIn) (X := X) (Ω := Ω) (r := r) (φ := φ)
    hq hΛ hu1 hJ hε₀ hmem hl hδL.1 hd.1 hδL.2
    (hδL.2.trans (hd.2.trans hηL)) hGap hs
    (fun ε he => (add_le_add_right hd.2 _).trans (hDeta ε he))
    hfull lowerEdge θ hθ

end CriticalCollapse.BnChainD
