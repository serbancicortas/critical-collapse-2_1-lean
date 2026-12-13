module

public import CriticalCollapse.Proofs.BnChainB.CoveringClosedRadial
public import CriticalCollapse.Proofs.BnChainB.Backward
public import CriticalCollapse.Proofs.BnChainA.CommonCoordinate
public import CriticalCollapse.Proofs.BnChainA.ChartDiffeomorphism
public import CriticalCollapse.Proofs.BnChainB.HalfWidthInverse
public import CriticalCollapse.Proofs.GammaCe.GammaFormula
public import CriticalCollapse.Proofs.BnChainB.RadialInterval
public import CriticalCollapse.Proofs.BnChainB.SourceChartCore

@[expose] public section
set_option autoImplicit false

namespace CriticalCollapse.BnChainC

open Set Filter Topology Function Geom DoubleNull BnChainA BnChainB B0 B0x287 B0ChainB Elem
open scoped ContDiff

/-- Graph node BN-10(iv).
Restrict the closed model solution to its initial ray and build the
inverse on the entire attained radius interval. -/
private theorem d6InitialRayInverse {Λ a b endpoint rIn μ : ℝ}
    {Ω r φ : ℝ × ℝ → ℝ} (hab : a ≤ b) (hEnd : a < endpoint)
    (hrIn : 0 < rIn) (hμ : 0 < μ)
    (hSol : IsDoubleNullSolution 3 Λ (kM a b endpoint) Ω r φ)
    (hPos : ∀ p ∈ kM a b endpoint, 0 < partialV (kM a b endpoint) r p)
    (hZero : r (a,a) = 0) (hReach : rIn+μ ≤ r (a,endpoint)) :
    let R := fun ξ => r (a,ξ)
    let source := Icc a endpoint
    let range := Icc 0 (r (a,endpoint))
    let ξ := invFunOn R source
    ContDiffOn ℝ 4 R source ∧ StrictMonoOn R source ∧ BijOn R source range ∧
    Icc 0 (rIn+μ) ⊆ range ∧ ContDiffOn ℝ 4 ξ range ∧
    InvOn ξ R source range ∧ MapsTo ξ (Icc 0 rIn) source ∧
    EqOn (coneDatum a a endpoint r φ) (fun ρ => φ (a,ξ ρ)) (Icc 0 rIn) := by
  intro R source range ξ
  have hLine (s : ℝ) (hs : s ∈ source) : (a,s) ∈ kM a b endpoint :=
    ⟨le_rfl,hab,hs.1,hs.2⟩
  have hR : ContDiffOn ℝ 4 R source :=
    hSol.2.2.2.1.comp (contDiffOn_const.prodMk contDiffOn_id) hLine
  have hφ : ContDiffOn ℝ 3 (fun s => φ (a,s)) source :=
    hSol.2.2.2.2.1.comp (contDiffOn_const.prodMk contDiffOn_id) hLine
  have hRpos : ∀ s ∈ source, 0 < derivWithin R source s := by
    intro s hs
    rw [(GammaCe.trace_hasDerivWithinAt hLine
      (hSol.2.2.2.1.differentiableOn (by norm_num) _ (hLine s hs))).derivWithin
        (uniqueDiffOn_Icc hEnd s hs)]
    exact hPos _ (hLine s hs)
  obtain ⟨hMono,hBij,hSub,hInvDiff,hInv,_⟩ :=
    bn10_radial_inverse hEnd hrIn hμ hR hφ hRpos hZero hReach
  refine ⟨hR,hMono,hBij,hSub,hInvDiff,hInv,?_,fun _ _ => rfl⟩
  intro ρ hρ
  exact hBij.surjOn.mapsTo_invFunOn
    (hSub ⟨hρ.1,hρ.2.trans (le_add_of_nonneg_right hμ.le)⟩)

/-- Graph node BN-10.
Supply the covering Jacobian, both radial margins and the closed C4
inverse on the same D6 cone on which BN-05 and BN-05e are given.
The common range retains the literal weighted epsilon-2 threshold. -/
theorem bn10_at_d6_from_bn05_and_bn05e
    {n : ℕ} (hn : 4 ≤ n) {Λ : ℝ}
    (κ C : ℝ) (hκ : 0 < κ) (hC : 0 < C) :
    ∃ U : ℝ, 0 < U ∧ ∀ {C_I a V0 : ℝ}, |a| ≤ U → a ∈ Ioo (-1 : ℝ) 0 → 0 < V0 →
    ∀ Ωbg rbg φbg : ℝ × ℝ → ℝ,
    ∀ (_hBackground :
    (IsDoubleNullSolution 3 Λ (b0P n a V0) Ωbg rbg φbg ∧
      (∀ k : ℕ,
        ContDiffOn ℝ k (paperLapse n Ωbg) (b0D a) ∧
        ContDiffOn ℝ k (fun p => rbg (toUV n p)) (b0D a) ∧
        ContDiffOn ℝ k (fun p => φbg (toUV n p)) (b0D a)) ∧
      ∀ u ∈ Ico a 0,
        rbg (u, b0VGamma n u) = 0 ∧
        hawkingMass Λ (b0P n a V0) Ωbg rbg (u, b0VGamma n u) = 0 ∧
        φbg (u, b0VGamma n u) = -b0c n * Real.log (-u) ∧
        partialV (b0P n a V0) rbg (u, b0VGamma n u) /
          (2 * (n : ℝ) * |b0VGamma n u| ^ (2 * (n : ℝ) - 1)) = 1 / 2) ∧
    (∀ p ∈ b0D a,
      partialV (b0D a) (fun q => rbg (toUV n q)) p = 1 / 2 + (|Λ| / 2) *
        ∫ u' in p.1..p.2, paperLapse n Ωbg (u',p.2) * rbg (toUV n (u',p.2)) ∧
      1 / 2 ≤ partialV (b0D a) (fun q => rbg (toUV n q)) p ∧
      (p.2 - p.1) / 2 ≤ rbg (toUV n p)) ∧
    (∀ p ∈ regionExt a V0,
      κ / 4 * |p.1| ^ (b0c n ^ 2 + 2) ≤ partialV (regionExt a V0) rbg p ∧
      0 < κ / 4 * |p.1| ^ (b0c n ^ 2 + 2)) ∧
    ((∀ p ∈ b0P n a V0 \ B0x287.gammaP n a, 0 < rbg p) ∧
      ∀ p ∈ regionExt a V0,
        rbg (p.1,0) ≤ rbg p ∧ |p.1| / 2 ≤ rbg (p.1,0) ∧ 0 < |p.1| / 2) ∧
    (∀ Vflat ∈ Ioc 0 V0,
      let rIn := gaugeF a rbg Vflat / 2
      let rBg := gaugeF a rbg V0 / 2
      (∀ ρ ∈ Icc 0 rIn, initialScalar n a V0 rbg φbg ρ =
        φbg (a,Function.invFunOn (gaugeF a rbg) (Icc (b0VGamma n a) V0) (2 * ρ))) ∧
      ContDiffOn ℝ 3 (initialScalar n a V0 rbg φbg) (Icc 0 rIn) ∧
      ContDiffOn ℝ 3 (initialScalar n a V0 rbg φbg) (Icc 0 rBg) ∧
      (Vflat < V0 → rIn < rBg) ∧
      derivWithin (initialScalar n a V0 rbg φbg) (Icc 0 rIn) 0 = b0c n / |a|) ∧
    (0 < C_I ∧ 0 < C ∧ (let D := toUV n '' B0.regionII n Λ a
      let uC := fun V => uCurve (b0c n) Λ (b0vOfV n V)
      let dVa := fun p : ℝ × ℝ =>
        (n : ℝ) * |p.2| ^ (2 * n - 1) + (n : ℝ) * (4 : ℝ) ^ (-2 * b0c n ^ 2 - 1 / 2) *
          (|Λ| / (b0c n ^ 2 + 2)) * |p.2| ^ (2 * (n : ℝ) - 1 - 2 * (n : ℝ) * b0c n ^ 2) *
            |p.1| ^ (b0c n ^ 2 + 2)
      let dU := partialU D
      let dV := partialV D
      let gammaQ := fun p => Ωbg p / dV rbg p
      let logQ := fun p => Real.log (Ωbg p)
      (∀ p ∈ D,
        -- `C0 estimates II`
        C_I⁻¹ * |p.1| ≤ rbg p ∧ rbg p ≤ C_I * |p.1| ∧
        C_I⁻¹ * (|p.1| ^ 2 + |p.2| ^ (2 * (n : ℝ) - 1) * |p.1| ^ (-(b0c n) ^ 2))⁻¹ ≤ gammaQ p ∧
        gammaQ p ≤ C_I * (|p.1| ^ 2 + |p.2| ^ (2 * (n : ℝ) - 1) * |p.1| ^ (-(b0c n) ^ 2))⁻¹ ∧
        C_I⁻¹ * (|p.1| ^ ((b0c n) ^ 2 + 2) + |p.2| ^ (2 * (n : ℝ) - 1)) ≤ dV rbg p ∧
        dV rbg p ≤ C_I * (|p.1| ^ ((b0c n) ^ 2 + 2) + |p.2| ^ (2 * (n : ℝ) - 1)) ∧
        C_I⁻¹ * |p.1| ^ ((b0c n) ^ 2) ≤ Ωbg p ∧ Ωbg p ≤ C_I * |p.1| ^ ((b0c n) ^ 2) ∧
        -- `du φbg leading asymptotic`
        |dU φbg p - (b0c n / |p.1|)| ≤ C_I * |p.1| ^ (1 - b0alpha n) ∧
        -- `bound for dV φbg II`
        |dV φbg p| ≤ C_I * (|p.2| ^ ((n : ℝ) - 1) * |p.1| ^ (-(1 / 2) : ℝ) + |p.1| ^ ((b0c n) ^ 2 + 1)) ∧
        |dU (dV φbg) p| ≤ C_I * (|p.2| ^ ((n : ℝ) - 1) * |p.1| ^ (-(3 / 2) : ℝ) + |p.1| ^ ((b0c n) ^ 2)) ∧
        -- `bound for du Omega II`
        |dU logQ p| ≤ C_I * |p.1| ^ (-1 : ℝ) ∧
        -- `bound for dV Omega II`
        |dV logQ p| + |dV logQ (uC p.2, p.2)| ≤
          C_I * (|p.1| ^ ((b0c n) ^ 2 + 1) + |p.2| ^ ((n : ℝ) - 1) * |uC p.2| ^ (-(1 / 2) : ℝ)) ∧
        -- `bound for dV2 rbg II`
        |dV (dV rbg) p| ≤ C_I * (|p.1| ^ (2 * (b0c n) ^ 2 + 3) +
          |p.1| ^ ((b0c n) ^ 2 + 2) * |p.2| ^ ((n : ℝ) - 1) * |uC p.2| ^ (-(1 / 2) : ℝ) +
          |p.2| ^ (2 * (n : ℝ) - 2)) ∧
        -- L.1732
        |dU (dU rbg) p| ≤ C_I * |p.1| ∧
        -- `bound for dV2 φbg II`
        |Real.sqrt (rbg p) * dV (dV φbg) p| ≤ C_I * (|p.2| ^ ((n : ℝ) - 2) + |p.1| ^ (2 * (b0c n) ^ 2 + 5 / 2)) ∧
        |dU (dV (dV φbg)) p| ≤
          C_I * (|p.1| ^ (-(3 / 2) : ℝ) * |p.2| ^ ((n : ℝ) - 2) + |p.1| ^ (2 * (b0c n) ^ 2 + 1)) ∧
        -- `bound for dudV Omega II`
        |dU (dV logQ) p| ≤ C_I * (|p.1| ^ ((b0c n) ^ 2) + |p.2| ^ ((n : ℝ) - 1) * |p.1| ^ (-(3 / 2) : ℝ)) ∧
        -- `bound for dV2 Omega II`
        |dV (dV logQ) p| ≤
          C_I * (|p.1| ^ (2 * (b0c n) ^ 2 + 2) + |p.2| ^ ((n : ℝ) - 2) * |uC p.2| ^ (-(1 / 2) : ℝ)) ∧
        -- `bound for 3 der of rbg II`
        |dU (dU (dV rbg)) p| ≤ C_I * |p.1| ^ ((b0c n) ^ 2) ∧
        |dU (dV (dV rbg)) p| ≤ C_I * (|p.1| ^ (2 * (b0c n) ^ 2 + 2) +
          |p.2| ^ ((n : ℝ) - 1) * |uC p.2| ^ (-(1 / 2) : ℝ) * |p.1| ^ ((b0c n) ^ 2 + 1)) ∧
        -- `bound for dV3 rbg II`
        |dV (dV (dV rbg)) p| ≤ C_I * (|p.1| ^ (3 * (b0c n) ^ 2 + 4) +
          |p.1| ^ ((b0c n) ^ 2 + 2) * |p.2| ^ ((n : ℝ) - 2) * |uC p.2| ^ (-(1 / 2) : ℝ) +
          |p.2| ^ (2 * (n : ℝ) - 3)) ∧
        -- `bound for dV3 φbg II`
        |Real.sqrt (rbg p) * dV (dV (dV φbg)) p| ≤
          C_I * (|p.1| ^ (3 * (b0c n) ^ 2 + 7 / 2) + |p.2| ^ ((n : ℝ) - 3) +
          |p.2| ^ ((n : ℝ) - 2) * |uC p.2| ^ (-(1 / 2) : ℝ) * |p.1| ^ ((b0c n) ^ 2 + 3 / 2)) ∧
        -- `bound for dV3 Omega II`
        |dV (dV (dV logQ)) p| ≤ C_I * (|p.1| ^ (3 * (b0c n) ^ 2 + 3) +
          |p.2| ^ ((n : ℝ) - 2) * |uC p.2| ^ (-(1 / 2) : ℝ) + |p.2| ^ ((n : ℝ) - 3) * |p.1| ^ (-(1 / 2) : ℝ)) ∧
        -- `bound for dV4 rbg II`
        |dV (dV (dV (dV rbg))) p| ≤ C_I * (|p.1| ^ (4 * (b0c n) ^ 2 + 5) +
          |p.1| ^ ((b0c n) ^ 2 + 2) * |p.2| ^ ((n : ℝ) - 2) * |uC p.2| ^ (-(1 / 2) : ℝ) + |p.2| ^ ((n : ℝ) - 3))) ∧
      (∀ p ∈ D,
        |rbg p+p.1/2| ≤ C_I*|p.1|^((b0c n)^2+2) ∧
        |dU rbg p+1/2| ≤ C_I*|p.1|^(2 : ℕ) ∧
        |dV rbg p-dVa p| ≤ C_I*|dVa p| *|p.1|^(2-b0alpha n)) ∧
      (let RI := B0.regionI n Λ a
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
         let E := regionIIRect n (b0c n) Λ a p.1 p.2
         (∫ W in b0VC n Λ p.1..p.2, (partialV E psi (p.1,W))^2)+
           (∫ u' in p.1..uC p.2, ∫ W in b0VC n Λ u'..p.2,
             |u'|⁻¹*(partialV E psi (u',W))^2) ≤
               |p.1|^(2+(4*(n : ℝ)-1)/(8*(n : ℝ)^2))) ∧
       ∀ u ∈ Ico a 0, approx (u,Elem.b0vC n Λ u) = phiC u)) ∧
    (∀ p ∈ regionExt a V0,
        C⁻¹ * |Real.log (-p.1)| ≤ |φbg p| ∧ |φbg p| ≤ C * |Real.log (-p.1)| ∧
        C⁻¹ * |p.1|⁻¹ ≤ |partialU (regionExt a V0) φbg p| ∧
        |partialU (regionExt a V0) φbg p| ≤ C * |p.1|⁻¹ ∧
        (∀ j : ℕ, 1 ≤ j → j ≤ 3 →
          |((partialV (regionExt a V0))^[j] φbg) p| ≤
            C * |p.1| ^ ((j : ℝ) * (b0c n ^ 2 + 1))) ∧
        (∀ j : ℕ, 1 ≤ j → j ≤ 3 →
          |((partialV (regionExt a V0))^[j - 1]
            (partialU (regionExt a V0) (partialV (regionExt a V0) φbg))) p| ≤
              C * |p.1| ^ ((j : ℝ) * (b0c n ^ 2 + 1) - 1)) ∧
        |rbg p + p.1 / 2| ≤ C * |p.1| ^ (b0c n ^ 2 + 2) ∧
        |partialU (regionExt a V0) rbg p + 1 / 2| ≤
          C * |p.1| ^ (b0c n ^ 2 + 1) ∧
        |partialV (regionExt a V0) rbg p - κ / 2 * |p.1| ^ (b0c n ^ 2 + 2)| ≤
          C * (|κ / 2 * |p.1| ^ (b0c n ^ 2 + 2)| * |p.1| ^ (2 - b0alpha n)) ∧
        (∀ i : ℕ, i ≤ 4 → |((partialV (regionExt a V0))^[i] rbg) p| ≤
          C * |p.1| ^ ((i : ℝ) * (b0c n ^ 2 + 1) + 1)) ∧
        |partialU (regionExt a V0) rbg p| ≤ C ∧
        (∀ i : ℕ, 1 ≤ i → i ≤ 4 →
          |((partialV (regionExt a V0))^[i - 1]
            (partialU (regionExt a V0) (partialV (regionExt a V0) rbg))) p| ≤
              C * |p.1| ^ ((i : ℝ) * (b0c n ^ 2 + 1))) ∧
        C⁻¹ * |p.1| ^ (b0c n ^ 2) ≤ Ωbg p ∧ Ωbg p ≤ C * |p.1| ^ (b0c n ^ 2) ∧
        |partialU (regionExt a V0) Ωbg p| ≤ C * |p.1| ^ (b0c n ^ 2 - 1) ∧
        (∀ j : ℕ, 1 ≤ j → j ≤ 3 →
          |((partialV (regionExt a V0))^[j] (fun q => Real.log (Ωbg q))) p| ≤
            C * |p.1| ^ ((j : ℝ) * (b0c n ^ 2 + 1))) ∧
        (∀ j : ℕ, 1 ≤ j → j ≤ 3 →
          |((partialV (regionExt a V0))^[j - 1]
            (partialU (regionExt a V0)
              (partialV (regionExt a V0) (fun q => Real.log (Ωbg q))))) p| ≤
            C * |p.1| ^ ((j : ℝ) * (b0c n ^ 2 + 1) - 1)))) ),
    ∀ {η Cd ε5 εe : ℝ}
      {Dmax initialXi initialV : ℝ → Set (ℝ × ℝ)}
      {I J : ℝ → Set ℝ} {χ : ℝ → ℝ → ℝ} {Ω r φ Ωd : ℝ → ℝ × ℝ → ℝ},
    0 < Cd →
    let κ₁ : ℝ := min (1 : ℝ) (κ / (2*C)) * (4 : ℝ)^(-(b0c n^2+2))
    let Vsharp : ℝ := κ₁ * V0 / 2
    let Vflat : ℝ := Vsharp/2
    let rIn : ℝ := rbg (a,Vflat)
    let c₀ : ℝ := κ/4
    let μ : ℝ := (1/2)*c₀*(Vsharp-Vflat)*|a|^(b0c n^2+2)
    let Cm : ℝ := Cd*|a|^(b0c n^2+2-2*η)
    let ε₂ : ℝ := μ/Cm
    let T : ℝ → ℝ → ℝ := fun ε => bnTildeV n a V0 Ωbg rbg ε
    let H : ℝ → ℝ → ℝ := fun ε => bnc01CommonCoordinate n (uEps ε / 2)
    let Xε : ℝ → ℝ → ℝ := fun ε w => H ε (invFunOn (T ε) (Icc 0 V0) w)
    let X : ℝ → ℝ := fun ε => Xε ε Vsharp
    let x : ℝ → ℝ → ℝ := fun ε => invFunOn (H ε) (Icc (b0VGamma n a) V0)
    let B : ℝ → Set (ℝ × ℝ) := fun ε => kM a (uEps ε) (X ε)
    let K : ℝ → Set (ℝ × ℝ) := fun ε => paperChartDomain (I ε) (J ε) (χ ε) (B ε)
    (hBn05 : ∃ c₀ > 0, ∀ ε ∈ Ioo (0 : ℝ) ε5,
      B ε ⊆ Dmax ε ∧
      IsDoubleNullSolution 3 Λ (B ε) (Ω ε) (r ε) (φ ε) ∧
      IsDoubleNullSolution 3 Λ (K ε)
        (paperChartLapse (J ε) (χ ε) (Ω ε))
        (paperChartField (χ ε) (r ε)) (paperChartField (χ ε) (φ ε)) ∧
      (∀ ξ ∈ Icc (uEps ε) (X ε),
        Ω ε (uEps ε,ξ) = Ωd ε (uEps ε,ξ) ∧
        r ε (uEps ε,ξ) = rbg (uEps ε,x ε ξ) ∧
        φ ε (uEps ε,ξ) = (1-ε)*φbg (uEps ε,x ε ξ)) ∧
      (∀ p ∈ B ε ∩ centerLine,
        r ε p = 0 ∧ Ω ε p = 1 ∧ partialV (B ε) (r ε) p = 1/2 ∧
        hawkingMass Λ (B ε) (Ω ε) (r ε) p = 0 ∧ φ ε p = (1-ε)*(-b0c n * Real.log (-p.1))) ∧
      (∀ p ∈ B ε, 0 < partialV (B ε) (r ε) p) ∧
      (∀ p ∈ B ε, p ∉ centerLine → 0 < r ε p) ∧
      (∀ p ∈ initialXi ε, c₀ ≤ partialV (B ε) (r ε) p) ∧
      (∀ p ∈ initialV ε, c₀*κ₁ ≤ partialV (K ε) (paperChartField (χ ε) (r ε)) p)) →
    (hComparison : ∀ ε ∈ Ioo (0 : ℝ) εe,
      (∀ i : ℕ, i ≤ 2 → ∀ ρ ∈ Icc 0 (r ε (a,X ε)),
        |iteratedDerivWithin i (coneDatum a a (X ε) (r ε) (φ ε))
            (Icc 0 (r ε (a,X ε))) ρ -
          iteratedDerivWithin i (coneDatum a (b0VGamma n a) V0 rbg φbg)
            (Icc 0 (rbg (a,V0))) ρ| ≤ Cd*ε) ∧
      (∀ w ∈ Icc 0 Vsharp,
        |r ε (a,Xε ε w)-rbg (a,w)| ≤ Cd*ε*|a|^(b0c n^2+2-2*η))) →
    let εStar : ℝ := min (min ε5 εe) (min 1 (eps1 a))
    let backgroundGap : ℝ := c₀ * (V0 - Vflat) * |a| ^ (b0c n ^ (2 : ℕ) + 2)
    ∃ k₂ : ℝ, 0 < k₂ ∧
      (∀ ε ∈ Ioo (0 : ℝ) εStar, ∀ V ∈ Icc 0 V0,
        derivWithin (T ε) (Icc 0 V0) V ∈ Icc κ₁ k₂) ∧
      TendstoUniformlyOn (fun ε V => derivWithin (T ε) (Icc 0 V0) V)
        (fun _ => (4 : ℝ)^(-(b0c n^2+2))) (𝓝[>] 0) (Icc 0 V0) ∧
      (∀ ε ∈ Ioo (0 : ℝ) εStar, ε ≤ ε₂ → rIn+μ ≤ r ε (a,X ε)) ∧
      (backgroundGap ≤ rbg (a,V0)-rIn ∧ (0 : ℝ) < backgroundGap) ∧
      (∀ ε ∈ Ioo (0 : ℝ) (min (min (eps1 a) ε₂) εStar),
        let R : ℝ → ℝ := fun ξ => r ε (a,ξ)
        let source : Set ℝ := Icc a (X ε)
        let range : Set ℝ := Icc 0 (r ε (a,X ε))
        let ξ : ℝ → ℝ := invFunOn R source
        ContDiffOn ℝ 4 R source ∧ StrictMonoOn R source ∧ BijOn R source range ∧
        Icc 0 (rIn+μ) ⊆ range ∧ ContDiffOn ℝ 4 ξ range ∧
        InvOn ξ R source range ∧ MapsTo ξ (Icc 0 rIn) source ∧
        EqOn (coneDatum a a (X ε) (r ε) (φ ε)) (fun ρ => φ ε (a,ξ ρ)) (Icc 0 rIn))
 := by
  obtain ⟨U,hU,covering⟩ := bn10_covering_closed_range hn κ C hκ hC
  refine ⟨U,hU,?_⟩
  intro C_I a V0 hSize ha hV0 Ωbg rbg φbg hBackground
    η Cd ε5 εe Dmax initialXi initialV I J χ Ω r φ Ωd hCd
    κ₁ Vsharp Vflat rIn c₀ μ Cm ε₂ T H Xε X x B K hBn05 hComparison εStar backgroundGap
  have hCover := covering hSize ha.2 hV0 Ωbg rbg φbg hBackground
  let k₂ := max (1 : ℝ) (2*κ*C)*(2 : ℝ)^(-(b0c n^2+2))
  have hE5 {ε : ℝ} (he : ε ∈ Ioo (0 : ℝ) εStar) : ε ∈ Ioo 0 ε5 :=
    ⟨he.1,he.2.trans_le ((min_le_left _ _).trans (min_le_left _ _))⟩
  have hEe {ε : ℝ} (he : ε ∈ Ioo (0 : ℝ) εStar) : ε ∈ Ioo 0 εe :=
    ⟨he.1,he.2.trans_le ((min_le_left _ _).trans (min_le_right _ _))⟩
  have heCap {ε : ℝ} (he : ε ∈ Ioo (0 : ℝ) εStar) : ε ∈ Ioc 0 (min 1 (eps1 a)) :=
    ⟨he.1,he.2.le.trans (min_le_right _ _)⟩
  have hWidths := bn10_canonical_width (n := n) hκ hC hV0
  change 0 < min Vsharp V0 / 2 ∧ min Vsharp V0 / 2 < min Vsharp V0 ∧
    min Vsharp V0 < V0 ∧ min Vsharp V0 = Vsharp at hWidths
  obtain ⟨hFlat,hFlatSharp,hSharpV0,hWidth⟩ := hWidths
  rw [hWidth] at hFlat hFlatSharp hSharpV0
  have hFlatMem : Vflat ∈ Icc 0 V0 := ⟨hFlat.le,(hFlatSharp.trans hSharpV0).le⟩
  have hSharpMem : Vsharp ∈ Icc 0 V0 := ⟨(hFlat.trans hFlatSharp).le,hSharpV0.le⟩
  have hBgExt : regionExt a V0 ⊆ b0P n a V0 := fun p hp =>
    ⟨hp.1,hp.2.1,(b0Vchart_neg (n := n) hp.2.1).le.trans hp.2.2.1,hp.2.2.2⟩
  have hBgR := hBackground.1.1.2.2.2.1.mono hBgExt
  have hBgLine (V : ℝ) (hV : V ∈ Icc 0 V0) : (a,V) ∈ regionExt a V0 :=
    ⟨le_rfl,ha.2,hV⟩
  have hTrace : ContDiffOn ℝ 1 (fun V => rbg (a,V)) (Icc 0 V0) :=
    (hBgR.of_le (by norm_num)).comp (contDiffOn_const.prodMk contDiffOn_id) hBgLine
  let q := c₀*|a|^(b0c n^2+2)
  have hq : 0 < q := (hBackground.2.2.1 _ (hBgLine Vflat hFlatMem)).2
  have hLower : ∀ V ∈ Icc 0 V0, q ≤ derivWithin (fun W => rbg (a,W)) (Icc 0 V0) V := by
    intro V hV
    rw [(GammaCe.trace_hasDerivWithinAt hBgLine
      (hBgR.differentiableOn (by norm_num) _ (hBgLine V hV))).derivWithin
        (uniqueDiffOn_Icc hV0 V hV)]
    exact (hBackground.2.2.1 _ (hBgLine V hV)).1
  have hCm : 0 < Cm := mul_pos hCd (Real.rpow_pos_of_pos (abs_pos.mpr ha.2.ne) _)
  have hRin : 0 < rIn := by
    obtain ⟨hMon,hVert,hPos⟩ := hBackground.2.2.2.1.2 _ (hBgLine Vflat hFlatMem)
    exact (hPos.trans_le hVert).trans_le hMon
  have hμEq : μ = (1/2)*q*(Vsharp-Vflat) := by
    dsimp only [μ,q]
    ring
  have hμ : 0 < μ := by
    rw [hμEq]
    exact mul_pos (mul_pos (by norm_num) hq) (sub_pos.mpr hFlatSharp)
  have hMargin (ε : ℝ) (he : ε ∈ Ioo 0 εStar) (he₂ : ε ≤ ε₂) :
      rIn+μ ≤ r ε (a,X ε) := by
    have hErr := (hComparison ε (hEe he)).2 Vsharp ⟨hSharpMem.1,le_rfl⟩
    change |r ε (a,X ε)-rbg (a,Vsharp)| ≤ Cd*ε*|a|^(b0c n^2+2-2*η) at hErr
    have he₂' : ε ≤ ((1/2)*q*(Vsharp-Vflat))/Cm := by
      change ε ≤ μ/Cm at he₂
      simpa only [hμEq] using he₂
    have h := (bn10_margin (re := fun _ => r ε (a,X ε)) hV0 hFlat.le
      hFlatSharp hSharpMem.2 hq hCm hTrace hLower he₂'
      (by simpa only [Cm,mul_right_comm Cd ε] using hErr)).2.1
    simpa only [rIn,hμEq] using h
  have hGapEq : backgroundGap = q * (V0 - Vflat) :=
    mul_right_comm c₀ (V0 - Vflat) (|a|^(b0c n^2+2))
  have hGap := bn10_background_gap hV0 hTrace hLower hFlatMem
    ⟨hV0.le,le_rfl⟩ hFlatMem.2
  obtain ⟨_,hLimit,_⟩ := bn10i_full_background_chart ha.2 hV0 hBackground
  refine ⟨k₂,?_,fun ε he V hV => (hCover ε (heCap he)).1 V hV,
    hLimit,hMargin,?_,?_⟩
  · exact mul_pos (lt_of_lt_of_le zero_lt_one (le_max_left _ _))
      (Real.rpow_pos_of_pos (by norm_num) _)
  · rw [hGapEq]
    exact ⟨hGap,mul_pos hq (sub_pos.mpr (hFlatSharp.trans hSharpV0))⟩
  · intro ε he
    have heS : ε ∈ Ioo 0 εStar := ⟨he.1,he.2.trans_le (min_le_right _ _)⟩
    have hea := ((bn01_between_iff ha.2 ha.1 he.1).mpr
      (he.2.trans_le ((min_le_left _ _).trans (min_le_left _ _)))).1
    have he₂ := he.2.le.trans ((min_le_left _ _).trans (min_le_right _ _))
    have hReach := hMargin ε heS he₂
    obtain ⟨_,_,hBack⟩ := hBn05
    obtain ⟨_,hSol,_,_,hCentre,hPos,_,_,_⟩ := hBack ε (hE5 heS)
    have hΩbg := hBackground.1.1.2.2.1.mono hBgExt
    have hOut (V : ℝ) (hV : V ∈ Icc 0 V0) : (uEps ε,V) ∈ regionExt a V0 :=
      ⟨hea.le,uEps_neg he.1,hV⟩
    have hDiff := (bnc02_tildeV_C4_diffeomorphism (n := n) hV0 he.1
      ⟨hea.le,uEps_neg he.1⟩ hΩbg hBgR
      (fun V hV => hBackground.1.1.2.2.2.2.2.1 _ (hBgExt (hOut V hV)))
      (fun V hV => (hBackground.2.2.1 _ (hOut V hV)).2.trans_le
        (hBackground.2.2.1 _ (hOut V hV)).1)).2
    have hCut := (bn10_half_width_inverse hV0 (hFlat.trans hFlatSharp)
      (show Vsharp ≤ κ₁*V0/2 from le_rfl) hDiff
      (show T ε 0 = 0 by simp [T,bnTildeV])
      (fun V hV => ((hCover ε (heCap heS)).1 V hV).1)).1
    have hn₁ : 1 ≤ n := by omega
    have hneg := uEps_neg he.1
    have hShift := bnc01_common_smooth (n := n) hn₁
      (show uEps ε / 2 < 0 by linarith)
    have hShiftCentre : H ε (b0VGamma n (uEps ε)) = uEps ε :=
      bnc01_common_centre hn₁ (by linarith) (by linarith [hneg])
    have hX : a < X ε := hea.trans (calc
      uEps ε = H ε (b0VGamma n (uEps ε)) := hShiftCentre.symm
      _ < H ε 0 := hShift.2.1 (b0Vchart_neg hneg)
      _ < X ε := hShift.2.1 hCut.1)
    have haOn : (a,a) ∈ B ε := ⟨le_rfl,hea.le,le_rfl,hX.le⟩
    have hZero := (hCentre (a,a) ⟨haOn,rfl⟩).1
    exact d6InitialRayInverse hea.le hX hRin hμ hSol hPos hZero hReach

end CriticalCollapse.BnChainC
