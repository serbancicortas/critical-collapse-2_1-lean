module

public import CriticalCollapse.Proofs.B0ChainC.BackgroundSource
public import CriticalCollapse.Proofs.BnChainA.JacobianChart

@[expose] public section
namespace CriticalCollapse.BnChainA
open Set Filter Topology B0 B0x287 B0ChainB DoubleNull Elem

/-- Graph node BN-10#i: on the
background constructed by B0-BG, the derivative of the integral coordinate
has positive uniform bounds and converges uniformly on the closed exterior
interval. The endpoint limit uses the same coordinate and background. -/
theorem bn10i_source (n : ℕ) (hn : 4 ≤ n) (Λ : ℝ) (hΛ : Λ < 0) :
    ∃ U Vstar κ C C_I : ℝ,
      0 < U ∧ 0 < Vstar ∧ 0 < κ ∧ 0 < C ∧ 0 < C_I ∧
      ∀ uIn V0 : ℝ, |uIn| ≤ U → uIn < 0 → 0 < V0 → V0 ≤ Vstar →
      ∃ Ω2 r φ : ℝ × ℝ → ℝ,
    (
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
      κ / 4 * |p.1| ^ (b0c n ^ (2 : ℕ) + 2) ≤ partialV (regionExt uIn V0) r p ∧
      0 < κ / 4 * |p.1| ^ (b0c n ^ (2 : ℕ) + 2)) ∧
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
    (0 < C_I ∧ 0 < C ∧ (let D := toUV n '' B0.regionII n Λ uIn
      let uC := fun V => uCurve (b0c n) Λ (b0vOfV n V)
      let dVa := fun p : ℝ × ℝ =>
        (n : ℝ) * |p.2| ^ (2 * n - 1) + (n : ℝ) * (4 : ℝ) ^ (-2 * b0c n ^ (2 : ℕ) - 1 / 2) *
          (|Λ| / (b0c n ^ (2 : ℕ) + 2)) * |p.2| ^ (2 * (n : ℝ) - 1 - 2 * (n : ℝ) * b0c n ^ (2 : ℕ)) *
            |p.1| ^ (b0c n ^ (2 : ℕ) + 2)
      let dU := partialU D
      let dV := partialV D
      let gammaQ := fun p => Ω2 p / dV r p
      let logQ := fun p => Real.log (Ω2 p)
      (∀ p ∈ D,
        -- `C0 estimates II`
        C_I⁻¹ * |p.1| ≤ r p ∧ r p ≤ C_I * |p.1| ∧
        C_I⁻¹ * (|p.1| ^ 2 + |p.2| ^ (2 * (n : ℝ) - 1) * |p.1| ^ (-(b0c n) ^ (2 : ℕ)))⁻¹ ≤ gammaQ p ∧
        gammaQ p ≤ C_I * (|p.1| ^ 2 + |p.2| ^ (2 * (n : ℝ) - 1) * |p.1| ^ (-(b0c n) ^ (2 : ℕ)))⁻¹ ∧
        C_I⁻¹ * (|p.1| ^ ((b0c n) ^ (2 : ℕ) + 2) + |p.2| ^ (2 * (n : ℝ) - 1)) ≤ dV r p ∧
        dV r p ≤ C_I * (|p.1| ^ ((b0c n) ^ (2 : ℕ) + 2) + |p.2| ^ (2 * (n : ℝ) - 1)) ∧
        C_I⁻¹ * |p.1| ^ ((b0c n) ^ (2 : ℕ)) ≤ Ω2 p ∧ Ω2 p ≤ C_I * |p.1| ^ ((b0c n) ^ (2 : ℕ)) ∧
        -- `du φ leading asymptotic`
        |dU φ p - (b0c n / |p.1|)| ≤ C_I * |p.1| ^ (1 - b0alpha n) ∧
        -- `bound for dV φ II`
        |dV φ p| ≤ C_I * (|p.2| ^ ((n : ℝ) - 1) * |p.1| ^ (-(1 / 2) : ℝ) + |p.1| ^ ((b0c n) ^ (2 : ℕ) + 1)) ∧
        |dU (dV φ) p| ≤ C_I * (|p.2| ^ ((n : ℝ) - 1) * |p.1| ^ (-(3 / 2) : ℝ) + |p.1| ^ ((b0c n) ^ (2 : ℕ))) ∧
        -- `bound for du Omega II`
        |dU logQ p| ≤ C_I * |p.1| ^ (-1 : ℝ) ∧
        -- `bound for dV Omega II`
        |dV logQ p| + |dV logQ (uC p.2, p.2)| ≤
          C_I * (|p.1| ^ ((b0c n) ^ (2 : ℕ) + 1) + |p.2| ^ ((n : ℝ) - 1) * |uC p.2| ^ (-(1 / 2) : ℝ)) ∧
        -- `bound for dV2 r II`
        |dV (dV r) p| ≤ C_I * (|p.1| ^ (2 * (b0c n) ^ (2 : ℕ) + 3) +
          |p.1| ^ ((b0c n) ^ (2 : ℕ) + 2) * |p.2| ^ ((n : ℝ) - 1) * |uC p.2| ^ (-(1 / 2) : ℝ) +
          |p.2| ^ (2 * (n : ℝ) - 2)) ∧
        -- L.1732
        |dU (dU r) p| ≤ C_I * |p.1| ∧
        -- `bound for dV2 φ II`
        |Real.sqrt (r p) * dV (dV φ) p| ≤ C_I * (|p.2| ^ ((n : ℝ) - 2) + |p.1| ^ (2 * (b0c n) ^ (2 : ℕ) + 5 / 2)) ∧
        |dU (dV (dV φ)) p| ≤
          C_I * (|p.1| ^ (-(3 / 2) : ℝ) * |p.2| ^ ((n : ℝ) - 2) + |p.1| ^ (2 * (b0c n) ^ (2 : ℕ) + 1)) ∧
        -- `bound for dudV Omega II`
        |dU (dV logQ) p| ≤ C_I * (|p.1| ^ ((b0c n) ^ (2 : ℕ)) + |p.2| ^ ((n : ℝ) - 1) * |p.1| ^ (-(3 / 2) : ℝ)) ∧
        -- `bound for dV2 Omega II`
        |dV (dV logQ) p| ≤
          C_I * (|p.1| ^ (2 * (b0c n) ^ (2 : ℕ) + 2) + |p.2| ^ ((n : ℝ) - 2) * |uC p.2| ^ (-(1 / 2) : ℝ)) ∧
        -- `bound for 3 der of r II`
        |dU (dU (dV r)) p| ≤ C_I * |p.1| ^ ((b0c n) ^ (2 : ℕ)) ∧
        |dU (dV (dV r)) p| ≤ C_I * (|p.1| ^ (2 * (b0c n) ^ (2 : ℕ) + 2) +
          |p.2| ^ ((n : ℝ) - 1) * |uC p.2| ^ (-(1 / 2) : ℝ) * |p.1| ^ ((b0c n) ^ (2 : ℕ) + 1)) ∧
        -- `bound for dV3 r II`
        |dV (dV (dV r)) p| ≤ C_I * (|p.1| ^ (3 * (b0c n) ^ (2 : ℕ) + 4) +
          |p.1| ^ ((b0c n) ^ (2 : ℕ) + 2) * |p.2| ^ ((n : ℝ) - 2) * |uC p.2| ^ (-(1 / 2) : ℝ) +
          |p.2| ^ (2 * (n : ℝ) - 3)) ∧
        -- `bound for dV3 φ II`
        |Real.sqrt (r p) * dV (dV (dV φ)) p| ≤
          C_I * (|p.1| ^ (3 * (b0c n) ^ (2 : ℕ) + 7 / 2) + |p.2| ^ ((n : ℝ) - 3) +
          |p.2| ^ ((n : ℝ) - 2) * |uC p.2| ^ (-(1 / 2) : ℝ) * |p.1| ^ ((b0c n) ^ (2 : ℕ) + 3 / 2)) ∧
        -- `bound for dV3 Omega II`
        |dV (dV (dV logQ)) p| ≤ C_I * (|p.1| ^ (3 * (b0c n) ^ (2 : ℕ) + 3) +
          |p.2| ^ ((n : ℝ) - 2) * |uC p.2| ^ (-(1 / 2) : ℝ) + |p.2| ^ ((n : ℝ) - 3) * |p.1| ^ (-(1 / 2) : ℝ)) ∧
        -- `bound for dV4 r II`
        |dV (dV (dV (dV r))) p| ≤ C_I * (|p.1| ^ (4 * (b0c n) ^ (2 : ℕ) + 5) +
          |p.1| ^ ((b0c n) ^ (2 : ℕ) + 2) * |p.2| ^ ((n : ℝ) - 2) * |uC p.2| ^ (-(1 / 2) : ℝ) + |p.2| ^ ((n : ℝ) - 3))) ∧
      (∀ p ∈ D,
        |r p+p.1/2| ≤ C_I*|p.1|^((b0c n)^(2 : ℕ)+2) ∧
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
            C * |p.1| ^ ((j : ℝ) * (b0c n ^ (2 : ℕ) + 1))) ∧
        (∀ j : ℕ, 1 ≤ j → j ≤ 3 →
          |((partialV (regionExt uIn V0))^[j - 1]
            (partialU (regionExt uIn V0) (partialV (regionExt uIn V0) φ))) p| ≤
              C * |p.1| ^ ((j : ℝ) * (b0c n ^ (2 : ℕ) + 1) - 1)) ∧
        |r p + p.1 / 2| ≤ C * |p.1| ^ (b0c n ^ (2 : ℕ) + 2) ∧
        |partialU (regionExt uIn V0) r p + 1 / 2| ≤
          C * |p.1| ^ (b0c n ^ (2 : ℕ) + 1) ∧
        |partialV (regionExt uIn V0) r p - κ / 2 * |p.1| ^ (b0c n ^ (2 : ℕ) + 2)| ≤
          C * (|κ / 2 * |p.1| ^ (b0c n ^ (2 : ℕ) + 2)| * |p.1| ^ (2 - b0alpha n)) ∧
        (∀ i : ℕ, i ≤ 4 → |((partialV (regionExt uIn V0))^[i] r) p| ≤
          C * |p.1| ^ ((i : ℝ) * (b0c n ^ (2 : ℕ) + 1) + 1)) ∧
        |partialU (regionExt uIn V0) r p| ≤ C ∧
        (∀ i : ℕ, 1 ≤ i → i ≤ 4 →
          |((partialV (regionExt uIn V0))^[i - 1]
            (partialU (regionExt uIn V0) (partialV (regionExt uIn V0) r))) p| ≤
              C * |p.1| ^ ((i : ℝ) * (b0c n ^ (2 : ℕ) + 1))) ∧
        C⁻¹ * |p.1| ^ (b0c n ^ (2 : ℕ)) ≤ Ω2 p ∧ Ω2 p ≤ C * |p.1| ^ (b0c n ^ (2 : ℕ)) ∧
        |partialU (regionExt uIn V0) Ω2 p| ≤ C * |p.1| ^ (b0c n ^ (2 : ℕ) - 1) ∧
        (∀ j : ℕ, 1 ≤ j → j ≤ 3 →
          |((partialV (regionExt uIn V0))^[j] (fun q => Real.log (Ω2 q))) p| ≤
            C * |p.1| ^ ((j : ℝ) * (b0c n ^ (2 : ℕ) + 1))) ∧
        (∀ j : ℕ, 1 ≤ j → j ≤ 3 →
          |((partialV (regionExt uIn V0))^[j - 1]
            (partialU (regionExt uIn V0)
              (partialV (regionExt uIn V0) (fun q => Real.log (Ω2 q))))) p| ≤
            C * |p.1| ^ ((j : ℝ) * (b0c n ^ (2 : ℕ) + 1) - 1))))) ∧
    (∃ εStar > 0, ∃ κ₁ > 0, ∃ κ₂ > 0,
      ∀ ε ∈ Ioo 0 εStar, ∀ V ∈ Icc 0 V0,
        HasDerivWithinAt (bnTildeV n uIn V0 Ω2 r ε)
          (bnTildeJacobian n uIn V0 Ω2 r ε V) (Icc 0 V0) V ∧
        κ₁ ≤ derivWithin (bnTildeV n uIn V0 Ω2 r ε) (Icc 0 V0) V ∧
        derivWithin (bnTildeV n uIn V0 Ω2 r ε) (Icc 0 V0) V ≤ κ₂) ∧
    TendstoUniformlyOn
      (fun ε V => derivWithin (bnTildeV n uIn V0 Ω2 r ε) (Icc 0 V0) V)
      (fun _ => (4:ℝ)^(-(b0c n^2+2))) (𝓝[>] 0) (Icc 0 V0) ∧
    Tendsto (fun ε => bnTildeV n uIn V0 Ω2 r ε V0)
      (𝓝[>] 0) (𝓝 ((4:ℝ)^(-(b0c n^2+2))*V0)) := by
  obtain ⟨U,Vstar,κ,C,C_I,hU,hVstar,hκ,hC,hCI,provide⟩ :=
    B0ChainC.b0Bg_source n hn Λ hΛ
  refine ⟨U,Vstar,κ,C,C_I,hU,hVstar,hκ,hC,hCI,?_⟩
  intro uIn V0 huInBound huIn hV0 hV0Bound
  obtain ⟨Ω2,r,φ,hBG⟩ := provide uIn V0 huInBound huIn hV0 hV0Bound
  refine ⟨Ω2,r,φ,hBG,?_⟩
  rcases hBG with ⟨hSol,-,hExt,-,-,-,-,-,hRows⟩
  have hEsub : regionExt uIn V0 ⊆ b0P n uIn V0 := by
    intro p hp
    exact ⟨hp.1,hp.2.1,(b0Vchart_neg (n := n) hp.2.1).le.trans hp.2.2.1,hp.2.2.2⟩
  have hΩE : ContDiffOn ℝ 3 Ω2 (regionExt uIn V0) := hSol.1.2.2.1.mono hEsub
  have hrE : ContDiffOn ℝ 4 r (regionExt uIn V0) := hSol.1.2.2.2.1.mono hEsub
  have huEvent : ∀ᶠ ε : ℝ in 𝓝[>] 0, uEps ε ∈ Ico uIn 0 := by
    have hu := (bn01_tendsto_zero.mono_right nhdsWithin_le_nhds).eventually
      (eventually_gt_nhds huIn)
    filter_upwards [hu,self_mem_nhdsWithin] with ε he hε
    exact ⟨he.le,uEps_neg hε⟩
  have hBase : ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ V ∈ Icc 0 V0,
      κ/(2*C)*|uEps ε|^(b0c n^2+2) ≤
        2*|uEps ε|^(b0c n^2)/(Ω2 (uEps ε,V)/partialV (regionExt uIn V0) r (uEps ε,V)) ∧
      2*|uEps ε|^(b0c n^2)/(Ω2 (uEps ε,V)/partialV (regionExt uIn V0) r (uEps ε,V)) ≤
        2*C^2*|uEps ε|^(b0c n^2+2) := by
    filter_upwards [huEvent] with ε hu V hV
    have hp : (uEps ε,V) ∈ regionExt uIn V0 := ⟨hu.1,hu.2,hV.1,hV.2⟩
    rcases hRows _ hp with ⟨-,-,-,-,-,-,-,-,-,hRv,-,-,hΩlo,hΩhi,-⟩
    have hrhi : partialV (regionExt uIn V0) r (uEps ε,V) ≤
        C*|uEps ε|^(b0c n^2+2) := by
      apply (le_abs_self _).trans
      simpa only [Function.iterate_one,Nat.cast_one,one_mul,add_assoc,one_add_one_eq_two]
        using hRv 1 (by norm_num)
    exact bn10i_base_comparison (abs_pos.mpr hu.2.ne) hκ hC
      hΩlo hΩhi (hExt _ hp).1 hrhi
  have hj : TendstoUniformlyOn (bnTildeJacobian n uIn V0 Ω2 r)
      (fun _ => (4:ℝ)^(-(b0c n^2+2))) (𝓝[>] 0) (Icc 0 V0) :=
    bn10i_uniform_limit_of_comparison (by positivity) (by positivity) hBase
  have hDer : ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ V ∈ Icc 0 V0,
      HasDerivWithinAt (bnTildeV n uIn V0 Ω2 r ε)
        (bnTildeJacobian n uIn V0 Ω2 r ε V) (Icc 0 V0) V ∧
      derivWithin (bnTildeV n uIn V0 Ω2 r ε) (Icc 0 V0) V =
        bnTildeJacobian n uIn V0 Ω2 r ε V := by
    filter_upwards [huEvent] with ε hu
    exact bn10i_coordinate_derivative hV0 hu hΩE hrE
      (fun V hV => hSol.1.2.2.2.2.2.1 _ (hEsub ⟨hu.1,hu.2,hV.1,hV.2⟩))
      (fun V hV => (hExt _ ⟨hu.1,hu.2,hV.1,hV.2⟩).2.trans_le (hExt _ ⟨hu.1,hu.2,hV.1,hV.2⟩).1)
  have hdj : TendstoUniformlyOn
      (fun ε V => derivWithin (bnTildeV n uIn V0 Ω2 r ε) (Icc 0 V0) V)
      (fun _ => (4:ℝ)^(-(b0c n^2+2))) (𝓝[>] 0) (Icc 0 V0) := by
    apply Metric.tendstoUniformlyOn_iff.mpr
    intro δ hδ
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp hj δ hδ,hDer] with ε he hd V hV
    rw [(hd V hV).2]
    exact he V hV
  obtain ⟨ε₀,hε₀,κ₁,hκ₁,κ₂,hκ₂,hBound⟩ := bn10i_positive_bounds_of_uniform_limit hdj
  obtain ⟨ε₁,hε₁,hDiff⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hDer
  have hend : Tendsto (fun ε => bnTildeV n uIn V0 Ω2 r ε V0)
      (𝓝[>] 0) (𝓝 ((4:ℝ)^(-(b0c n^2+2))*V0)) :=
    bn10i_endpoint_limit hV0 (fun ε => by simp [bnTildeV])
      (hDer.mono (fun ε hε V hV => (hε V hV).1)) hj
  refine ⟨⟨min ε₀ ε₁,lt_min hε₀ hε₁,κ₁,hκ₁,κ₂,hκ₂,?_⟩,hdj,hend⟩
  intro ε hε V hV
  have h0 : ε ∈ Ioo 0 ε₀ := ⟨hε.1,hε.2.trans_le (min_le_left _ _)⟩
  have h1 : ε ∈ Ioo 0 ε₁ := ⟨hε.1,hε.2.trans_le (min_le_right _ _)⟩
  exact ⟨(hDiff h1 V hV).1,(hBound ε h0 V hV).1,(hBound ε h0 V hV).2⟩

end CriticalCollapse.BnChainA
