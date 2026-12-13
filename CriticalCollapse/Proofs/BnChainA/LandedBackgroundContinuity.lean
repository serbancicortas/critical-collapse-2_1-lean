module



public import CriticalCollapse.Proofs.B0ChainC.BackgroundSource
public import CriticalCollapse.Proofs.Prio9.NullJets
public import CriticalCollapse.Proofs.BnChainA.ChartContinuity
public import CriticalCollapse.Proofs.BnChainA.InverseFourth
public import CriticalCollapse.Proofs.P66ExtB.IntegralCoordinate
public import CriticalCollapse.Proofs.YClass.Basic
public import CriticalCollapse.Proofs.BnChainA.ChartDiffeomorphism
public import CriticalCollapse.Proofs.BnChainA.DataContinuity
public import CriticalCollapse.Section4.VCurve
public import CriticalCollapse.Section4.CoordV
public import CriticalCollapse.Proofs.Prio9.BackgroundChart
public import CriticalCollapse.Proofs.DoubleNull.Diffeo
public import CriticalCollapse.Proofs.BnChainA.Jacobian

/-!
Source BNC-02 support is reused from the read-only office snapshot in this
new owned module because the original Prio18 provider sources are absent.
Module imports, support namespaces and private visibility are adapted;
the inherited ambiguous Region-II binder is explicitly qualified as B0.regionII.
The public root instantiates the complete newly landed B0-BG producer.
See FourthRestartContinuityProvenance.json for the exact source hashes.
-/

@[expose] public section
namespace CriticalCollapse.BnChainA.SourceBnc
open Set Filter Topology B0 B0x287 B0ChainB DoubleNull Elem

/-- Graph node BN-10#i: the actual
integral coordinate has a uniformly positive, uniformly bounded derivative,
converging uniformly to 4^(-(c^2+2)). The full B0-BG source conclusion is
retained verbatim from the existing Background export, including all five
qualitative components and both complete quantitative tables. Constants
are fixed before epsilon and V. No derivative or limit is assumed. -/
private theorem bn10i_of_inputs {n : ℕ} {Λ κ C C_I uIn V0 : ℝ}
    {Ω2 r φ : ℝ × ℝ → ℝ} (huIn : uIn < 0) (hV0 : 0 < V0)
    (hB0Bg :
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
    (0 < C_I ∧ 0 < C ∧ (let D := toUV n '' B0.regionII n Λ uIn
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
            C * |p.1| ^ ((j : ℝ) * (b0c n ^ 2 + 1) - 1)))) ) :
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
  rcases hB0Bg with ⟨hSol,-,hExt,-,-,-,hC,-,hRows⟩
  have hp0 : (uIn,(0:ℝ)) ∈ regionExt uIn V0 := ⟨le_rfl,huIn,le_rfl,hV0.le⟩
  have hUp : 0 < |uIn|^(b0c n^2+2) := Real.rpow_pos_of_pos (abs_pos.mpr huIn.ne) _
  have hκ : 0 < κ := by
    have he := (mul_pos_iff_of_pos_right hUp).mp (hExt _ hp0).2
    linarith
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

end CriticalCollapse.BnChainA.SourceBnc


@[expose] public section
namespace CriticalCollapse.BnChainA.SourceBnc
open Set Filter Topology

/-- Graph node BNC-02(iv): compactness
bounds all vertical slice jets of a C3 function, with the same constant
for every parameter and every derivative through order three. -/
private theorem bnc02_uniform_slice_jets {D : Set (ℝ × ℝ)} {J I : Set ℝ}
    (hD : UniqueDiffOn ℝ D) (hI : UniqueDiffOn ℝ I)
    (hK : IsCompact (J ×ˢ I)) (hm : J ×ˢ I ⊆ D)
    {f : ℝ × ℝ → ℝ} (hf : ContDiffOn ℝ 3 f D) :
    ∃ B ≥ (1:ℝ), ∀ ε ∈ J, ∀ j : ℕ, j ≤ 3 → ∀ x ∈ I,
      |iteratedDerivWithin j (fun v => f (ε,v)) I x| ≤ B := by
  have hone (j : ℕ) (hj : j ≤ 3) :
      ∃ B ≥ (1:ℝ), ∀ ε ∈ J, ∀ x ∈ I,
        |iteratedDerivWithin j (fun v => f (ε,v)) I x| ≤ B := by
    have hc : ContinuousOn ((partialV D)^[j] f) D :=
      (Calc.contDiffOn_iterate_partialV hD j 0
        (hf.of_le (by exact_mod_cast (show 0+j ≤ 3 by omega)))).continuousOn
    obtain ⟨B,hB⟩ := hK.exists_bound_of_continuousOn (hc.mono hm)
    refine ⟨max 1 B,le_max_left _ _,?_⟩
    intro ε hε x hx
    rw [Prio9.bn06_null_line_jets hD hI ε (fun v hv => hm ⟨hε,hv⟩) j
      (hf.of_le (by exact_mod_cast hj)) x hx]
    exact (show |((partialV D)^[j] f) (ε,x)| ≤ B by
      simpa only [Real.norm_eq_abs] using hB (ε,x) ⟨hε,hx⟩).trans (le_max_right _ _)
  have hind (k : ℕ) (hk : k ≤ 3) :
      ∃ B ≥ (1:ℝ), ∀ ε ∈ J, ∀ j : ℕ, j ≤ k → ∀ x ∈ I,
        |iteratedDerivWithin j (fun v => f (ε,v)) I x| ≤ B := by
    induction k with
    | zero =>
      obtain ⟨B,hB,hb⟩ := hone 0 (by omega)
      exact ⟨B,hB,fun ε hε j hj x hx => by simpa [Nat.eq_zero_of_le_zero hj] using hb ε hε x hx⟩
    | succ k ih =>
      obtain ⟨B,hB,hb⟩ := ih (by omega)
      obtain ⟨C,hC,hc⟩ := hone (k+1) hk
      refine ⟨max B C,hB.trans (le_max_left _ _),?_⟩
      intro ε hε j hj x hx
      rcases Nat.eq_or_lt_of_le hj with rfl | hj
      · exact (hc ε hε x hx).trans (le_max_right _ _)
      · exact (hb ε hε j (by omega) x hx).trans (le_max_left _ _)
  exact hind 3 le_rfl

end CriticalCollapse.BnChainA.SourceBnc


@[expose] public section
namespace CriticalCollapse.BnChainA.SourceBnc
open Set Filter Topology YClass

/-- Graph node BNC-02(iv): a positive
C3 integrand on the source parameter/coordinate domain gives uniformly
bounded C4 integral charts and their actual inverses on a compact
parameter range. No higher chart bound is assumed. -/
private theorem bnc02_uniform_integral_charts {U : Set ℝ} {a b H : ℝ}
    (hab : a ≤ b) (hH : 0 < H) (hU : UniqueDiffOn ℝ U)
    (hJ : Icc a b ⊆ U) {g : ℝ × ℝ → ℝ}
    (hg : ContDiffOn ℝ 3 g (U ×ˢ Icc 0 H))
    (hpos : ∀ p ∈ U ×ˢ Icc 0 H, 0 < g p) :
    let F := fun ε v => ∫ t in (0:ℝ)..v, g (ε,t)
    let G := fun ε => Function.invFunOn (F ε) (Icc 0 H)
    ∃ C ≥ (1:ℝ), ∀ ε ∈ Icc a b,
      0 < F ε H ∧
      ContDiffOn ℝ 4 (F ε) (Icc 0 H) ∧
      ContDiffOn ℝ 4 (G ε) (Icc 0 (F ε H)) ∧
      ckNorm 4 H (F ε) + ckNorm 4 (F ε H) (G ε) ≤ C := by
  let D := U ×ˢ Icc (0:ℝ) H
  let J := Icc a b
  let I := Icc (0:ℝ) H
  let F := fun ε v => ∫ t in (0:ℝ)..v, g (ε,t)
  let G := fun ε => Function.invFunOn (F ε) I
  have hI := uniqueDiffOn_Icc hH
  have hD : UniqueDiffOn ℝ D := hU.prod hI
  have hm : J ×ˢ I ⊆ D := fun _ hp => ⟨hJ hp.1,hp.2⟩
  have hK : IsCompact (J ×ˢ I) := isCompact_Icc.prod isCompact_Icc
  have hgSlice (ε : ℝ) (hε : ε ∈ J) :
      ContDiffOn ℝ 3 (fun v => g (ε,v)) I :=
    hg.comp (by fun_prop) (fun _ hv => ⟨hJ hε,hv⟩)
  have chart (ε : ℝ) (hε : ε ∈ J) :=
    P66ExtB.integralCoordinate_chart (a := 0) le_rfl hH (hgSlice ε hε)
      (fun v hv => hpos _ ⟨hJ hε,hv⟩)
  have hFpos (ε : ℝ) (hε : ε ∈ J) : 0 < F ε H := by
    simpa only [intervalIntegral.integral_same] using (chart ε hε).2.1
  have hchart (ε : ℝ) (hε : ε ∈ J) :
      ContDiffOn ℝ 4 (F ε) I ∧ MapsTo (G ε) (Icc 0 (F ε H)) I ∧
      ContDiffOn ℝ 4 (G ε) (Icc 0 (F ε H)) ∧
      (∀ v ∈ I, derivWithin (F ε) I v = g (ε,v)) ∧
      (∀ w ∈ Icc 0 (F ε H), derivWithin (G ε) (Icc 0 (F ε H)) w =
        (g (ε,G ε w))⁻¹) := by
    have hc := chart ε hε
    dsimp only at hc
    simp only [intervalIntegral.integral_same] at hc
    exact ⟨hc.2.2.2.1,hc.2.2.2.2.1,hc.2.2.2.2.2.2.2.1,
      hc.2.2.2.2.2.2.2.2.1,hc.2.2.2.2.2.2.2.2.2⟩
  have hl : ContDiffOn ℝ 3 (fun p => -Real.log (g p)) D :=
    (hg.log (fun p hp => (hpos p hp).ne')).neg
  obtain ⟨B,hB,hgb⟩ := bnc02_uniform_slice_jets hD hI hK hm hg
  obtain ⟨L,hL,hlb⟩ := bnc02_uniform_slice_jets hD hI hK hm hl
  obtain ⟨K0,hK0⟩ := hK.exists_bound_of_continuousOn
    ((hg.continuousOn.inv₀ (fun p hp => (hpos p hp).ne')).mono hm)
  let K := max 1 K0
  have hK1 : 1 ≤ K := le_max_left _ _
  have hKnon : 0 ≤ K := le_trans (by norm_num) hK1
  have hLnon : 0 ≤ L := le_trans (by norm_num) hL
  have hInv (ε : ℝ) (hε : ε ∈ J) (v : ℝ) (hv : v ∈ I) :
      |(g (ε,v))⁻¹| ≤ K :=
    (show |(g (ε,v))⁻¹| ≤ K0 by
      simpa only [Real.norm_eq_abs,Pi.inv_apply] using hK0 (ε,v) ⟨hε,hv⟩).trans (le_max_right _ _)
  have hFcont : ContinuousOn (fun p : ℝ × ℝ => F p.1 p.2) (J ×ˢ I) :=
    BnChainA.bnc02_primitive_joint_continuous (f := fun ε v => g (ε,v)) hab hH.le
      (hg.continuousOn.mono hm)
  obtain ⟨N,hN⟩ := hK.exists_bound_of_continuousOn hFcont
  let Q := max H (max K (max (K^2*L)
    (max (K^3*(2*L^2+L)) (K^4*(6*L^3+7*L^2+L)))))
  have hQK : K ≤ Q := (le_max_left _ _).trans (le_max_right _ _)
  have hQ0 : 0 ≤ Q := hKnon.trans hQK
  have hQH : H ≤ Q := le_max_left _ _
  have hQ2 : K^2*L ≤ Q :=
    (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hQ3 : K^3*(2*L^2+L) ≤ Q :=
    (le_max_left _ _).trans ((le_max_right _ _).trans
      ((le_max_right _ _).trans (le_max_right _ _)))
  have hQ4 : K^4*(6*L^3+7*L^2+L) ≤ Q :=
    (le_max_right _ _).trans ((le_max_right _ _).trans
      ((le_max_right _ _).trans (le_max_right _ _)))
  refine ⟨max 1 (max N B + Q),le_max_left _ _,?_⟩
  intro ε hε
  obtain ⟨hF,hMap,hG,hFd,hGd⟩ := hchart ε hε
  let S := Icc (0:ℝ) (F ε H)
  let l := fun v => -Real.log (g (ε,v))
  have hlSlice : ContDiffOn ℝ 3 l I := hl.comp (by fun_prop)
    (fun _ hv => ⟨hJ hε,hv⟩)
  have hFirst : ∀ w ∈ S, derivWithin (G ε) S w = Real.exp (0+1*l (G ε w)) := by
    intro w hw
    rw [hGd w hw]
    simp only [zero_add,one_mul,l,Real.exp_neg,
      Real.exp_log (hpos (ε,G ε w) ⟨hJ hε,hMap hw⟩)]
  have hJb : ∀ w ∈ S, |derivWithin (G ε) S w| ≤ K := by
    intro w hw
    rw [hGd w hw]
    exact hInv ε hε _ (hMap hw)
  have hIds := P66ExtB.inverseJacobian_secondThird (uniqueDiffOn_Icc (hFpos ε hε))
    hI (hG.of_le (by norm_num)) (hlSlice.of_le (by norm_num)) hMap hFirst
  have hFourth := BnChainA.bnc02_inverse_fourth_bound
    (uniqueDiffOn_Icc (hFpos ε hε)) hI hG hlSlice hMap hFirst
    (by norm_num : |(1:ℝ)| ≤ 1) hLnon hJb
    (fun j _ hj v hv => hlb ε hε j hj v hv)
  have hGb : ckNorm 4 (F ε H) (G ε) ≤ Q := by
    apply ckNorm_le hQ0
    intro j hj w hw
    interval_cases j
    · simpa only [iteratedDerivWithin_zero,abs_of_nonneg (hMap hw).1] using
        (hMap hw).2.trans hQH
    · simpa only [iteratedDerivWithin_one] using (hJb w hw).trans hQK
    · rw [(hIds w hw).1]
      simp only [one_mul,abs_mul,abs_pow]
      exact (mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) (hJb w hw) 2)
        (by simpa only [iteratedDerivWithin_one] using hlb ε hε 1 (by omega) _ (hMap hw))
        (abs_nonneg _) (sq_nonneg _)).trans hQ2
    · rw [(hIds w hw).2]
      simp only [one_mul,mul_one,abs_mul,abs_pow]
      have h1 : |derivWithin l I (G ε w)| ≤ L := by
        simpa only [iteratedDerivWithin_one] using hlb ε hε 1 (by omega) _ (hMap hw)
      have h2 := hlb ε hε 2 (by omega) _ (hMap hw)
      have hs : |2*(derivWithin l I (G ε w))^2+iteratedDerivWithin 2 l I (G ε w)| ≤ 2*L^2+L := by
        calc
          _ ≤ |2*(derivWithin l I (G ε w))^2|+|iteratedDerivWithin 2 l I (G ε w)| := abs_add_le _ _
          _ ≤ 2*L^2+L := by
            simpa only [abs_mul,abs_pow,show |(2:ℝ)|=2 by norm_num] using
              add_le_add (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) h1 2) (by norm_num)) h2
      exact (mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) (hJb w hw) 3) hs
        (abs_nonneg _) (pow_nonneg hKnon _)).trans hQ3
    · exact (hFourth w hw).trans hQ4
  have hFb : ckNorm 4 H (F ε) ≤ max N B := by
    apply ckNorm_le ((le_trans (by norm_num) hB).trans (le_max_right _ _))
    intro j hj v hv
    cases j with
    | zero =>
      exact (show |F ε v| ≤ N by simpa only [Real.norm_eq_abs] using hN (ε,v) ⟨hε,hv⟩).trans (le_max_left _ _)
    | succ j =>
      rw [iteratedDerivWithin_succ', iteratedDerivWithin_congr hFd hv]
      exact (hgb ε hε j (by omega) v hv).trans (le_max_right _ _)
  exact ⟨hFpos ε hε,hF,hG,(add_le_add hFb hGb).trans (le_max_right _ _)⟩

end CriticalCollapse.BnChainA.SourceBnc


@[expose] public section
namespace CriticalCollapse.BnChainA.SourceBnc
open Set

/-- Graph node BNC-02(i),(iv):
the explicit cutoff is smooth on the positive parameter half-line. -/
private theorem bnc02_cutoff_smooth (k : ℕ) :
    ContDiffOn ℝ k Elem.uEps (Ioi 0) := by
  unfold Elem.uEps
  exact (contDiffOn_const.rpow
    ((contDiffOn_const.div contDiffOn_id (fun ε hε => hε.ne')).neg)
    (fun _ _ => by norm_num)).neg

/-- Graph node BNC-02(iv): the actual
integral-coordinate Jacobian is jointly C3 in parameter and V on the
source domain. This derives the regularity from the background fields
and their positive radius slope. -/
private theorem bnc02_integrand_regular {n : ℕ} {uIn V0 : ℝ} {U : Set ℝ}
    {Ω r : ℝ × ℝ → ℝ} (hV0 : 0 < V0) (hU : U ⊆ Ioi (0:ℝ))
    (hm : MapsTo (fun p : ℝ × ℝ => (Elem.uEps p.1,p.2))
      (U ×ˢ Icc 0 V0) (B0.regionExt uIn V0))
    (hΩ : ContDiffOn ℝ 3 Ω (B0.regionExt uIn V0))
    (hr : ContDiffOn ℝ 4 r (B0.regionExt uIn V0))
    (hΩpos : ∀ p ∈ B0.regionExt uIn V0, 0 < Ω p)
    (hrpos : ∀ p ∈ B0.regionExt uIn V0, 0 < partialV (B0.regionExt uIn V0) r p) :
    ContDiffOn ℝ 3
      (fun p : ℝ × ℝ => BnChainA.bnTildeJacobian n uIn V0 Ω r p.1 p.2)
      (U ×ˢ Icc 0 V0) ∧
    ∀ p ∈ U ×ˢ Icc 0 V0,
      0 < BnChainA.bnTildeJacobian n uIn V0 Ω r p.1 p.2 := by
  have hE : B0.regionExt uIn V0 = Ico uIn 0 ×ˢ Icc 0 V0 := by
    ext p
    simp only [B0.regionExt,mem_ofPred_eq,mem_prod,mem_Ico,mem_Icc]
    tauto
  have hD : UniqueDiffOn ℝ (B0.regionExt uIn V0) := by
    rw [hE]
    exact (uniqueDiffOn_Ico uIn 0).prod (uniqueDiffOn_Icc hV0)
  have hu : ContDiffOn ℝ 3 (fun p : ℝ × ℝ => Elem.uEps p.1) (U ×ˢ Icc 0 V0) :=
    (bnc02_cutoff_smooth 3).comp contDiffOn_fst (fun _ hp => hU hp.1)
  have huabs : ContDiffOn ℝ 3 (fun p : ℝ × ℝ => |Elem.uEps p.1|) (U ×ˢ Icc 0 V0) :=
    hu.abs (fun p hp => (Elem.uEps_neg (hU hp.1)).ne)
  have hline := hu.prodMk (contDiffOn_snd (s := U ×ˢ Icc 0 V0))
  have hcΩ := hΩ.comp hline hm
  have hcR := (Calc.contDiffOn_partialV hD hr).comp hline hm
  have hcγ := hcΩ.div hcR (fun p hp => (hrpos _ (hm hp)).ne')
  have hpγ (p : ℝ × ℝ) (hp : p ∈ U ×ˢ Icc 0 V0) :
      0 < Ω (Elem.uEps p.1,p.2) / partialV (B0.regionExt uIn V0) r (Elem.uEps p.1,p.2) :=
    div_pos (hΩpos _ (hm hp)) (hrpos _ (hm hp))
  have hbase : ContDiffOn ℝ 3 (fun p : ℝ × ℝ =>
      2*|Elem.uEps p.1|^(Elem.b0c n^2) /
        (Ω (Elem.uEps p.1,p.2) / partialV (B0.regionExt uIn V0) r (Elem.uEps p.1,p.2)))
      (U ×ˢ Icc 0 V0) := (contDiffOn_const.mul
    (huabs.rpow_const_of_ne (fun p hp => abs_ne_zero.mpr (Elem.uEps_neg (hU hp.1)).ne))).div
      hcγ (fun p hp => (hpγ p hp).ne')
  have hbasepos (p : ℝ × ℝ) (hp : p ∈ U ×ˢ Icc 0 V0) :
      0 < 2*|Elem.uEps p.1|^(Elem.b0c n^2) /
        (Ω (Elem.uEps p.1,p.2) / partialV (B0.regionExt uIn V0) r (Elem.uEps p.1,p.2)) :=
    div_pos (mul_pos (by norm_num)
      (Real.rpow_pos_of_pos (abs_pos.mpr (Elem.uEps_neg (hU hp.1)).ne) _)) (hpγ p hp)
  exact ⟨hbase.rpow (by fun_prop) (fun p hp => (hbasepos p hp).ne'),
    fun p hp => Real.rpow_pos_of_pos (hbasepos p hp) _⟩

end CriticalCollapse.BnChainA.SourceBnc


@[expose] public section
namespace CriticalCollapse.BnChainA.SourceBnc
open Set

/-- Graph node BNC-02(v) (manuscript
L.2389–2391, L.2494, L.2634): both actual matching interfaces are
continuous on every admissible compact parameter interval. -/
private theorem bnc02_interfaces {c Λ a b : ℝ} (hc : c ≠ 0) (hΛ : Λ ≠ 0)
    (ha : 0 < a) (hb : b < 1) (n : ℕ) :
    ContinuousOn (fun ε => vCurve ((1-ε)*c) Λ (Elem.uEps ε)) (Icc a b) ∧
    ContinuousOn (fun ε => coordV n (vCurve ((1-ε)*c) Λ (Elem.uEps ε)))
      (Icc a b) := by
  have he : ∀ ε ∈ Icc a b, (1-ε)*c ≠ 0 := by
    intro ε hε
    exact mul_ne_zero (by linarith [hε.2]) hc
  have hu : ContinuousOn (fun ε => |Elem.uEps ε|) (Icc a b) :=
    (Elem.bn01_continuousOn.mono (fun ε hε => ha.trans_le hε.1)).abs
  have hpow : ContinuousOn (fun ε =>
      |Elem.uEps ε| ^ (1 + alphaC ((1-ε)*c) / ((1-ε)*c)^2)) (Icc a b) := by
    apply hu.rpow
    · unfold alphaC
      exact continuousOn_const.add
        ((by fun_prop : ContinuousOn (fun ε : ℝ =>
          (((1-ε)*c)^2)*((((1-ε)*c)^2)+1)) (Icc a b)).div
          (by fun_prop) (fun ε hε => pow_ne_zero 2 (he ε hε)))
    · intro ε hε
      exact Or.inl (abs_pos.mpr (Elem.uEps_neg (ha.trans_le hε.1)).ne).ne'
  have hz : ContinuousOn (fun ε => zC ((1-ε)*c)) (Icc a b) := by
    unfold zC
    exact continuousOn_const.sub (continuousOn_const.div (by fun_prop)
      (fun ε hε => mul_ne_zero (by norm_num) (pow_ne_zero 2 (he ε hε))))
  have hq : ContinuousOn (fun ε => 1 / ((1-ε)*c)^2) (Icc a b) :=
    continuousOn_const.div (by fun_prop) (fun ε hε => pow_ne_zero 2 (he ε hε))
  have hv : ContinuousOn (fun ε => vCurve ((1-ε)*c) Λ (Elem.uEps ε)) (Icc a b) := by
    unfold vCurve
    exact (((continuousOn_const.rpow hz (by intro ε hε; left; norm_num)).mul
      (continuousOn_const.rpow hq (fun ε hε => Or.inl (abs_ne_zero.mpr hΛ)))).mul hpow).neg
  refine ⟨hv, ?_⟩
  unfold coordV
  exact (hv.abs.rpow_const (fun ε hε => Or.inr (by positivity))).neg

end CriticalCollapse.BnChainA.SourceBnc


@[expose] public section
namespace CriticalCollapse.BnChainA.SourceBnc
open Set B0 B0x287 Elem

/-- Graph node BNC-02(iii): background
monotonicity and exterior positivity give a positive radius slope on
the entire physical cone domain, including its centre and V=0 seam. -/
private theorem bnc02_background_slope {n : ℕ} (hn : 4 ≤ n) {Λ uIn V0 : ℝ}
    {Ω r φ : ℝ × ℝ → ℝ} (huIn : uIn < 0) (hV0 : 0 < V0)
    (hs : IsDoubleNullSolution 3 Λ (b0P n uIn V0) Ω r φ)
    (hMono : ∀ p ∈ b0D uIn,
      1/2 ≤ partialV (b0D uIn) (fun q => r (toUV n q)) p)
    (hExt : ∀ p ∈ regionExt uIn V0, 0 < partialV (regionExt uIn V0) r p) :
    ∀ p ∈ b0P n uIn V0, 0 < partialV (b0P n uIn V0) r p := by
  obtain ⟨_,hDer,_⟩ := Prio9.bn06_backgroundChart hn huIn hV0 hs
  intro p hp
  by_cases hneg : p.2 < 0
  · have hi : p ∈ toUV n '' b0D uIn := by
      rw [toUV_image_b0D (show 1 ≤ n by omega)]
      exact ⟨hp.1,hp.2.1,hp.2.2.1,hneg⟩
    obtain ⟨q,hq,rfl⟩ := hi
    have hJac := (CovRootA.centreChartJacobian hn hq.2.2).1
    have hpos : 0 < partialV (b0D uIn) (fun q => r (toUV n q)) q :=
      (by norm_num : (0:ℝ) < 1/2).trans_le (hMono q hq)
    rw [hDer q hq] at hpos
    exact (div_pos_iff_of_pos_right hJac).mp hpos
  · have he : p ∈ regionExt uIn V0 := ⟨hp.1,hp.2.1,le_of_not_gt hneg,hp.2.2.2⟩
    have hsub : regionExt uIn V0 ⊆ b0P n uIn V0 := fun p hp =>
      ⟨hp.1,hp.2.1,(b0Vchart_neg (n := n) hp.2.1).le.trans hp.2.2.1,hp.2.2.2⟩
    rw [← Model2.partialV_subset hsub (CovRootA.uniqueDiffOn_regionExt hV0) he
      (hs.2.2.2.1.differentiableOn (by norm_num) p hp)]
    exact hExt p he

/-- Graph node BNC-02(iii): the full
explicit data formula is jointly continuous on the actual moving cone
domain, including the centre and the change at V=0. This is not a
restriction to an exterior rectangle. -/
private theorem bnc02_moving_cone_continuous {D : Set (ℝ × ℝ)} {J : Set ℝ}
    {Λ : ℝ} {Ω r φ : ℝ × ℝ → ℝ}
    (hs : IsDoubleNullSolution 3 Λ D Ω r φ) (hJ : J ⊆ Ioi (0:ℝ))
    (hSlope : ∀ q ∈ D, 0 < partialV D r q) :
    ContinuousOn (fun p : ℝ × ℝ =>
      ((1-p.1)*φ (uEps p.1,p.2),r (uEps p.1,p.2),
        (2:ℝ)^(p.1*(2-p.1)) *
          (Ω (uEps p.1,p.2)/partialV D r (uEps p.1,p.2))^((1-p.1)^2) *
            partialV D r (uEps p.1,p.2)))
      {p | p.1 ∈ J ∧ (uEps p.1,p.2) ∈ D} := by
  let K := {p : ℝ × ℝ | p.1 ∈ J ∧ (uEps p.1,p.2) ∈ D}
  have hm : MapsTo (fun p : ℝ × ℝ => (uEps p.1,p.2)) K D := fun _ hp => hp.2
  have hu : ContinuousOn (fun p : ℝ × ℝ => uEps p.1) K :=
    bn01_continuousOn.comp continuousOn_fst (fun _ hp => hJ hp.1)
  have hline := hu.prodMk continuousOn_snd
  have hcΩ := hs.2.2.1.continuousOn.comp hline hm
  have hcr := hs.2.2.2.1.continuousOn.comp hline hm
  have hcφ := hs.2.2.2.2.1.continuousOn.comp hline hm
  have hcd := (Calc.contDiffOn_partialV hs.2.1 hs.2.2.2.1).continuousOn.comp hline hm
  have hcγ := hcΩ.div hcd (fun p hp => (hSlope _ hp.2).ne')
  have hpγ (p : ℝ × ℝ) (hp : p ∈ K) :
      0 < Ω (uEps p.1,p.2)/partialV D r (uEps p.1,p.2) :=
    div_pos (hs.2.2.2.2.2.1 _ hp.2) (hSlope _ hp.2)
  have hcPow := hcγ.rpow (show ContinuousOn (fun p : ℝ × ℝ => (1-p.1)^2) K by fun_prop)
    (fun p hp => Or.inl (hpγ p hp).ne')
  have hc2 : ContinuousOn (fun p : ℝ × ℝ => (2:ℝ)^(p.1*(2-p.1))) K :=
    ((Real.continuous_const_rpow (by norm_num : (2:ℝ) ≠ 0)).comp (by fun_prop)).continuousOn
  exact (show ContinuousOn (fun p : ℝ × ℝ => 1-p.1) K by fun_prop).mul hcφ |>.prodMk
    (hcr.prodMk ((hc2.mul hcPow).mul hcd))

end CriticalCollapse.BnChainA.SourceBnc


@[expose] public section
namespace CriticalCollapse.BnChainA.SourceBnc
open Set Elem DoubleNull

/-- Graph node BNC-02(iii): the same
cone-data formula is jointly continuous in every fixed increasing C4
outgoing chart. Both the lapse and radius slope receive its Jacobian;
their quotient is exactly invariant, including at closed endpoints. -/
private theorem bnc02_cone_chart_transport {D : Set (ℝ × ℝ)} {J I I' : Set ℝ}
    {Λ : ℝ} {Ω r φ : ℝ × ℝ → ℝ} {chart inv : ℝ → ℝ}
    (hs : IsDoubleNullSolution 3 Λ D Ω r φ) (hJ : J ⊆ Ioi (0:ℝ))
    (hSlope : ∀ q ∈ D, 0 < partialV D r q)
    (hc : IsIncrDiffeoOn 4 chart inv I I') :
    (∀ ε ∈ J, ∀ ξ ∈ I, (uEps ε,chart ξ) ∈ D →
      (Ω (uEps ε,chart ξ)*derivWithin chart I ξ) /
        (partialV D r (uEps ε,chart ξ)*derivWithin chart I ξ) =
      Ω (uEps ε,chart ξ)/partialV D r (uEps ε,chart ξ)) ∧
    ContinuousOn (fun p : ℝ × ℝ =>
      ((1-p.1)*φ (uEps p.1,chart p.2),r (uEps p.1,chart p.2),
        (2:ℝ)^(p.1*(2-p.1)) *
          ((Ω (uEps p.1,chart p.2)*derivWithin chart I p.2) /
            (partialV D r (uEps p.1,chart p.2)*derivWithin chart I p.2))^((1-p.1)^2) *
          (partialV D r (uEps p.1,chart p.2)*derivWithin chart I p.2)))
      {p | p.1 ∈ J ∧ p.2 ∈ I ∧ (uEps p.1,chart p.2) ∈ D} := by
  have hGamma (ε ξ : ℝ) (hξ : ξ ∈ I) :
      (Ω (uEps ε,chart ξ)*derivWithin chart I ξ) /
        (partialV D r (uEps ε,chart ξ)*derivWithin chart I ξ) =
      Ω (uEps ε,chart ξ)/partialV D r (uEps ε,chart ξ) :=
    mul_div_mul_right _ _ (hc.derivWithin_pos (by norm_num) hξ).ne'
  refine ⟨fun ε _ ξ hξ _ => hGamma ε ξ hξ,?_⟩
  let K := {p : ℝ × ℝ | p.1 ∈ J ∧ p.2 ∈ I ∧ (uEps p.1,chart p.2) ∈ D}
  have hmap : MapsTo (fun p : ℝ × ℝ => (p.1,chart p.2)) K
      {p | p.1 ∈ J ∧ (uEps p.1,p.2) ∈ D} := fun _ hp => ⟨hp.1,hp.2.2⟩
  have hChart : ContinuousOn (fun p : ℝ × ℝ => chart p.2) K :=
    hc.contDiffOn.continuousOn.comp continuousOn_snd (fun _ hp => hp.2.1)
  have hJac : ContinuousOn (fun p : ℝ × ℝ => derivWithin chart I p.2) K :=
    hc.contDiffOn_derivWithin.continuousOn.comp continuousOn_snd (fun _ hp => hp.2.1)
  have hData := (bnc02_moving_cone_continuous hs hJ hSlope).comp
    (continuousOn_fst.prodMk hChart) hmap
  have hLast := hData.snd.snd.mul hJac
  apply (hData.fst.prodMk (hData.snd.fst.prodMk hLast)).congr
  intro p hp
  dsimp only [Function.comp_apply,Pi.mul_apply]
  rw [hGamma p.1 p.2 hp.2.1]
  congr 2
  ring

end CriticalCollapse.BnChainA.SourceBnc


@[expose] public section
namespace CriticalCollapse.BnChainA.SourceBnc
open Set Filter Topology B0 B0x287 B0ChainB DoubleNull Elem BnChainA YClass Gcc258

/-- Graph node BNC-02: continuity of the
six source objects on each admissible compact parameter range. The data
formula is stated on the full moving physical cone in the fixed V chart;
the chart is the manuscript integral and its inverse on the full range.
The sole named predecessor is the entire B0-BG conclusion, copied from
the audited background interface, with both quantitative tables intact. -/
private theorem bnc02_objects_of_background {n : ℕ} (hn : 4 ≤ n)
    {Λ κ C C_I uIn V0 : ℝ} (hΛ : Λ < 0) (huIn1 : -1 < uIn)
    {Ω2 r φ : ℝ × ℝ → ℝ} (huIn : uIn < 0) (hV0 : 0 < V0)
    (hB0Bg :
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
    (0 < C_I ∧ 0 < C ∧ (let D := toUV n '' B0.regionII n Λ uIn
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
            C * |p.1| ^ ((j : ℝ) * (b0c n ^ 2 + 1) - 1)))) ) :
    ∃ εStar > 0, ∃ κ₁ > 0, ∃ κ₂ > 0,
    ∀ εFam ∈ Ioc 0 (min 1 (min εStar (eps1 uIn))),
    ∀ εa εb : ℝ, 0 < εa → εa ≤ εb → εb < εFam →
    ContinuousOn uEps (Icc εa εb) ∧
    ((∀ ε u : ℝ, bncCentreDatum (b0c n) ε u =
        (1-ε)*bncCentreDatum (b0c n) 0 u) ∧
      (∀ ε ∈ Icc εa εb, ∀ k : ℕ,
        ContDiffOn ℝ k (bncCentreDatum (b0c n) ε) (Icc uIn (uEps εa))) ∧
      ∀ ε₀ ∈ Icc εa εb, ∀ k : ℕ,
        Tendsto (fun ε => ckNorm k (uEps εa-uIn)
          (fun t => bncCentreDatum (b0c n) ε (uIn+t)-
            bncCentreDatum (b0c n) ε₀ (uIn+t))) (𝓝 ε₀) (𝓝 0)) ∧
    (ContinuousOn (fun p : ℝ × ℝ =>
      ((1-p.1)*φ (uEps p.1,p.2),r (uEps p.1,p.2),
        (2:ℝ)^(p.1*(2-p.1)) *
          (Ω2 (uEps p.1,p.2)/partialV (b0P n uIn V0) r (uEps p.1,p.2))^((1-p.1)^2) *
            partialV (b0P n uIn V0) r (uEps p.1,p.2)))
      {p | p.1 ∈ Icc εa εb ∧ (uEps p.1,p.2) ∈ b0P n uIn V0} ∧
      (∀ (I I' : Set ℝ) (chart inv : ℝ → ℝ),
        IsIncrDiffeoOn 4 chart inv I I' →
    (∀ ε ∈ (Icc εa εb), ∀ ξ ∈ I, (uEps ε,chart ξ) ∈ (b0P n uIn V0) →
      (Ω2 (uEps ε,chart ξ)*derivWithin chart I ξ) /
        (partialV (b0P n uIn V0) r (uEps ε,chart ξ)*derivWithin chart I ξ) =
      Ω2 (uEps ε,chart ξ)/partialV (b0P n uIn V0) r (uEps ε,chart ξ)) ∧
    ContinuousOn (fun p : ℝ × ℝ =>
      ((1-p.1)*φ (uEps p.1,chart p.2),r (uEps p.1,chart p.2),
        (2:ℝ)^(p.1*(2-p.1)) *
          ((Ω2 (uEps p.1,chart p.2)*derivWithin chart I p.2) /
            (partialV (b0P n uIn V0) r (uEps p.1,chart p.2)*derivWithin chart I p.2))^((1-p.1)^2) *
          (partialV (b0P n uIn V0) r (uEps p.1,chart p.2)*derivWithin chart I p.2)))
      {p | p.1 ∈ (Icc εa εb) ∧ p.2 ∈ I ∧ (uEps p.1,chart p.2) ∈ (b0P n uIn V0)} ) ) ∧
    (ContinuousOn (fun p : ℝ × ℝ => bnTildeV n uIn V0 Ω2 r p.1 p.2)
        (Icc εa εb ×ˢ Icc 0 V0) ∧
      (∀ ε ∈ Icc εa εb, ∀ V ∈ Icc 0 V0,
        derivWithin (bnTildeV n uIn V0 Ω2 r ε) (Icc 0 V0) V =
          bnTildeJacobian n uIn V0 Ω2 r ε V ∧
        κ₁ ≤ derivWithin (bnTildeV n uIn V0 Ω2 r ε) (Icc 0 V0) V ∧
        derivWithin (bnTildeV n uIn V0 Ω2 r ε) (Icc 0 V0) V ≤ κ₂) ∧
      (∃ M ≥ (1:ℝ), ∀ ε ∈ Icc εa εb,
        0 < bnTildeV n uIn V0 Ω2 r ε V0 ∧
        ContDiffOn ℝ 4 (bnTildeV n uIn V0 Ω2 r ε) (Icc 0 V0) ∧
        ContDiffOn ℝ 4 (Function.invFunOn (bnTildeV n uIn V0 Ω2 r ε) (Icc 0 V0))
          (Icc 0 (bnTildeV n uIn V0 Ω2 r ε V0)) ∧
        ckNorm 4 V0 (bnTildeV n uIn V0 Ω2 r ε) +
          ckNorm 4 (bnTildeV n uIn V0 Ω2 r ε V0)
            (Function.invFunOn (bnTildeV n uIn V0 Ω2 r ε) (Icc 0 V0)) ≤ M) ∧
      ∀ Vsharp ∈ Icc 0 (κ₁*V0/2),
        ContinuousOn (fun ε => Function.invFunOn (bnTildeV n uIn V0 Ω2 r ε)
          (Icc 0 V0) Vsharp) (Icc εa εb)) ∧
    (ContinuousOn (fun ε => vCurve ((1-ε)*b0c n) Λ (uEps ε)) (Icc εa εb) ∧
      ContinuousOn (fun ε => coordV n (vCurve ((1-ε)*b0c n) Λ (uEps ε))) (Icc εa εb)) ∧
    (∀ (I I' : Set ℝ) (chart R R' Φ Φ' : ℝ → ℝ),
      BijOn chart I' I → InjOn R I →
      (∀ x ∈ I', R' x = R (chart x)) →
      (∀ x ∈ I', Φ' x = Φ (chart x)) →
      R' '' I' = R '' I ∧ ∀ ρ ∈ R '' I,
        Φ' (Function.invFunOn R' I' ρ) = Φ (Function.invFunOn R I ρ)) := by
  obtain ⟨⟨εStar,hStar,κ₁,hκ₁,κ₂,hκ₂,hBounds⟩,_,_⟩ :=
    bn10i_of_inputs huIn hV0 hB0Bg
  refine ⟨εStar,hStar,κ₁,hκ₁,κ₂,hκ₂,?_⟩
  intro εFam hFam εa εb ha hab hb
  have hJ : Icc εa εb ⊆ Ioi (0:ℝ) := fun ε hε => ha.trans_le hε.1
  have hU : Ioo (0:ℝ) εFam ⊆ Ioi (0:ℝ) := fun _ hε => hε.1
  have hJU : Icc εa εb ⊆ Ioo (0:ℝ) εFam := fun ε hε => ⟨hJ hε,hε.2.trans_lt hb⟩
  have hue (ε : ℝ) (hε : ε ∈ Ioo 0 εFam) : uEps ε ∈ Ico uIn 0 := by
    have heps : ε < eps1 uIn := hε.2.trans_le (hFam.2.trans ((min_le_right _ _).trans (min_le_right _ _)))
    exact ⟨((bn01_between_iff huIn huIn1 hε.1).mpr heps).1.le,uEps_neg hε.1⟩
  have hEsub : regionExt uIn V0 ⊆ b0P n uIn V0 := fun p hp =>
    ⟨hp.1,hp.2.1,(b0Vchart_neg (n := n) hp.2.1).le.trans hp.2.2.1,hp.2.2.2⟩
  have hΩ := hB0Bg.1.1.2.2.1.mono hEsub
  have hr := hB0Bg.1.1.2.2.2.1.mono hEsub
  have hΩpos : ∀ p ∈ regionExt uIn V0, 0 < Ω2 p :=
    fun p hp => hB0Bg.1.1.2.2.2.2.2.1 p (hEsub hp)
  have hrpos : ∀ p ∈ regionExt uIn V0, 0 < partialV (regionExt uIn V0) r p :=
    fun p hp => (hB0Bg.2.2.1 p hp).2.trans_le (hB0Bg.2.2.1 p hp).1
  have hm : MapsTo (fun p : ℝ × ℝ => (uEps p.1,p.2))
      (Ioo 0 εFam ×ˢ Icc 0 V0) (regionExt uIn V0) :=
    fun p hp => ⟨(hue p.1 hp.1).1,(hue p.1 hp.1).2,hp.2⟩
  obtain ⟨hg,hgpos⟩ := bnc02_integrand_regular (n := n) hV0 hU hm hΩ hr hΩpos hrpos
  have hNorm := bnc02_uniform_integral_charts hab hV0 (uniqueDiffOn_Ioo 0 εFam) hJU hg hgpos
  have hγ : ContinuousOn (fun p : ℝ × ℝ => Ω2 (uEps p.1,p.2)/
      partialV (regionExt uIn V0) r (uEps p.1,p.2)) (Icc εa εb ×ˢ Icc 0 V0) := by
    have hline : ContinuousOn (fun p : ℝ × ℝ => (uEps p.1,p.2))
        (Icc εa εb ×ˢ Icc 0 V0) := (bn01_continuousOn.comp continuousOn_fst
      (fun p hp => hJ hp.1)).prodMk continuousOn_snd
    have hmap : MapsTo (fun p : ℝ × ℝ => (uEps p.1,p.2))
        (Icc εa εb ×ˢ Icc 0 V0) (regionExt uIn V0) := fun p hp => hm ⟨hJU hp.1,hp.2⟩
    exact (hΩ.continuousOn.comp hline hmap).div
      ((Calc.contDiffOn_partialV (CovRootA.uniqueDiffOn_regionExt hV0) hr).continuousOn.comp hline hmap)
      (fun p hp => (hrpos _ (hmap hp)).ne')
  have hγpos (p : ℝ × ℝ) (hp : p ∈ Icc εa εb ×ˢ Icc 0 V0) :
      0 < Ω2 (uEps p.1,p.2)/partialV (regionExt uIn V0) r (uEps p.1,p.2) :=
    div_pos (hΩpos _ (hm ⟨hJU hp.1,hp.2⟩)) (hrpos _ (hm ⟨hJU hp.1,hp.2⟩))
  have hF := bnc02_tildeV_joint_continuous (n := n) hab ha hV0.le hγ hγpos
  have hd (ε : ℝ) (hε : ε ∈ Icc εa εb) :=
    bn10i_coordinate_derivative (n := n) hV0 (hue ε (hJU hε)) hΩ hr
      (fun V hV => hΩpos _ (@hm (ε,V) ⟨hJU hε,hV⟩))
      (fun V hV => hrpos _ (@hm (ε,V) ⟨hJU hε,hV⟩))
  have hbds (ε : ℝ) (hε : ε ∈ Icc εa εb) := hBounds ε
    ⟨hJ hε,(hε.2.trans_lt hb).trans_le
      (hFam.2.trans ((min_le_right _ _).trans (min_le_left _ _)))⟩
  have hDiffeo (ε : ℝ) (hε : ε ∈ Icc εa εb) :=
    bnc02_tildeV_C4_diffeomorphism (n := n) hV0 (hJ hε) (hue ε (hJU hε)) hΩ hr
      (fun V hV => hΩpos _ (@hm (ε,V) ⟨hJU hε,hV⟩))
      (fun V hV => hrpos _ (@hm (ε,V) ⟨hJU hε,hV⟩))
  have hInv (Vsharp : ℝ) (hVsharp : Vsharp ∈ Icc 0 (κ₁*V0/2)) :
      ContinuousOn (fun ε => Function.invFunOn (bnTildeV n uIn V0 Ω2 r ε)
        (Icc 0 V0) Vsharp) (Icc εa εb) := by
    apply bnc02_inverse_parameter_continuous isCompact_Icc isCompact_Icc hF
      (fun ε hε => (hDiffeo ε hε).2.strictMonoOn.injOn) continuousOn_const
    intro ε hε
    have hlower := mul_sub_le_sub_of_le_deriv
      ((hDiffeo ε hε).2.contDiffOn.differentiableOn (by norm_num))
      (fun V hV => (hbds ε hε V hV).2.1) (a := 0) le_rfl hV0.le le_rfl
    have hzero : bnTildeV n uIn V0 Ω2 r ε 0 = 0 := by simp [bnTildeV]
    simp only [sub_zero,hzero] at hlower
    have hRange : Vsharp ∈ Icc 0 (bnTildeV n uIn V0 Ω2 r ε V0) :=
      ⟨hVsharp.1,hVsharp.2.trans (by linarith only [hlower,mul_pos hκ₁ hV0])⟩
    exact (hDiffeo ε hε).2.rightInvOn.surjOn (hDiffeo ε hε).2.mapsTo_inv hRange
  have hSlope := bnc02_background_slope hn huIn hV0 hB0Bg.1.1
    (fun p hp => (hB0Bg.2.1 p hp).2.1) hrpos
  refine ⟨bn01_continuousOn.mono hJ,⟨?_,?_,?_⟩,
    ⟨bnc02_moving_cone_continuous hB0Bg.1.1 hJ hSlope,?_⟩,
    ⟨hF,?_,?_,hInv⟩,?_,?_⟩
  · intro ε u
    simp only [bncCentreDatum,sub_zero]
    ring
  · intro ε _ k
    unfold bncCentreDatum
    apply contDiffOn_const.mul
    apply (show ContDiffOn ℝ k (fun u : ℝ => -u) (Icc uIn (uEps εa)) by fun_prop).log
    intro u hu
    exact (neg_pos.mpr (hu.2.trans_lt (uEps_neg ha))).ne'
  · intro ε₀ _ k
    exact bnc02_centreDatum_continuous (uIn := uIn) (ε₀ := ε₀) (uEps_neg ha) k
  · intro I I' chart inv hc
    exact bnc02_cone_chart_transport hB0Bg.1.1 hJ hSlope hc
  · intro ε hε V hV
    exact ⟨(hd ε hε V hV).2,(hbds ε hε V hV).2⟩
  · exact hNorm
  · exact bnc02_interfaces (b0Par_c_pos n hn).ne' hΛ.ne ha
      (hb.trans_le (hFam.2.trans (min_le_left _ _))) n
  · intro I I' chart R R' Φ Φ' hc hr he hp
    exact bnc02_area_datum_gauge_invariant hc hr he hp

end CriticalCollapse.BnChainA.SourceBnc


@[expose] public section
namespace CriticalCollapse.BnChainA
open Set Filter Topology B0 B0x287 B0ChainB DoubleNull Elem YClass Gcc258
open scoped ContDiff

/-- Graph node BNC-02. The landed FULL B0-BG
producer constructs one actual background, and all six original continuity
clauses follow without a named predecessor hypothesis. Every background
clause is retained on those SAME fields; source constants precede the cone,
compact epsilon interval and all data. The source support is replayed in
this owned module without modifying the absent read-only providers. -/
theorem bnc02_from_landed_background (n : ℕ) (hn : 4 ≤ n) (Λ : ℝ) (hΛ : Λ < 0) :
    ∃ U Vstar κ C C_I : ℝ,
      0 < U ∧ 0 < Vstar ∧ 0 < κ ∧ 0 < C ∧ 0 < C_I ∧
      ∀ uIn V0 : ℝ, |uIn| ≤ U → uIn < 0 → 0 < V0 → V0 ≤ Vstar →
      ∃ Ω2 r φ : ℝ × ℝ → ℝ,
    (    (IsDoubleNullSolution 3 Λ (b0P n uIn V0) Ω2 r φ ∧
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
    ∃ εStar > 0, ∃ κ₁ > 0, ∃ κ₂ > 0,
    ∀ εFam ∈ Ioc 0 (min 1 (min εStar (eps1 uIn))),
    ∀ εa εb : ℝ, 0 < εa → εa ≤ εb → εb < εFam →
    ContinuousOn uEps (Icc εa εb) ∧
    ((∀ ε u : ℝ, bncCentreDatum (b0c n) ε u =
        (1-ε)*bncCentreDatum (b0c n) 0 u) ∧
      (∀ ε ∈ Icc εa εb, ∀ k : ℕ,
        ContDiffOn ℝ k (bncCentreDatum (b0c n) ε) (Icc uIn (uEps εa))) ∧
      ∀ ε₀ ∈ Icc εa εb, ∀ k : ℕ,
        Tendsto (fun ε => ckNorm k (uEps εa-uIn)
          (fun t => bncCentreDatum (b0c n) ε (uIn+t)-
            bncCentreDatum (b0c n) ε₀ (uIn+t))) (𝓝 ε₀) (𝓝 0)) ∧
    (ContinuousOn (fun p : ℝ × ℝ =>
      ((1-p.1)*φ (uEps p.1,p.2),r (uEps p.1,p.2),
        (2:ℝ)^(p.1*(2-p.1)) *
          (Ω2 (uEps p.1,p.2)/partialV (b0P n uIn V0) r (uEps p.1,p.2))^((1-p.1)^2) *
            partialV (b0P n uIn V0) r (uEps p.1,p.2)))
      {p | p.1 ∈ Icc εa εb ∧ (uEps p.1,p.2) ∈ b0P n uIn V0} ∧
      (∀ (I I' : Set ℝ) (chart inv : ℝ → ℝ),
        IsIncrDiffeoOn 4 chart inv I I' →
    (∀ ε ∈ (Icc εa εb), ∀ ξ ∈ I, (uEps ε,chart ξ) ∈ (b0P n uIn V0) →
      (Ω2 (uEps ε,chart ξ)*derivWithin chart I ξ) /
        (partialV (b0P n uIn V0) r (uEps ε,chart ξ)*derivWithin chart I ξ) =
      Ω2 (uEps ε,chart ξ)/partialV (b0P n uIn V0) r (uEps ε,chart ξ)) ∧
    ContinuousOn (fun p : ℝ × ℝ =>
      ((1-p.1)*φ (uEps p.1,chart p.2),r (uEps p.1,chart p.2),
        (2:ℝ)^(p.1*(2-p.1)) *
          ((Ω2 (uEps p.1,chart p.2)*derivWithin chart I p.2) /
            (partialV (b0P n uIn V0) r (uEps p.1,chart p.2)*derivWithin chart I p.2))^((1-p.1)^2) *
          (partialV (b0P n uIn V0) r (uEps p.1,chart p.2)*derivWithin chart I p.2)))
      {p | p.1 ∈ (Icc εa εb) ∧ p.2 ∈ I ∧ (uEps p.1,chart p.2) ∈ (b0P n uIn V0)} ) ) ∧
    (ContinuousOn (fun p : ℝ × ℝ => bnTildeV n uIn V0 Ω2 r p.1 p.2)
        (Icc εa εb ×ˢ Icc 0 V0) ∧
      (∀ ε ∈ Icc εa εb, ∀ V ∈ Icc 0 V0,
        derivWithin (bnTildeV n uIn V0 Ω2 r ε) (Icc 0 V0) V =
          bnTildeJacobian n uIn V0 Ω2 r ε V ∧
        κ₁ ≤ derivWithin (bnTildeV n uIn V0 Ω2 r ε) (Icc 0 V0) V ∧
        derivWithin (bnTildeV n uIn V0 Ω2 r ε) (Icc 0 V0) V ≤ κ₂) ∧
      (∃ M ≥ (1:ℝ), ∀ ε ∈ Icc εa εb,
        0 < bnTildeV n uIn V0 Ω2 r ε V0 ∧
        ContDiffOn ℝ 4 (bnTildeV n uIn V0 Ω2 r ε) (Icc 0 V0) ∧
        ContDiffOn ℝ 4 (Function.invFunOn (bnTildeV n uIn V0 Ω2 r ε) (Icc 0 V0))
          (Icc 0 (bnTildeV n uIn V0 Ω2 r ε V0)) ∧
        ckNorm 4 V0 (bnTildeV n uIn V0 Ω2 r ε) +
          ckNorm 4 (bnTildeV n uIn V0 Ω2 r ε V0)
            (Function.invFunOn (bnTildeV n uIn V0 Ω2 r ε) (Icc 0 V0)) ≤ M) ∧
      ∀ Vsharp ∈ Icc 0 (κ₁*V0/2),
        ContinuousOn (fun ε => Function.invFunOn (bnTildeV n uIn V0 Ω2 r ε)
          (Icc 0 V0) Vsharp) (Icc εa εb)) ∧
    (ContinuousOn (fun ε => vCurve ((1-ε)*b0c n) Λ (uEps ε)) (Icc εa εb) ∧
      ContinuousOn (fun ε => coordV n (vCurve ((1-ε)*b0c n) Λ (uEps ε))) (Icc εa εb)) ∧
    (∀ (I I' : Set ℝ) (chart R R' Φ Φ' : ℝ → ℝ),
      BijOn chart I' I → InjOn R I →
      (∀ x ∈ I', R' x = R (chart x)) →
      (∀ x ∈ I', Φ' x = Φ (chart x)) →
      R' '' I' = R '' I ∧ ∀ ρ ∈ R '' I,
        Φ' (Function.invFunOn R' I' ρ) = Φ (Function.invFunOn R I ρ)) := by
  obtain ⟨UB,VB,κ,C,C_I,hUB,hVB,hκ,hC,hCI,provide⟩ :=
    B0ChainC.b0Bg_source n hn Λ hΛ
  refine ⟨min UB (1/2),VB,κ,C,C_I,lt_min hUB (by norm_num),hVB,hκ,hC,hCI,?_⟩
  intro uIn V0 hu huIn hV0 hVstar
  obtain ⟨Ω2,r,φ,hBG⟩ := provide uIn V0 (hu.trans (min_le_left _ _)) huIn hV0 hVstar
  have huIn1 : -1 < uIn := by
    have hhalf : |uIn| ≤ (1/2:ℝ) := hu.trans (min_le_right _ _)
    linarith [neg_abs_le uIn]
  exact ⟨Ω2,r,φ,hBG,SourceBnc.bnc02_objects_of_background hn hΛ huIn1 huIn hV0 hBG⟩

end CriticalCollapse.BnChainA
