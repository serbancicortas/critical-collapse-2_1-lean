module

public import CriticalCollapse.Proofs.BnChainB.SourceForwardUniversal

@[expose] public section
namespace CriticalCollapse.BnChainB
open Set Filter Topology Function Geom B0 B0x287 B0ChainB DoubleNull Elem EpsChainA CextO
open scoped ContDiff

/-- Graph nodes BN-04 and BN-04/route-mgthm (BRANCH-NEGATIVE L.147–152;
COVERING L.33–43): for each admissible fixed background, the forward
development restricts at the inverse image of the canonical retained
width. The full BN-03 premise concerns the same prescribed cone datum. -/
theorem bn04_at_canonical_cutoff_of_inputs
    (n : ℕ) (hn : 4 ≤ n) (Λ : ℝ) (hΛ : Λ < 0) :
    ∃ U > 0, ∀ (uIn V0 : ℝ), |uIn| ≤ U → uIn < 0 → V0 ∈ Ioc (0:ℝ) 1 →
    ∀ (κ C C_I : ℝ) (Ω2 r φ : ℝ × ℝ → ℝ),
    ∀ (_hBG :
    ((IsDoubleNullSolution 3 Λ (b0P n uIn V0) Ω2 r φ ∧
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
            C * |p.1| ^ ((j : ℝ) * (b0c n ^ (2 : ℕ) + 1) - 1)))))),
    ∀ (_hBn03 : ∃ εMass > 0, ∃ Cmass > 0, ∀ ε ∈ Ioo (0:ℝ) εMass,
      ∀ (D : Set (ℝ × ℝ)) (ΩE rE φE : ℝ × ℝ → ℝ),
      IsDevelopment 2 Λ (forwardRadius r V0 ε) (forwardDatum n r φ V0 ε) D ΩE rE φE →
      (∀ V ∈ Icc (0:ℝ) V0, ∃ e : ℝ, |e| ≤ Cmass*ε ∧
        hawkingMass Λ D ΩE rE (0,2*r (uEps ε,V))-1 =
          |Λ| *|uEps ε|^2*(-8/(b0c n^2+2)+1/4+e) ∧
        hawkingMass Λ D ΩE rE (0,2*r (uEps ε,V)) < 1) ∧
      (∀ v ∈ Icc 0 (2*forwardRadius r V0 ε),
        0 ≤ partialV D (hawkingMass Λ D ΩE rE) (0,v)) ∧
      MonotoneOn (fun v => hawkingMass Λ D ΩE rE (0,v))
        (Icc 0 (2*forwardRadius r V0 ε)) ∧
      (∀ p ∈ initialCone (forwardRadius r V0 ε), hawkingMass Λ D ΩE rE p < 1) ∧
      MonotoneOn (fun V => hawkingMass Λ D ΩE rE (0,2*r (uEps ε,V))) (Icc 0 V0) ∧
      ∀ V ∈ Icc 0 V0,
        0 ≤ derivWithin (fun W => hawkingMass Λ D ΩE rE (0,2*r (uEps ε,W)))
          (Icc 0 V0) V),
    let L := (4 : ℝ)^(-(b0c n^2+2))
    let Vsharp := min (min (1 : ℝ) (κ / (2*C)) * L * V0 / 2) V0
    ∃ εMG > 0, ∀ ε ∈ Ioo (0:ℝ) εMG,
      ContDiffOn ℝ 3 (forwardDatum n r φ V0 ε) (Icc 0 (forwardRadius r V0 ε)) ∧
      ∃ ΩF rF φF : ℝ × ℝ → ℝ,
      IsMaximalDevelopment 2 Λ (forwardRadius r V0 ε) (forwardDatum n r φ V0 ε)
        (domainOfDependence (forwardRadius r V0 ε)) ΩF rF φF ∧
      (∀ ρ ∈ Ioc (0:ℝ) (forwardRadius r V0 ε),
        IsDevelopment 2 Λ ρ (forwardDatum n r φ V0 ε) (domainOfDependence ρ) ΩF rF φF) ∧
        let tildeV := BnChainA.bnTildeV n uIn V0 Ω2 r ε
        let Vsharpε := invFunOn tildeV (Icc 0 V0) Vsharp
        let ρ₀ := r (uEps ε,Vsharpε)
        Vsharpε ∈ Ioo (0:ℝ) V0 ∧ tildeV Vsharpε = Vsharp ∧
        ρ₀ ∈ Ioo (0:ℝ) (forwardRadius r V0 ε) ∧
        IsDevelopment 2 Λ ρ₀ (forwardDatum n r φ V0 ε) (domainOfDependence ρ₀) ΩF rF φF ∧
        ∀ (D : Set (ℝ × ℝ)) (Ω' r' φ' : ℝ × ℝ → ℝ),
          IsMaximalDevelopment 2 Λ (forwardRadius r V0 ε) (forwardDatum n r φ V0 ε) D Ω' r' φ' →
          D = domainOfDependence (forwardRadius r V0 ε) ∧
          {p ∈ domainOfDependence (forwardRadius r V0 ε) | p.2 ≤ 2*ρ₀} ⊆ D := by
  obtain ⟨U,hU,forward⟩ := bn04_source_of_bn03 n hn Λ hΛ
  refine ⟨U,hU,?_⟩
  intro uIn V0 huBound huIn hV0 κ C C_I Ω2 r φ hBG hBn03
  obtain ⟨εF,hεF,κF,hκF,hFamily⟩ := forward uIn V0 huBound huIn hV0 κ C C_I Ω2 r φ hBG hBn03
  dsimp only
  let L := (4 : ℝ)^(-(b0c n^2+2))
  let Vsharp := min (min (1 : ℝ) (κ / (2*C)) * L * V0 / 2) V0
  have hC : 0 < C := hBG.2.2.2.2.2.2.1
  have hκ : 0 < κ := by
    have hp : (uIn,(0:ℝ)) ∈ regionExt uIn V0 := ⟨le_rfl,huIn,le_rfl,hV0.1.le⟩
    have hU : 0 < |uIn|^(b0c n^2+2) := Real.rpow_pos_of_pos (abs_pos.mpr huIn.ne) _
    linarith [(mul_pos_iff_of_pos_right hU).mp (hBG.2.2.1 _ hp).2]
  have hL : 0 < L := Real.rpow_pos_of_pos (by norm_num) _
  have hκmin : 0 < min (1 : ℝ) (κ / (2*C)) :=
    lt_min zero_lt_one (div_pos hκ (mul_pos (by norm_num) hC))
  have hSharp : 0 < Vsharp :=
    lt_min (div_pos (mul_pos (mul_pos hκmin hL) hV0.1) (by norm_num)) hV0.1
  have hWidth : Vsharp < L * V0 := by
    have hm := mul_le_mul_of_nonneg_right (min_le_left (1 : ℝ) (κ / (2*C))) hL.le
    have hmv := mul_le_mul_of_nonneg_right hm hV0.1.le
    exact (min_le_left _ _).trans_lt (by nlinarith [mul_pos hL hV0.1])
  have hEnd := (bn10i_full_background_chart huIn hV0.1 hBG).2.2
  have hEarly := (bn01_tendsto_zero.mono_right nhdsWithin_le_nhds).eventually
    (eventually_gt_nhds huIn)
  obtain ⟨eChart,heChart,hNear⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp
    ((hEnd.eventually (eventually_gt_nhds hWidth)).and hEarly)
  refine ⟨min εF eChart,lt_min hεF heChart,?_⟩
  intro ε hε
  obtain ⟨hd,ΩF,rF,φF,hmax,restrictions,hOriginal⟩ :=
    hFamily ε ⟨hε.1,hε.2.trans_le (min_le_left _ _)⟩
  obtain ⟨hTop,hEarly'⟩ := hNear ⟨hε.1,hε.2.trans_le (min_le_right _ _)⟩
  have huε : uEps ε ∈ Ico uIn 0 := ⟨hEarly'.le,uEps_neg hε.1⟩
  have hsub : regionExt uIn V0 ⊆ b0P n uIn V0 := by
    intro p hp
    exact ⟨hp.1,hp.2.1,(b0Vchart_neg (n := n) hp.2.1).le.trans hp.2.2.1,hp.2.2.2⟩
  have hSol := hBG.1.1
  have hΩ : ContDiffOn ℝ 3 Ω2 (regionExt uIn V0) := hSol.2.2.1.mono hsub
  have hr : ContDiffOn ℝ 4 r (regionExt uIn V0) := hSol.2.2.2.1.mono hsub
  have hline : MapsTo (fun V => (uEps ε,V)) (Icc 0 V0) (regionExt uIn V0) :=
    fun V hV => ⟨huε.1,huε.2,hV.1,hV.2⟩
  have hΩpos : ∀ V ∈ Icc 0 V0, 0 < Ω2 (uEps ε,V) :=
    fun V hV => hSol.2.2.2.2.2.1 _ (hsub (hline hV))
  have hRp : ∀ V ∈ Icc 0 V0, 0 < partialV (regionExt uIn V0) r (uEps ε,V) := by
    intro V hV
    exact ((hBG.2.2.1 _ (hline hV)).2).trans_le (hBG.2.2.1 _ (hline hV)).1
  obtain ⟨_,diffeo⟩ := BnChainA.bnc02_tildeV_C4_diffeomorphism hV0.1 hε.1 huε hΩ hr hΩpos hRp
  have htrace : ContDiffOn ℝ 1 (fun V => r (uEps ε,V)) (Icc 0 V0) :=
    (hr.of_le (by norm_num)).comp (contDiffOn_const.prodMk contDiffOn_id) hline
  have htracepos : ∀ V ∈ Icc 0 V0,
      0 < derivWithin (fun W => r (uEps ε,W)) (Icc 0 V0) V := by
    intro V hV
    have hv := (B0.hasDerivWithinAt_vslice
      (hr.differentiableOn (by norm_num) _ (hline hV)) hline).derivWithin
        (uniqueDiffOn_Icc hV0.1 V hV)
    rw [hv]
    exact hRp V hV
  have hzero : 0 ≤ r (uEps ε,0) := by
    have hh := hBG.2.2.2.1.2 (uEps ε,0) (hline ⟨le_rfl,hV0.1.le⟩)
    exact hh.2.2.le.trans hh.2.1
  let T := BnChainA.bnTildeV n uIn V0 Ω2 r ε
  let Vcut := invFunOn T (Icc 0 V0) Vsharp
  have hc' : Vsharp ∈ Icc 0 (T V0) := ⟨hSharp.le,hTop.le⟩
  have hVcut : Vcut ∈ Icc 0 V0 := diffeo.mapsTo_inv hc'
  have hEq : T Vcut = Vsharp := diffeo.rightInvOn hc'
  have hT₀ : T 0 = 0 := by simp [T,BnChainA.bnTildeV]
  have hVcut' : Vcut ∈ Ioo 0 V0 := by
    refine ⟨?_,?_⟩
    · by_contra! h
      have he : Vcut = 0 := le_antisymm h hVcut.1
      rw [he,hT₀] at hEq
      linarith
    · by_contra! h
      have he : Vcut = V0 := le_antisymm hVcut.2 h
      rw [he] at hEq
      exact hTop.ne hEq.symm
  have hStrict := Model2.strictMonoOn_of_derivWithin_pos ordConnected_Icc
    htrace.continuousOn htracepos
  have hρ : r (uEps ε,Vcut) ∈ Ioo (0:ℝ) (forwardRadius r V0 ε) :=
    ⟨hzero.trans_lt (hStrict ⟨le_rfl,hV0.1.le⟩ hVcut hVcut'.1),
      hStrict hVcut ⟨hV0.1.le,le_rfl⟩ hVcut'.2⟩
  refine ⟨hd,ΩF,rF,φF,hmax,restrictions,hVcut',hEq,hρ,restrictions _ ⟨hρ.1,hρ.2.le⟩,?_⟩
  intro D Ω' r' φ' hmax'
  have hOriginalWidth : κF*V0/2 ∈ Ioc (0:ℝ) (κF*V0/2) := ⟨div_pos (mul_pos hκF hV0.1) (by norm_num),le_rfl⟩
  have hD := ((hOriginal _ hOriginalWidth).2.2.2.2 D Ω' r' φ' hmax').1
  exact ⟨hD,fun p hp => hD.symm ▸ hp.1⟩

end CriticalCollapse.BnChainB
