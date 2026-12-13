module

public import CriticalCollapse.Proofs.BnChainA.PhysicalGammaExterior
public import CriticalCollapse.Proofs.BnChainA.MassConeTransport
public import CriticalCollapse.Proofs.BnChainA.MassUniformControl
public import CriticalCollapse.Proofs.BnChainB.ForwardMassRegularity
public import CriticalCollapse.Proofs.BnChainB.FixedBackgroundForward
public import CriticalCollapse.Proofs.EpsChainA.BackgroundConeSizes

@[expose] public section
namespace CriticalCollapse.BnChainA
open Set Filter Topology B0 B0x287 B0ChainB DoubleNull Elem BnChainB CextO
open scoped ContDiff

/-- Graph node BN-03 (BRANCH-NEGATIVE L.117–129). The full physical
cone mass conclusion holds at the C2 regularity of the finite-cone route,
on the same prescribed area datum and fixed background. The normalized mass
calculation uses the cone transport estimates and gamma asymptotics. -/
theorem bn03_source
    (n : ℕ) (hn : 4 ≤ n) (Λ : ℝ) (hΛ : Λ < 0)
    (κ C C_I : ℝ) (hκ : 0 < κ) (hC : 0 < C) (_hCI : 0 < C_I) :
    ∃ U Vstar : ℝ, 0 < U ∧ 0 < Vstar ∧
    ∃ K > 0, ∃ ε₀ > 0,
    ∀ uIn V0 : ℝ, |uIn| ≤ U → uIn < 0 → 0 < V0 → V0 ≤ Vstar →
    ∀ Ω2 r φ : ℝ × ℝ → ℝ,
    (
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
            C * |p.1| ^ ((j : ℝ) * (b0c n ^ (2 : ℕ) + 1) - 1)))) )) →
    ∀ ε ∈ Ioo (0:ℝ) ε₀, uIn ≤ uEps ε →
      ∀ (D : Set (ℝ × ℝ)) (ΩE rE φE : ℝ × ℝ → ℝ),
      IsDevelopment 2 Λ (forwardRadius r V0 ε)
        (forwardDatum n r φ V0 ε) D ΩE rE φE →
      let m := fun v => hawkingMass Λ D ΩE rE (0,v)
      ∃ E : ℝ → ℝ,
      (∀ V ∈ Icc 0 V0,
        |E V| ≤ K*ε ∧
        m (2*r (uEps ε,V))-1 =
          |Λ| * |uEps ε|^2*(-8/(b0c n^2+2)+1/4+E V) ∧
        m (2*r (uEps ε,V))<1) ∧
      (∀ v ∈ Icc 0 (2*r (uEps ε,V0)),
        0 ≤ partialV (D) (hawkingMass Λ (D) (ΩE) (rE)) (0,v)) ∧
      MonotoneOn (m)
        (Icc 0 (2*r (uEps ε,V0))) ∧
      (∀ p ∈ initialCone (r (uEps ε,V0)), hawkingMass Λ (D) (ΩE) (rE) p<1) ∧
      MonotoneOn (fun V => m (2*r (uEps ε,V))) (Icc 0 V0) ∧
      ∀ V ∈ Icc 0 V0,
        0 ≤ derivWithin (fun W => m (2*r (uEps ε,W))) (Icc 0 V0) V := by
  obtain ⟨UG,hUG,CG,hCG,gamma⟩ := bn03_physical_gamma_exterior n hn Λ κ C hΛ hκ hC
  let CS := max C C_I
  obtain ⟨UM,hUM,CM,hCM,mass⟩ := bn03_mass_cone_transport n hn Λ CS hΛ
    (hC.le.trans (le_max_left _ _))
  let a := b0c n ^ 2
  let M := max CG (max C CM)
  have ha : 0 ≤ a := sq_nonneg _
  have ha1 : a ≤ 1 := (b0Par_c_sq_mem n hn).1.2.le
  have hδ : 0 < 2-b0alpha n := by
    have hc : b0c n^2 < 1 := (b0Par_c_sq_mem n hn).1.2
    unfold b0alpha
    nlinarith [mul_pos (sub_pos.mpr hc) (show 0 < b0c n^2+2 by positivity)]
  obtain ⟨K,hK,cap,hcap,hbound⟩ := bn03_uniform_normalized_control a Λ M
  let w := a+1
  let UP := (1/(2*b0K n Λ))^(1/w)
  have hB := b0K_pos n hΛ
  have hw : 0 < w := by dsimp [w]; positivity
  have hhalf : 0 < 1/(2*b0K n Λ) := by positivity
  have hUP : 0 < UP := Real.rpow_pos_of_pos hhalf _
  have hpower : UP^w = 1/(2*b0K n Λ) := by
    simpa only [UP,one_div] using Real.rpow_inv_rpow hhalf.le hw.ne'
  have hsmall : ∀ᶠ ε : ℝ in 𝓝[>] 0,
      ε < 1 ∧ ε < cap ∧ K*ε < 29/24 ∧
      |uEps ε|^(2-b0alpha n) ≤ ε ∧ |uEps ε|^(a+1) ≤ ε ∧
      b0VC n Λ (uEps ε) < 0 := by
    have hKe : Tendsto (fun ε : ℝ => K*ε) (𝓝[>] 0) (𝓝 0) := by
      have hc : Continuous (fun ε : ℝ => K*ε) := by fun_prop
      simpa using (hc.tendsto (0:ℝ)).mono_left nhdsWithin_le_nhds
    have hVC : ∀ᶠ ε : ℝ in 𝓝[>] 0, b0VC n Λ (uEps ε)<0 := by
      filter_upwards [self_mem_nhdsWithin] with ε hε
      exact b0Vchart_neg (b0vC_neg n hΛ (uEps_neg hε))
    filter_upwards [((eventually_lt_nhds zero_lt_one).filter_mono nhdsWithin_le_nhds),
      ((eventually_lt_nhds hcap).filter_mono nhdsWithin_le_nhds),
      hKe.eventually (eventually_lt_nhds (by norm_num : (0:ℝ)<29/24)),
      bn01_rpow_le_eps hδ,bn01_rpow_le_eps (show 0<a+1 by linarith),hVC] with ε hf hc hk hd ha hv
    exact ⟨hf,hc,hk,hd,ha,hv⟩
  obtain ⟨ε₀,hε₀,hsmall₀⟩ := (mem_nhdsGT_iff_exists_Ioo_subset).mp hsmall
  refine ⟨min UG (min UM UP),1,lt_min hUG (lt_min hUM hUP),zero_lt_one,K,hK,ε₀,hε₀,?_⟩
  intro uIn V0 huInCap huIn hV hVstar Ω2 r φ hBG
  have hV0 : V0 ∈ Ioc (0:ℝ) 1 := ⟨hV,hVstar⟩
  have huInG : |uIn| ≤ UG := huInCap.trans (min_le_left _ _)
  have hInner : |uIn| ≤ min UM UP := huInCap.trans (min_le_right _ _)
  have huInM : uIn ∈ Ico (-UM) 0 := by
    have hh := hInner.trans (min_le_left _ _)
    rw [abs_of_neg huIn] at hh
    exact ⟨by linarith,huIn⟩
  have hP1 : b0K n Λ * |uIn| ^ (b0c n^2+1) < 1 := by
    have hle := Real.rpow_le_rpow (abs_nonneg uIn) (hInner.trans (min_le_right _ _)) hw.le
    rw [hpower] at hle
    have hh := mul_le_mul_of_nonneg_left hle hB.le
    have he : b0K n Λ*(1/(2*b0K n Λ)) = 1/2 := by field_simp
    rw [he] at hh
    exact hh.trans_lt (by norm_num)
  intro ε hε huLower D ΩE rE φE hdev m
  have hu : uEps ε ∈ Ico uIn 0 := ⟨huLower,uEps_neg hε.1⟩
  classical
  let E := fun V =>
    (hawkingMass Λ (D) (ΩE) (rE) (0,2*r (uEps ε,V))-1)/
      (|Λ| * |uEps ε|^2)-(-8/(a+2)+1/4)
  refine ⟨E,?_⟩
  obtain ⟨he1,heCap,heK,hpowG,hpowA,hVC⟩ := hsmall₀ hε
  rcases hBG with ⟨hSol,hMono,hExt,hRpos,_,_,hCbg,hII,hRows⟩
  have hGammaExterior := gamma uIn huInG huIn V0 hV0 Ω2 r φ hSol
    (fun p hp => (hMono p hp).2.2) (by
      intro p hp
      rcases hRows p hp with ⟨-,-,-,-,hφ,-,-,-,-,hr,-⟩
      refine ⟨(hExt p hp).1,?_,?_⟩
      · simpa only [Function.iterate_zero_apply,Nat.cast_zero,zero_mul,zero_add,Real.rpow_one]
          using hr 0 (by omega)
      · simpa only [Function.iterate_one,Nat.cast_one,one_mul] using hφ 1 (by omega) (by omega))
  have hEsub : regionExt uIn V0 ⊆ b0P n uIn V0 := by
    intro p hp
    exact ⟨hp.1,hp.2.1,(b0Vchart_neg (n := n) hp.2.1).le.trans hp.2.2.1,hp.2.2.2⟩
  have hExtDiff : UniqueDiffOn ℝ (regionExt uIn V0) := CovRootA.uniqueDiffOn_regionExt hV
  have ha1' : |uEps ε| ≤ 1 := by
    rw [← Real.rpow_one |uEps ε|,bn01_abs_rpow]
    exact Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (neg_nonpos.mpr (div_nonneg zero_le_one hε.1.le))
  have hVC1 : -1 ≤ b0VC n Λ (uEps ε) := by
    have hh := Real.rpow_le_one (abs_nonneg (uEps ε)) ha1'
      (chartExp_pos (by omega : 1 ≤ n)).le
    have hl : -1 ≤ b0VGamma n (uEps ε) := by
      change -1 ≤ -(|uEps ε|^(1/(2*(n : ℝ))))
      linarith
    have hc := B0ChainA.glue_curve_gap hΛ huIn hP1 (uEps ε) hu
    exact hl.trans ((b0Vchart_le_iff (by omega : 1 ≤ n) hu.2
      (b0vC_neg n hΛ hu.2)).mpr hc.le)
  have hpos (V : ℝ) (hV : V ∈ Icc 0 V0) :
      0 < partialV (b0P n uIn V0) r (uEps ε,V) := by
    have hp : (uEps ε,V) ∈ regionExt uIn V0 := ⟨hu.1,hu.2,hV.1,hV.2⟩
    rw [← Model2.partialV_subset hEsub hExtDiff hp
      (hSol.1.2.2.2.1.differentiableOn (by norm_num) _ (hEsub hp))]
    exact (hExt _ hp).2.trans_le (hExt _ hp).1
  have hSizes (V : ℝ) (hV : V ∈ Icc (b0VC n Λ (uEps ε)) V0) :
      |r (uEps ε,V)| ≤ CS*|uEps ε| ∧ Ω2 (uEps ε,V) ≤ CS*|uEps ε|^(b0c n ^ 2) := by
    by_cases hneg : V < 0
    · have hp := EpsChainA.negativeCone_mem_regionII (by omega : 1 ≤ n) hΛ hu ⟨hV.1,hneg⟩
      rcases hII.1 _ hp with ⟨hRlo,hRhi,-,-,-,-,-,hW,-⟩
      have hr : 0 ≤ r (uEps ε,V) := (by positivity : 0 ≤ C_I⁻¹*|uEps ε|).trans hRlo
      rw [abs_of_nonneg hr]
      exact ⟨hRhi.trans (by gcongr; exact le_max_right _ _),
        hW.trans (by gcongr; exact le_max_right _ _)⟩
    · have hp : (uEps ε,V) ∈ regionExt uIn V0 := ⟨hu.1,hu.2,le_of_not_gt hneg,hV.2⟩
      rcases hRows _ hp with ⟨-,-,-,-,-,-,-,-,-,hr,-,-,-,hW,-⟩
      have hr' : |r (uEps ε,V)| ≤ C*|uEps ε| := by
        simpa only [Function.iterate_zero_apply,Nat.cast_zero,zero_mul,zero_add,Real.rpow_one]
          using hr 0 (by omega)
      exact ⟨hr'.trans (by gcongr; exact le_max_left _ _),
        hW.trans (by gcongr; exact le_max_left _ _)⟩
  have hdata := bn04_forwardDatum_eqOn_backgroundCone hn huIn hV hu hSol.1
    (fun p hp => (hMono p hp).2.1) hpos (hSol.2.2 _ hu).1
  have hdev₂ := B0ChainC.development_congr_radialDatum hdata hdev
  obtain ⟨eIn,eOut,hIn,hOut⟩ := mass uIn huInM V0 hV0 (uEps ε) hu ε ⟨hε.1.le,he1.le⟩
    hP1 ha1' hVC1 Ω2 r φ ⟨hSol.1,hSol.2.2⟩ (fun p hp => (hMono p hp).2)
    hpos hSizes (D) (ΩE) (rE) (φE) hdev₂
  have hU : 0 < |uEps ε| := abs_pos.mpr (uEps_neg hε.1).ne
  have hbase : 0 < (4*(a+2)/|Λ|)*|uEps ε|^(-2:ℝ) :=
    mul_pos (div_pos (mul_pos (by norm_num) (by linarith : 0<a+2))
      (abs_pos.mpr hΛ.ne)) (Real.rpow_pos_of_pos hU _)
  have hcalculation : ∀ V ∈ Icc 0 V0,
      |E V| ≤ K*ε ∧
      hawkingMass Λ (D) (ΩE) (rE) (0,2*r (uEps ε,V))-1 =
        |Λ| * |uEps ε|^2*(-8/(a+2)+1/4+E V) ∧
      hawkingMass Λ (D) (ΩE) (rE) (0,2*r (uEps ε,V))<1 := by
    intro V hV
    have hp : (uEps ε,V) ∈ regionExt uIn V0 := ⟨hu.1,hu.2,hV⟩
    have hγpos : 0 < Ω2 (uEps ε,V)/partialV (b0P n uIn V0) r (uEps ε,V) := by
      have hd := Model2.partialV_subset hEsub hExtDiff hp
        (hSol.1.2.2.2.1.differentiableOn (by norm_num) _ (hEsub hp))
      rw [← hd]
      exact div_pos (hSol.1.2.2.2.2.2.1 _ (hEsub hp))
        ((hExt _ hp).2.trans_le (hExt _ hp).1)
    obtain ⟨e0,g,hrel0,he0,hrel,hg⟩ := hGammaExterior (uEps ε) hu V hV
    have hγ : Ω2 (uEps ε,V)/partialV (b0P n uIn V0) r (uEps ε,V)=
        (4*(a+2)/|Λ|)*|uEps ε|^(-2:ℝ)*(1+g) := hrel
    have hCG : 0 ≤ CG := nonneg_of_mul_nonneg_left
      ((abs_nonneg _).trans hg) (Real.rpow_pos_of_pos hU _)
    have hgM : |g| ≤ M*ε := (hg.trans (mul_le_mul_of_nonneg_left hpowG hCG)).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) hε.1.le)
    rcases hRows _ hp with ⟨-,-,-,-,-,-,hR,-⟩
    have hr : |r (uEps ε,V)-|uEps ε|/2| ≤ C*|uEps ε|^(a+2) := by
      simpa only [a,abs_of_neg hu.2,neg_div,sub_neg_eq_add] using hR
    let d := r (uEps ε,V)/|uEps ε|-1/2
    have hdM : |d| ≤ M*ε := ((bn03_relative_radius_error hU hr).trans
      (mul_le_mul_of_nonneg_left hpowA hCbg.le)).trans
      (mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_right _ _)) hε.1.le)
    have hd : r (uEps ε,V)=|uEps ε| *(1/2+d) := by
      dsimp only [d]
      field_simp
      ring
    have hh := hOut V ⟨hVC.le.trans hV.1,hV.2⟩
    have hCM : 0 ≤ CM := nonneg_of_mul_nonneg_left
      ((abs_nonneg _).trans hh.1) (Real.rpow_pos_of_pos hU _)
    have heM : |eOut V| ≤ M*ε := (hh.1.trans (mul_le_mul_of_nonneg_left hpowA hCM)).trans
      (mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_right _ _)) hε.1.le)
    have hn := bn03_mass_predecessor_normalization ha hΛ hε.1 hγpos hγ hd hh.2
    have hEn : E V=bn03NormalizedMass a Λ (ε,g,d,eOut V)-(-8/(a+2)+1/4) := by
      dsimp only [E]
      rw [hn,mul_div_cancel_left₀ _ (mul_pos (abs_pos.mpr hΛ.ne) (sq_pos_of_pos hU)).ne']
    have hb : |E V| ≤ K*ε := by
      rw [hEn]
      exact hbound ε ⟨hε.1,heCap⟩ g d (eOut V) hgM hdM heM
    have hm : hawkingMass Λ (D) (ΩE) (rE) (0,2*r (uEps ε,V))-1=
        |Λ| * |uEps ε|^2*(-8/(a+2)+1/4+E V) := by
      rw [hEn]
      convert hn using 1
      ring
    have hcoeff := bn03_coefficient_with_error ha ha1 (hb.trans heK.le)
    have hn0 : hawkingMass Λ (D) (ΩE) (rE) (0,2*r (uEps ε,V))-1<0 := by
      rw [hm]
      exact mul_neg_of_pos_of_neg (mul_pos (abs_pos.mpr hΛ.ne) (sq_pos_of_pos hU))
        (by linarith only [hcoeff])
    exact ⟨hb,hm,by linarith only [hn0]⟩
  obtain ⟨hder,hmono⟩ := bn04_coneMass_monotone hΛ hdev
  have hcone : ∀ V ∈ Icc 0 V0, (uEps ε,V) ∈ b0P n uIn V0 :=
    fun V hV => hEsub ⟨hu.1,hu.2,hV⟩
  have hrMono : MonotoneOn (fun V => r (uEps ε,V)) (Icc 0 V0) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 V0)
      (hSol.1.2.2.2.1.continuousOn.comp (by fun_prop) hcone)
      (fun V hV => (GammaCe.trace_hasDerivWithinAt hcone
        (hSol.1.2.2.2.1.differentiableOn (by norm_num) _
          (hcone V (interior_subset hV)))).mono interior_subset)
    intro V hV
    have hVV : V ∈ Icc 0 V0 := interior_subset hV
    have hp : (uEps ε,V) ∈ regionExt uIn V0 := ⟨hu.1,hu.2,hVV.1,hVV.2⟩
    have hd := Model2.partialV_subset hEsub hExtDiff hp
      (hSol.1.2.2.2.1.differentiableOn (by norm_num) _ (hEsub hp))
    rw [← hd]
    exact ((hExt _ hp).2.trans_le (hExt _ hp).1).le
  have hRange : ∀ V ∈ Icc 0 V0, 2*r (uEps ε,V) ∈ Icc 0 (2*r (uEps ε,V0)) := by
    intro V hV
    have hr0 := hRpos.2 (uEps ε,V) ⟨hu.1,hu.2,hV⟩
    have hle := hrMono hV ⟨hV0.1.le,le_rfl⟩ hV.2
    constructor <;> linarith [hr0.1,hr0.2.1,hr0.2.2]
  have hOriginal : MonotoneOn (fun V => m (2*r (uEps ε,V))) (Icc 0 V0) := by
    intro V hV W hW hVW
    exact hmono (hRange V hV) (hRange W hW)
      (mul_le_mul_of_nonneg_left (hrMono hV hW hVW) (by norm_num))
  have hgap : ∀ p ∈ initialCone (r (uEps ε,V0)),
      hawkingMass Λ D ΩE rE p < 1 := by
    intro p hp
    obtain ⟨x,v⟩ := p
    change x = 0 ∧ v ∈ Icc 0 (2*r (uEps ε,V0)) at hp
    obtain ⟨rfl,hv⟩ := hp
    exact (hmono hv ⟨by linarith [hdev.1],le_rfl⟩ hv.2).trans_lt
      (hcalculation V0 ⟨hV.le,le_rfl⟩).2.2
  exact ⟨hcalculation,hder,hmono,hgap,hOriginal,fun _ _ => hOriginal.derivWithin_nonneg⟩

end CriticalCollapse.BnChainA

namespace CriticalCollapse.BnChainB
open Set Filter Topology Function Geom B0 B0x287 B0ChainB DoubleNull Elem EpsChainA CextO
open scoped ContDiff

/-- Graph node BN-04/route-mgthm (BRANCH-NEGATIVE L.147–152).
For every background satisfying the full source bounds with the fixed
constants, the complete cone-mass argument gives the forward
restriction at the inverse image of the canonical retained width. -/
theorem bn04_route_mgthm_source
    (n : ℕ) (hn : 4 ≤ n) (Λ : ℝ) (hΛ : Λ < 0)
    (κ C C_I : ℝ) (hκ : 0 < κ) (hC : 0 < C) (hCI : 0 < C_I) :
    ∃ U Vstar : ℝ, 0 < U ∧ 0 < Vstar ∧
    ∀ uIn V0 : ℝ, |uIn| ≤ U → uIn < 0 → 0 < V0 → V0 ≤ Vstar →
    ∀ Ω2 r φ : ℝ × ℝ → ℝ,
    ∀ (_hBG :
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
            C * |p.1| ^ ((j : ℝ) * (b0c n ^ (2 : ℕ) + 1) - 1)))) )),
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
  obtain ⟨UM,VM,hUM,hVM,K,hK,eM,heM,mass⟩ :=
    BnChainA.bn03_source n hn Λ hΛ κ C C_I hκ hC hCI
  obtain ⟨UF,hUF,forward⟩ := bn04_at_canonical_cutoff_of_inputs n hn Λ hΛ
  refine ⟨min UM UF,min VM 1,lt_min hUM hUF,lt_min hVM zero_lt_one,?_⟩
  intro uIn V0 huSize huIn hV0 hVmax Ω2 r φ hBG
  have hTime := (bn01_tendsto_zero.mono_right nhdsWithin_le_nhds).eventually
    (eventually_gt_nhds huIn)
  obtain ⟨eU,heU,hEarly⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hTime
  have hFamily := mass uIn V0 (huSize.trans (min_le_left _ _)) huIn hV0
    (hVmax.trans (min_le_left _ _)) Ω2 r φ hBG
  apply forward uIn V0 (huSize.trans (min_le_right _ _)) huIn
    ⟨hV0,hVmax.trans (min_le_right _ _)⟩ κ C C_I Ω2 r φ hBG
  refine ⟨min eM eU,lt_min heM heU,K,hK,?_⟩
  intro ε hε D ΩE rE φE hdev
  obtain ⟨E,hexp,hsign,hmono,hgap,hmonoV,hderivV⟩ := hFamily ε
    ⟨hε.1,hε.2.trans_le (min_le_left _ _)⟩
    (hEarly ⟨hε.1,hε.2.trans_le (min_le_right _ _)⟩).le D ΩE rE φE hdev
  exact ⟨fun V hV => ⟨E V,hexp V hV⟩,hsign,hmono,hgap,hmonoV,hderivV⟩

/-- Graph node BN-04 (BRANCH-NEGATIVE L.147–152; COVERING L.33–43).
The classical maximal forward development for the prescribed data fills
the full finite cone. Its restriction at the D6 retained cutoff has the
same fields, with the regular centre and model-gauge data specified by
`IsDevelopment`. The result applies to every admissible fixed background. -/
theorem bn04_forward_restriction_source
    (n : ℕ) (hn : 4 ≤ n) (Λ : ℝ) (hΛ : Λ < 0)
    (κ C C_I : ℝ) (hκ : 0 < κ) (hC : 0 < C) (hCI : 0 < C_I) :
    ∃ U Vstar : ℝ, 0 < U ∧ 0 < Vstar ∧
    ∀ uIn V0 : ℝ, |uIn| ≤ U → uIn < 0 → 0 < V0 → V0 ≤ Vstar →
    ∀ Ω2 r φ : ℝ × ℝ → ℝ,
    ∀ (_hBG :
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
            C * |p.1| ^ ((j : ℝ) * (b0c n ^ (2 : ℕ) + 1) - 1)))) )),
    let κ₁ := min (1 : ℝ) (κ / (2*C)) * (4 : ℝ)^(-(b0c n^2+2))
    let Vsharp := κ₁ * V0 / 2
    ∃ εMG > 0, ∀ ε ∈ Ioo (0:ℝ) εMG,
      let R := forwardRadius r V0 ε
      let datum := forwardDatum n r φ V0 ε
      let chart := BnChainA.bnTildeV n uIn V0 Ω2 r ε
      let Vcut := invFunOn chart (Icc 0 V0) Vsharp
      let ρ₀ := r (uEps ε,Vcut)
      Vcut ∈ Ioo (0:ℝ) V0 ∧ chart Vcut = Vsharp ∧ ρ₀ ∈ Ioo (0:ℝ) R ∧
      (∃ ΩF rF φF : ℝ × ℝ → ℝ,
        IsMaximalDevelopment 2 Λ R datum (domainOfDependence R) ΩF rF φF ∧
        IsDevelopment 2 Λ ρ₀ datum (domainOfDependence ρ₀) ΩF rF φF) ∧
      ∀ (D : Set (ℝ × ℝ)) (ΩF rF φF : ℝ × ℝ → ℝ),
        IsMaximalDevelopment 2 Λ R datum D ΩF rF φF →
        D = domainOfDependence R ∧
        IsDevelopment 2 Λ ρ₀ datum (domainOfDependence ρ₀) ΩF rF φF := by
  obtain ⟨U,Vstar,hU,hVstar,hFamily⟩ :=
    bn04_route_mgthm_source n hn Λ hΛ κ C C_I hκ hC hCI
  refine ⟨U,Vstar,hU,hVstar,?_⟩
  intro uIn V0 huSize huIn hV0 hVmax Ω2 r φ hBG
  have hL : (4 : ℝ)^(-(b0c n^2+2)) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (neg_nonpos.mpr (by positivity))
  have hκ₁ : min (1 : ℝ) (κ / (2*C)) * (4 : ℝ)^(-(b0c n^2+2)) ≤ 1 :=
    calc
      _ ≤ 1 * (4 : ℝ)^(-(b0c n^2+2)) :=
        mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity)
      _ ≤ 1 := by simpa only [one_mul] using hL
  have hWidth : min (1 : ℝ) (κ / (2*C)) * (4 : ℝ)^(-(b0c n^2+2)) * V0 / 2 ≤ V0 := by
    have hProd := mul_le_mul_of_nonneg_right hκ₁ hV0.le
    linarith
  obtain ⟨εMG,hεMG,hForward⟩ := hFamily uIn V0 huSize huIn hV0 hVmax Ω2 r φ hBG
  simp only [min_eq_left hWidth] at hForward
  refine ⟨εMG,hεMG,?_⟩
  intro ε hε R datum chart Vcut ρ₀
  obtain ⟨_,ΩF,rF,φF,hMax,_,hCut,hChart,hRadius,hRestrict,hAll⟩ := hForward ε hε
  refine ⟨hCut,hChart,hRadius,⟨ΩF,rF,φF,hMax,hRestrict⟩,?_⟩
  intro D Ω' r' φ' hMax'
  obtain ⟨hDomain,hIncluded⟩ := hAll D Ω' r' φ' hMax'
  have hTriangle : CentreExt.centreTriangle 0 (2*ρ₀) ⊆ D := by
    intro p hp
    exact hIncluded ⟨⟨hp.1,hp.2.1,hp.2.2.trans (by linarith [hRadius.2])⟩,hp.2.2⟩
  have hRestriction := Rho254.isDevelopment_restrict_triangle hMax'.1
    (v := 2*ρ₀) (by linarith [hRadius.1]) (by linarith [hRadius.2]) hTriangle
    (φd := datum) (fun _ _ => rfl)
  refine ⟨hDomain,?_⟩
  simpa only [Rho254.centreTriangle_eq_domainOfDependence,
    show (2*ρ₀)/2 = ρ₀ by ring] using hRestriction

end CriticalCollapse.BnChainB
