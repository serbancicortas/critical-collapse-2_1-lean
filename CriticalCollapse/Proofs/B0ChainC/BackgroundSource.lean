module

public import CriticalCollapse.Proofs.B0ChainC.SelectedBackground
public import CriticalCollapse.Proofs.B0ChainC.SelectedInputs
public import CriticalCollapse.Proofs.B0ChainC.In41Retained
public import CriticalCollapse.Proofs.B0ChainC.ChartRelative
public import CriticalCollapse.Proofs.B0ChainC.CarrierCongr
public import CriticalCollapse.Proofs.B0ChainC.EnergyCongr
public import CriticalCollapse.Proofs.B0ChainB.SourceExports

@[expose] public section
set_option autoImplicit false
namespace CriticalCollapse.B0ChainC
open Set Filter Topology B0 B0x287 B0ChainB B0ChainA DoubleNull Elem
open scoped ContDiff

/-- Graph node B0-BG (BRANCH-ZERO L.188-195): construct a single source
background with every qualitative clause and both complete quantitative tables.
All source coefficients and cutoffs precede every cone, width and field;
SOL, IN41 and IN51 are instantiated internally on those same fields. -/
theorem b0Bg_source (n : ℕ) (hn : 4 ≤ n) (Λ : ℝ) (hΛ : Λ < 0) :
    ∃ U Vstar κ C C_I : ℝ,
      0 < U ∧ 0 < Vstar ∧ 0 < κ ∧ 0 < C ∧ 0 < C_I ∧
      ∀ uIn V0 : ℝ, |uIn| ≤ U → uIn < 0 → 0 < V0 → V0 ≤ Vstar →
      ∃ Ω2 r φ : ℝ × ℝ → ℝ,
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
            C * |p.1| ^ ((j : ℝ) * (b0c n ^ (2 : ℕ) + 1) - 1)))) := by
  obtain ⟨UI,hUI,C_I,hCI,hInterior⟩ := b0In41_retained_source n hn Λ hΛ
  obtain ⟨UE,Vstar,CH,CE,hUE,hVstar,hCH,hCE,hExterior⟩ :=
    B0ChainARecovery.b0In51_of_full_in41_convergence n hn Λ C_I hΛ hCI
  have hCEpos : 0 < CE := lt_of_lt_of_le zero_lt_one hCE
  obtain ⟨US,hUS,hSol⟩ := b0Sol_withAgreements_of_full_in41_in51 n hn Λ C_I CE hΛ hCI
  let w := b0c n^2+1
  let UP := (1/(2*b0K n Λ))^(1/w)
  have hK : 0 < b0K n Λ := b0K_pos n hΛ
  have hw : 0 < w := by dsimp [w]; positivity
  have hb : 0 < 1/(2*b0K n Λ) := by positivity
  have hUP : 0 < UP := Real.rpow_pos_of_pos hb _
  have hpow : UP^w = 1/(2*b0K n Λ) := by
    dsimp only [UP]
    simpa only [one_div] using Real.rpow_inv_rpow hb.le hw.ne'
  let κ := kappaLN n (b0c n) Λ
  have hκ : 0 < κ := by
    dsimp [κ]
    unfold kappaLN
    have hnpos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    have hΛabs : 0 < |Λ| := abs_pos.mpr hΛ.ne
    positivity
  let Uκ := min (1 / 2) ((κ / (4 * (CE * (κ / 2)))) ^ (1 / (2 - b0alpha n)))
  have hUκ : 0 < Uκ := b0Extpos_threshold_pos n κ CE hκ hCEpos
  obtain ⟨UC,hUC,VC,hVC,hConvergence⟩ := B0ChainANinth.b0_convergence_source n hn Λ CH hΛ hCH
  let Ubase := min UP (min UE US)
  have hUbase : 0 < Ubase := lt_min hUP (lt_min hUE hUS)
  refine ⟨min UI (min UC (min Uκ Ubase)),min Vstar VC,κ,CE,C_I,
    lt_min hUI (lt_min hUC (lt_min hUκ hUbase)),lt_min hVstar hVC,hκ,hCEpos,hCI,?_⟩
  intro uIn V₀ huAll huIn hV₀ hV
  have huI : |uIn| ≤ UI := huAll.trans (min_le_left _ _)
  have huC : |uIn| ≤ UC := huAll.trans ((min_le_right _ _).trans (min_le_left _ _))
  have husmall : |uIn| ≤ Uκ := huAll.trans
    ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hu : |uIn| ≤ Ubase := huAll.trans
    ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  have huInterior : uIn ∈ Ico (-UI) 0 := by
    refine ⟨?_,huIn⟩
    rw [abs_of_neg huIn] at huI
    linarith
  obtain ⟨ΩI,rI,φI,ΩV,rV,φV,hTable,hB0In31,hB0In41⟩ := hInterior uIn huInterior
  have hConv := hConvergence uIn V₀ huC huIn hV₀ (hV.trans (min_le_right _ _))
  have hVE : V₀ ≤ Vstar := hV.trans (min_le_left _ _)
  have hP1 : b0K n Λ * |uIn|^(b0c n^2+1) < 1 := by
    have hp := Real.rpow_le_rpow (abs_nonneg uIn) (hu.trans (min_le_left _ _)) hw.le
    rw [hpow] at hp
    have hm := mul_le_mul_of_nonneg_left hp hK.le
    have he : b0K n Λ * (1/(2*b0K n Λ)) = 1/2 := by field_simp
    rw [he] at hm
    exact hm.trans_lt (by norm_num)
  have huE : |uIn| ≤ UE := hu.trans ((min_le_right _ _).trans (min_le_left _ _))
  have huS : |uIn| ≤ US := hu.trans ((min_le_right _ _).trans (min_le_right _ _))
  obtain ⟨Ωb,rb,φb,he,hs,hConsumer⟩ := hSol uIn huIn huS hP1 V₀ hV₀
    ΩI rI φI ΩI rI φI ΩV rV φV hB0In31 hB0In41
  obtain ⟨B,hD,eΩ,er,eφ,ΩE,rE,φE,hsE,hzero,hrows⟩ :=
    hExterior uIn V₀ huE huIn hV₀ hVE
      ΩI rI φI ΩI rI φI ΩV rV φV hB0In31 hB0In41 hConv
  have hsB : IsDoubleNullSolution 3 Λ
      (toUV n '' B0.regionII n Λ uIn ∪ coneC0minus uIn) B.lapse B.radius B.scalar := by
    rw [← hD]
    exact B.solution
  have eo := reg41_extension_unique (by omega : 1 ≤ n) hΛ
    hsB.2.2.1.continuousOn hs.2.2.1.continuousOn
    (fun p hp => (eΩ hp).trans (he.1 hp).symm)
  have er' := reg41_extension_unique (by omega : 1 ≤ n) hΛ
    hsB.2.2.2.1.continuousOn hs.2.2.2.1.continuousOn
    (fun p hp => (er hp).trans (he.2.1 hp).symm)
  have ep := reg41_extension_unique (by omega : 1 ≤ n) hΛ
    hsB.2.2.2.2.1.continuousOn hs.2.2.2.2.1.continuousOn
    (fun p hp => (eφ hp).trans (he.2.2 hp).symm)
  have hZero : ∀ u ∈ Ico uIn 0,
      ΩE (u,0) = Ωb (u,0) ∧ rE (u,0) = rb (u,0) ∧ φE (u,0) = φb (u,0) := by
    intro u hu
    have hp : (u,0) ∈ toUV n '' B0.regionII n Λ uIn ∪ coneC0minus uIn :=
      Or.inr ⟨hu.1,hu.2,rfl⟩
    exact ⟨(hzero u hu).1.trans (eo hp),
      (hzero u hu).2.1.trans (er' hp),(hzero u hu).2.2.trans (ep hp)⟩
  have hDE : regionExt uIn V₀ = Ico uIn 0 ×ˢ Icc 0 V₀ := by
    ext p
    simp only [regionExt, mem_ofPred_eq, mem_prod, mem_Ico, mem_Icc]
    tauto
  have hsExt : IsDoubleNullSolution 3 Λ (regionExt uIn V₀) ΩE rE φE := by
    rw [hDE]
    exact hsE
  obtain ⟨Ω2,r,φ,eII,ePaper,hAgreement,hSOL⟩ := hConsumer ΩE rE φE ⟨hsE,hZero,hrows⟩

  have heE : EqOn Ω2 ΩE (regionExt uIn V₀) ∧
      EqOn r rE (regionExt uIn V₀) ∧ EqOn φ φE (regionExt uIn V₀) := by
    rw [hDE]
    exact hAgreement
  have hIN51 : (
      IsDoubleNullSolution 3 Λ (regionExt uIn V₀) Ω2 r φ ∧
      EqOn Ω2 Ω2 (coneC0minus uIn) ∧ EqOn r r (coneC0minus uIn) ∧
      EqOn φ φ (coneC0minus uIn) ∧
      ∀ p ∈ regionExt uIn V₀,
        CE⁻¹ * |Real.log (-p.1)| ≤ |φ p| ∧ |φ p| ≤ CE * |Real.log (-p.1)| ∧
        CE⁻¹ * |p.1|⁻¹ ≤ |partialU (regionExt uIn V₀) φ p| ∧
        |partialU (regionExt uIn V₀) φ p| ≤ CE * |p.1|⁻¹ ∧
        (∀ j : ℕ, 1 ≤ j → j ≤ 3 →
          |((partialV (regionExt uIn V₀))^[j] φ) p| ≤
            CE * |p.1| ^ ((j : ℝ) * (b0c n ^ (2 : ℕ) + 1))) ∧
        (∀ j : ℕ, 1 ≤ j → j ≤ 3 →
          |((partialV (regionExt uIn V₀))^[j - 1]
            (partialU (regionExt uIn V₀) (partialV (regionExt uIn V₀) φ))) p| ≤
              CE * |p.1| ^ ((j : ℝ) * (b0c n ^ (2 : ℕ) + 1) - 1)) ∧
        |r p + p.1 / 2| ≤ CE * |p.1| ^ (b0c n ^ (2 : ℕ) + 2) ∧
        |partialU (regionExt uIn V₀) r p + 1 / 2| ≤
          CE * |p.1| ^ (b0c n ^ (2 : ℕ) + 1) ∧
        |partialV (regionExt uIn V₀) r p - κ / 2 * |p.1| ^ (b0c n ^ (2 : ℕ) + 2)| ≤
          CE * (|κ / 2 * |p.1| ^ (b0c n ^ (2 : ℕ) + 2)| * |p.1| ^ (2 - b0alpha n)) ∧
        (∀ i : ℕ, i ≤ 4 → |((partialV (regionExt uIn V₀))^[i] r) p| ≤
          CE * |p.1| ^ ((i : ℝ) * (b0c n ^ (2 : ℕ) + 1) + 1)) ∧
        |partialU (regionExt uIn V₀) r p| ≤ CE ∧
        (∀ i : ℕ, 1 ≤ i → i ≤ 4 →
          |((partialV (regionExt uIn V₀))^[i - 1]
            (partialU (regionExt uIn V₀) (partialV (regionExt uIn V₀) r))) p| ≤
              CE * |p.1| ^ ((i : ℝ) * (b0c n ^ (2 : ℕ) + 1))) ∧
        CE⁻¹ * |p.1| ^ (b0c n ^ (2 : ℕ)) ≤ Ω2 p ∧ Ω2 p ≤ CE * |p.1| ^ (b0c n ^ (2 : ℕ)) ∧
        |partialU (regionExt uIn V₀) Ω2 p| ≤ CE * |p.1| ^ (b0c n ^ (2 : ℕ) - 1) ∧
        (∀ j : ℕ, 1 ≤ j → j ≤ 3 →
          |((partialV (regionExt uIn V₀))^[j] (fun q => Real.log (Ω2 q))) p| ≤
            CE * |p.1| ^ ((j : ℝ) * (b0c n ^ (2 : ℕ) + 1))) ∧
        (∀ j : ℕ, 1 ≤ j → j ≤ 3 →
          |((partialV (regionExt uIn V₀))^[j - 1]
            (partialU (regionExt uIn V₀)
              (partialV (regionExt uIn V₀) (fun q => Real.log (Ω2 q))))) p| ≤
            CE * |p.1| ^ ((j : ℝ) * (b0c n ^ (2 : ℕ) + 1) - 1))) := by
    refine ⟨GarfProv.solution_congr heE.1 heE.2.1 heE.2.2 hsExt,
      (fun _ _ => rfl),(fun _ _ => rfl),(fun _ _ => rfl),?_⟩
    apply b0In51_rows_congr heE.1 heE.2.1 heE.2.2
    simpa only [hDE,neg_div,sub_neg_eq_add,Nat.reduceAdd,κ] using hrows
  refine ⟨Ω2,r,φ,?_⟩
  exact b0Bg_selected_of_inputs n hn Λ hΛ κ CE C_I hκ hCEpos hCI huIn hV₀
    husmall hP1 hB0In41 hTable eII ePaper hSOL hIN51

end CriticalCollapse.B0ChainC
