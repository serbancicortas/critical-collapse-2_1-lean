module

public import CriticalCollapse.Proofs.BnChainB.PrescribedRadialOverlap
public import CriticalCollapse.Proofs.BnChainB.ExteriorRadialTransfer
public import CriticalCollapse.Proofs.P66ExtA.PrescribedExteriorBondi
public import CriticalCollapse.Proofs.RrChainD.SourceSeamInWholeCone

@[expose] public section
namespace CriticalCollapse.BnChainB

open Set Function B0 B0x287 B0ChainB BnChainA DoubleNull Elem Eps290 GammaCe Gcc258
  Geom LocRi191 NCData P66ExtA RrChainD Rrx294

/-- Graph node BN-05d (BRANCH-NEGATIVE L.168–171, exterior).
Apply the full exterior Bondi supplier to the same cone and centre as the
retained mixed member. For orders one through three the uniform estimates
hold on the physical exterior radial subinterval of its initial cone.
The scalar value itself is obtained in the four-region assembly. -/
theorem bn05d_exterior_on_prescribed_cone
    (n : ℕ) (hn : 4 ≤ n) {Λ eta C₀ C_I : ℝ}
    (hΛ : Λ < 0) (heta : 0 < eta) (heta1 : eta ≤ 1/(4*(n : ℝ)))
    (hC₀ : 0 < C₀) :
    ∃ U > 0,
    ∀ (a V₀ : ℝ) (Ω r φ : ℝ × ℝ → ℝ),
    a < 0 → |a| ≤ U → 0 < V₀ → V₀ ≤ min 1 (128 * (max (max (max (max C₀ (C₀*(kappaLN n (b0c n) Λ/2))) 1) (4/(kappaLN n (b0c n) Λ))) 1)^2)⁻¹ →
    ((IsDoubleNullSolution 3 Λ (b0P n a V₀) Ω r φ ∧
      (∀ k : ℕ,
        ContDiffOn ℝ k (paperLapse n Ω) (b0D a) ∧
        ContDiffOn ℝ k (fun p => r (toUV n p)) (b0D a) ∧
        ContDiffOn ℝ k (fun p => φ (toUV n p)) (b0D a)) ∧
      ∀ u ∈ Ico a 0,
        r (u, b0VGamma n u) = 0 ∧
        hawkingMass Λ (b0P n a V₀) Ω r (u, b0VGamma n u) = 0 ∧
        φ (u, b0VGamma n u) = -b0c n * Real.log (-u) ∧
        partialV (b0P n a V₀) r (u, b0VGamma n u) /
          (2 * (n : ℝ) * |b0VGamma n u| ^ (2 * (n : ℝ) - 1)) = 1 / 2) ∧
    (∀ p ∈ b0D a,
      partialV (b0D a) (fun p => r (toUV n p)) p = 1 / 2 + (|Λ| / 2) *
        ∫ u' in p.1..p.2, paperLapse n Ω (u',p.2) * r (toUV n (u',p.2)) ∧
      1 / 2 ≤ partialV (b0D a) (fun p => r (toUV n p)) p ∧
      (p.2 - p.1) / 2 ≤ r (toUV n p)) ∧
    (∀ p ∈ regionExt a V₀,
      (kappaLN n (b0c n) Λ) / 4 * |p.1| ^ (b0c n ^ (2 : ℕ) + 2) ≤ partialV (regionExt a V₀) r p ∧
      0 < (kappaLN n (b0c n) Λ) / 4 * |p.1| ^ (b0c n ^ (2 : ℕ) + 2)) ∧
    ((∀ p ∈ b0P n a V₀ \ B0x287.gammaP n a, 0 < r p) ∧
      ∀ p ∈ regionExt a V₀,
        r (p.1,0) ≤ r p ∧ |p.1| / 2 ≤ r (p.1,0) ∧ 0 < |p.1| / 2) ∧
    (∀ Vflat ∈ Ioc 0 V₀,
      let rIn := gaugeF a r Vflat / 2
      let rBg := gaugeF a r V₀ / 2
      (∀ ρ ∈ Icc 0 rIn, initialScalar n a V₀ r φ ρ =
        φ (a,Function.invFunOn (gaugeF a r) (Icc (b0VGamma n a) V₀) (2 * ρ))) ∧
      ContDiffOn ℝ 3 (initialScalar n a V₀ r φ) (Icc 0 rIn) ∧
      ContDiffOn ℝ 3 (initialScalar n a V₀ r φ) (Icc 0 rBg) ∧
      (Vflat < V₀ → rIn < rBg) ∧
      derivWithin (initialScalar n a V₀ r φ) (Icc 0 rIn) 0 = b0c n / |a|) ∧
    (0 < C_I ∧ 0 < C₀ ∧ (let D := toUV n '' B0.regionII n Λ a
      let uC := fun V => uCurve (b0c n) Λ (b0vOfV n V)
      let dVa := fun p : ℝ × ℝ =>
        (n : ℝ) * |p.2| ^ (2 * n - 1) + (n : ℝ) * (4 : ℝ) ^ (-2 * b0c n ^ (2 : ℕ) - 1 / 2) *
          (|Λ| / (b0c n ^ (2 : ℕ) + 2)) * |p.2| ^ (2 * (n : ℝ) - 1 - 2 * (n : ℝ) * b0c n ^ (2 : ℕ)) *
            |p.1| ^ (b0c n ^ (2 : ℕ) + 2)
      let dU := partialU D
      let dV := partialV D
      let gammaQ := fun p => Ω p / dV r p
      let logQ := fun p => Real.log (Ω p)
      (∀ p ∈ D,
        -- `C0 estimates II`
        C_I⁻¹ * |p.1| ≤ r p ∧ r p ≤ C_I * |p.1| ∧
        C_I⁻¹ * (|p.1| ^ 2 + |p.2| ^ (2 * (n : ℝ) - 1) * |p.1| ^ (-(b0c n) ^ (2 : ℕ)))⁻¹ ≤ gammaQ p ∧
        gammaQ p ≤ C_I * (|p.1| ^ 2 + |p.2| ^ (2 * (n : ℝ) - 1) * |p.1| ^ (-(b0c n) ^ (2 : ℕ)))⁻¹ ∧
        C_I⁻¹ * (|p.1| ^ ((b0c n) ^ (2 : ℕ) + 2) + |p.2| ^ (2 * (n : ℝ) - 1)) ≤ dV r p ∧
        dV r p ≤ C_I * (|p.1| ^ ((b0c n) ^ (2 : ℕ) + 2) + |p.2| ^ (2 * (n : ℝ) - 1)) ∧
        C_I⁻¹ * |p.1| ^ ((b0c n) ^ (2 : ℕ)) ≤ Ω p ∧ Ω p ≤ C_I * |p.1| ^ ((b0c n) ^ (2 : ℕ)) ∧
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
      (let RI := B0.regionI n Λ a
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
         let E := regionIIRect n (b0c n) Λ a p.1 p.2
         (∫ W in b0VC n Λ p.1..p.2, (partialV E psi (p.1,W))^2)+
           (∫ u' in p.1..uC p.2, ∫ W in b0VC n Λ u'..p.2,
             |u'|⁻¹*(partialV E psi (u',W))^2) ≤
               |p.1|^(2+(4*(n : ℝ)-1)/(8*(n : ℝ)^2))) ∧
       ∀ u ∈ Ico a 0, approx (u,Elem.b0vC n Λ u) = phiC u)) ∧
    (∀ p ∈ regionExt a V₀,
        C₀⁻¹ * |Real.log (-p.1)| ≤ |φ p| ∧ |φ p| ≤ C₀ * |Real.log (-p.1)| ∧
        C₀⁻¹ * |p.1|⁻¹ ≤ |partialU (regionExt a V₀) φ p| ∧
        |partialU (regionExt a V₀) φ p| ≤ C₀ * |p.1|⁻¹ ∧
        (∀ j : ℕ, 1 ≤ j → j ≤ 3 →
          |((partialV (regionExt a V₀))^[j] φ) p| ≤
            C₀ * |p.1| ^ ((j : ℝ) * (b0c n ^ (2 : ℕ) + 1))) ∧
        (∀ j : ℕ, 1 ≤ j → j ≤ 3 →
          |((partialV (regionExt a V₀))^[j - 1]
            (partialU (regionExt a V₀) (partialV (regionExt a V₀) φ))) p| ≤
              C₀ * |p.1| ^ ((j : ℝ) * (b0c n ^ (2 : ℕ) + 1) - 1)) ∧
        |r p + p.1 / 2| ≤ C₀ * |p.1| ^ (b0c n ^ (2 : ℕ) + 2) ∧
        |partialU (regionExt a V₀) r p + 1 / 2| ≤
          C₀ * |p.1| ^ (b0c n ^ (2 : ℕ) + 1) ∧
        |partialV (regionExt a V₀) r p - (kappaLN n (b0c n) Λ) / 2 * |p.1| ^ (b0c n ^ (2 : ℕ) + 2)| ≤
          C₀ * (|(kappaLN n (b0c n) Λ) / 2 * |p.1| ^ (b0c n ^ (2 : ℕ) + 2)| * |p.1| ^ (2 - b0alpha n)) ∧
        (∀ i : ℕ, i ≤ 4 → |((partialV (regionExt a V₀))^[i] r) p| ≤
          C₀ * |p.1| ^ ((i : ℝ) * (b0c n ^ (2 : ℕ) + 1) + 1)) ∧
        |partialU (regionExt a V₀) r p| ≤ C₀ ∧
        (∀ i : ℕ, 1 ≤ i → i ≤ 4 →
          |((partialV (regionExt a V₀))^[i - 1]
            (partialU (regionExt a V₀) (partialV (regionExt a V₀) r))) p| ≤
              C₀ * |p.1| ^ ((i : ℝ) * (b0c n ^ (2 : ℕ) + 1))) ∧
        C₀⁻¹ * |p.1| ^ (b0c n ^ (2 : ℕ)) ≤ Ω p ∧ Ω p ≤ C₀ * |p.1| ^ (b0c n ^ (2 : ℕ)) ∧
        |partialU (regionExt a V₀) Ω p| ≤ C₀ * |p.1| ^ (b0c n ^ (2 : ℕ) - 1) ∧
        (∀ j : ℕ, 1 ≤ j → j ≤ 3 →
          |((partialV (regionExt a V₀))^[j] (fun p => Real.log (Ω p))) p| ≤
            C₀ * |p.1| ^ ((j : ℝ) * (b0c n ^ (2 : ℕ) + 1))) ∧
        (∀ j : ℕ, 1 ≤ j → j ≤ 3 →
          |((partialV (regionExt a V₀))^[j - 1]
            (partialU (regionExt a V₀)
              (partialV (regionExt a V₀) (fun p => Real.log (Ω p))))) p| ≤
            C₀ * |p.1| ^ ((j : ℝ) * (b0c n ^ (2 : ℕ) + 1) - 1))))) →
    ∃ δ > 0, ∃ M > 0, ∀ eps ∈ Ioo 0 δ,
    let t := uEps eps
    let L := b0VGamma n t
    let A := phiCenterLog (cEps (b0c n) eps)
    ∀ vStar < 0, t ≤ vStar → ∀ cut ∈ Ioc 0 V₀,
    let H := bnc01CommonCoordinate n vStar
    let X := H cut
    let D := kM a t X
    ∀ Ωε rε φε : ℝ × ℝ → ℝ,
    IsDoubleNullSolution 3 Λ D Ωε rε φε →
    (∀ p ∈ D, p ∉ centerLine → 0 < rε p) →
    (∀ p ∈ D ∩ centerLine,
      rε p = 0 ∧ partialV D rε p = 1/2 ∧ Ωε p = 1 ∧ φε p = A p.1) →
    (∀ s ∈ Icc t X, 0 < partialV D rε (t,s)) →
    (∀ s ∈ Icc a X, 0 < partialV D rε (a,s)) →
    (∀ V ∈ Icc L cut, rε (t,H V) = r (t,V) ∧ φε (t,H V) = (1-eps)*φ (t,V)) →
    Icc (rε (a,H 0)) (rε (a,X)) ⊆ Icc (rε (a,a)) (rε (a,X)) ∧
    ∀ j ∈ Icc (1 : ℕ) 3, ∀ ρ ∈ Icc (rε (a,H 0)) (rε (a,X)),
      |iteratedDerivWithin j (coneDatum a a X rε φε)
        (Icc (rε (a,a)) (rε (a,X))) ρ| ≤ M := by
  obtain ⟨U,C,K_B,hU,hC,hKB,hNative⟩ :=
    exteriorRegionEpsilonProposition_bondiC3_prescribedFamily
      (C_I := C_I) n hn hΛ heta heta1 hC₀
  obtain ⟨US,hUS,e,he,_,hSeam⟩ := strip2G_sourceSeamBetween n hn hΛ
  refine ⟨min U US,lt_min hU hUS,?_⟩
  intro a V₀ Ω r φ ha haU hV₀ hV₀small hStanding
  obtain ⟨δ,hδ,hMember⟩ := hNative a V₀ Ω r φ ha
    (haU.trans (min_le_left _ _)) hV₀ hV₀small hStanding
  let M := 1 + max (K_B/|a|^1) (max (K_B/|a|^2) (K_B/|a|^3))
  have hM : 0 < M := by
    have h : 0 < K_B/|a|^1 := div_pos hKB (pow_pos (abs_pos.mpr ha.ne) _)
    exact add_pos one_pos (h.trans_le (le_max_left _ _))
  refine ⟨min δ e,lt_min hδ he,M,hM,?_⟩
  intro eps heps t L A vStar hStar htStar cut hCut H X D Ωε rε φε
    hSol hPos hCentre hSlope hInitial hTrace
  have hε : eps ∈ Ioo 0 δ := ⟨heps.1,heps.2.trans_le (min_le_left _ _)⟩
  let S := epsilonVSeam n (b0c n) Λ eps
  let F := tildeV eps (b0c n^2) |t| (fun z => Ω (t,z)/partialV (b0P n a V₀) r (t,z))
  let Fi := invFunOn F (Icc S V₀)
  let W := F V₀
  obtain ⟨K,J,O,G,XL,d,_,_,hKc,hK,hOut,_,_,_,_,_,haT,_,hS,_,hW,hF,_,_,
    hDom,_,_,_,_,_,_,_,_,_,Ωw,rw,φw,_,hrw,hφw,_,hSolW,hSize,hBondi⟩ := hMember eps hε
  obtain ⟨hts,hsb,hb,_,_⟩ := hSeam a ha (haU.trans (min_le_right _ _)) eps heps.1
    (heps.2.le.trans (min_le_right _ _)) haT
  have hn₁ : 1 ≤ n := by omega
  have hMatch := bn05_prescribed_radial_overlap (R := fun V => r (t,V))
    (Φ := fun V => (1-eps)*φ (t,V)) hn₁ hΛ haT (hts.trans hsb) hb hStar htStar
    hCut hK hKc d (fun V hV => ⟨(hOut V hV).1,(hOut V hV).2.2⟩)
    hSol hPos hCentre hSlope hTrace
  have hF0 : F 0 = 0 := intervalIntegral.integral_same
  obtain ⟨hFpos,hFi0,_⟩ := exteriorPositiveChart_of_full_chart hS.le hV₀ hF hF0 rfl
  have hTc : 0 < F cut := hF0 ▸ hFpos.strictMonoOn ⟨le_rfl,hV₀.le⟩
    ⟨hCut.1.le,hCut.2⟩ hCut.1
  have hTcW : F cut ≤ W := (hFpos.mapsTo ⟨hCut.1.le,hCut.2⟩).2
  have hFiCut := hFpos.leftInvOn (show cut ∈ Icc 0 V₀ from ⟨hCut.1.le,hCut.2⟩)
  have hFi (w : ℝ) (hw : w ∈ Icc 0 (F cut)) : Fi w ∈ Icc 0 cut := by
    have hw' : w ∈ Icc 0 W := ⟨hw.1,hw.2.trans hTcW⟩
    exact ⟨(hFpos.mapsTo_inv hw').1,
      hFiCut ▸ hFpos.symm.strictMonoOn.monotoneOn hw' ⟨hTc.le,hTcW⟩ hw.2⟩
  have hm : StrictMono H := (bnc01_common_smooth hn₁ hStar).2.1
  have hHL : H L = t := bnc01_common_centre hn₁ hStar htStar
  have hL : L < 0 := b0Vchart_neg (uEps_neg heps.1)
  have hTX : t < X := hHL ▸ hm (hL.trans hCut.1)
  let χ := H ∘ Fi
  have hχ : MapsTo χ (Icc 0 (F cut)) (Icc a X) := by
    intro w hw
    refine ⟨haT.le.trans ?_,hm.monotone (hFi w hw).2⟩
    change t ≤ H (Fi w)
    rw [← hHL]
    exact hm.monotone (hL.le.trans (hFi w hw).1)
  have hQ (w : ℝ) (hw : w ∈ Icc 0 W) : (a,w) ∈ exteriorRectangle a t W :=
    ⟨⟨le_rfl,haT.le⟩,hw⟩
  have hFields (w : ℝ) (hw : w ∈ Icc 0 (F cut)) :
      rw (a,w) = rε (a,χ w) ∧ φw (a,w) = φε (a,χ w) := by
    have hV := hFi w hw
    have hKV := hK.mapsTo (show Fi w ∈ Icc L V₀ from
      ⟨hL.le.trans hV.1,hV.2.trans hCut.2⟩)
    have hMember : (a,K (Fi w)) ∈ d.domain := by
      rw [hDom]
      exact ⟨le_rfl,haT.le,haT.le.trans hKV.1,hKV.2⟩
    obtain ⟨hr, hp⟩ := hMatch a ⟨le_rfl,haT.le⟩ (Fi w)
      ⟨hL.le.trans hV.1,hV.2⟩ hMember
    exact ⟨(hrw (hQ w ⟨hw.1,hw.2.trans hTcW⟩)).trans hr.symm,
      (hφw (hQ w ⟨hw.1,hw.2.trans hTcW⟩)).trans hp.symm⟩
  have hSlopeW (w : ℝ) (hw : w ∈ Icc 0 W) :
      0 < partialV (exteriorRectangle a t W) rw (a,w) :=
    (mul_pos (inv_pos.mpr hC) (Real.rpow_pos_of_pos (abs_pos.mpr ha.ne) _)).trans_le
      (hSize (a,w) (hQ w hw)).2.2.1
  obtain ⟨hSub,hRad,hJet⟩ := bn05d_transfer_exterior_scalar_jets haT hTX hTc hTcW
    hSolW hSol hSlopeW hInitial hχ (congrArg H hFi0) (congrArg H hFiCut) hFields
  refine ⟨hRad,?_⟩
  intro j hj ρ hρ
  have hCont : ContinuousOn (fun w => rw (a,w)) (Icc 0 W) :=
    hSolW.2.2.2.1.continuousOn.comp (continuousOn_const.prodMk continuousOn_id) hQ
  obtain ⟨w,hw,hwρ⟩ := intermediate_value_Icc hW.le hCont (hSub hρ)
  rw [← hJet j hj.2 ρ hρ, ← hwρ]
  have hBound := (hBondi a ⟨le_rfl,haT.le⟩).2.2.2.2 w hw
  have hRow := hBound.2.2.2.2.2.1 j hj
  refine hRow.trans ?_
  obtain ⟨hj₁,hj₃⟩ := hj
  interval_cases j
  · exact (le_max_left _ _).trans (le_add_of_nonneg_left zero_le_one)
  · exact ((le_max_left _ _).trans (le_max_right _ _)).trans (le_add_of_nonneg_left zero_le_one)
  · exact ((le_max_right _ _).trans (le_max_right _ _)).trans (le_add_of_nonneg_left zero_le_one)

end CriticalCollapse.BnChainB
