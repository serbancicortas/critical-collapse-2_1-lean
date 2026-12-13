module

public import CriticalCollapse.Proofs.BnChainB.StandingZeroth
public import CriticalCollapse.Proofs.BnChainB.ActualPolygon

@[expose] public section
namespace CriticalCollapse.BnChainB

open Set Function B0 B0x287 B0ChainB BnChainA DoubleNull Elem Eps290 GammaCe Gcc258
  Geom LocRi191 NCData P51x289 RrChainC RrChainD Rrx294

/-- Graph node BNCD-U1 (BNCD-CLOSE §3.4). Integrate the mixed field
equations on the same standing D6 family for which BNCD-R and
BNCD-Z hold. The centre lapse derivatives vanish at both endpoints. -/
theorem bncdU1_on_standing_development
    (n : ℕ) (hn : 4 ≤ n) (Λ : ℝ) (hΛ : Λ < 0) (eta : ℝ)
    (heta : 0 < eta) (heta1 : eta ≤ 1/(4*(n : ℝ)))
    (C C_I C_H : ℝ) (hC : 0 < C) (hCI : 0 < C_I) (hCH : 1 ≤ C_H) :
    ∃ U > 0, ∃ Vstar > 0,
    ∀ uIn ∈ Ioo (-U) 0, ∀ V0 ∈ Ioc (0 : ℝ) Vstar,
    ∀ Ω2 r φ : ℝ × ℝ → ℝ,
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
      (kappaLN n (b0c n) Λ) / 4 * |p.1| ^ (b0c n ^ (2 : ℕ) + 2) ≤ partialV (regionExt uIn V0) r p ∧
      0 < (kappaLN n (b0c n) Λ) / 4 * |p.1| ^ (b0c n ^ (2 : ℕ) + 2)) ∧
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
        |partialV (regionExt uIn V0) r p - (kappaLN n (b0c n) Λ) / 2 * |p.1| ^ (b0c n ^ (2 : ℕ) + 2)| ≤
          C * (|(kappaLN n (b0c n) Λ) / 2 * |p.1| ^ (b0c n ^ (2 : ℕ) + 2)| * |p.1| ^ (2 - b0alpha n)) ∧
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
    ∀ (B : ExteriorBackground 3 n Λ (kappaLN n (b0c n) Λ) C_H uIn)
      (F : ExteriorAuxiliaryFamily B V0),
    localCkLimit 3 uIn V0 F.lapse Ω2 →
    localCkLimit 4 uIn V0 F.radius r →
    localCkLimit 3 uIn V0 F.scalar φ →
    ∃ δ > 0,
    ∀ E : Set ℝ, IsCompact E → E.Nonempty → E ⊆ Ioo 0 δ →
    ∃ εa, IsLeast E εa ∧ ∃ vStar ∈ Ioo (uEps εa) 0,
    let H := bnc01CommonCoordinate n vStar
    let W := min (min 1 ((kappaLN n (b0c n) Λ)/(2*C))*(4 : ℝ)^(-(b0c n^2+2))*V0/2) V0
    let cut := fun ε => Function.invFunOn (bnTildeV n uIn V0 Ω2 r ε) (Icc 0 V0) W
    let X := H ∘ cut
    let D := fun ε => kM uIn (uEps ε) (X ε)
    ∃ Ωε rε φε : ℝ → ℝ × ℝ → ℝ,
    (∀ ε ∈ E,
      IsDoubleNullSolution 3 Λ (D ε) (Ωε ε) (rε ε) (φε ε) ∧
      (∀ u ∈ Icc uIn (uEps ε), rε ε (u,u) = 0 ∧ Ωε ε (u,u) = 1 ∧
        partialV (D ε) (rε ε) (u,u) = 1/2 ∧
        hawkingMass Λ (D ε) (Ωε ε) (rε ε) (u,u) = 0 ∧
        φε ε (u,u) = (1-ε)*phiCenterLog (b0c n) u) ∧
      (∀ x ∈ Icc (b0VGamma n (uEps ε)) (cut ε),
        rε ε (uEps ε,H x) = r (uEps ε,x) ∧ φε ε (uEps ε,H x) = (1-ε)*φ (uEps ε,x))) ∧
    ∃ A > 0, ∀ ε ∈ E,
      (∀ p ∈ D ε, |partialU (D ε) (rε ε) p| + |partialU (D ε) (φε ε) p| +
        |partialU (D ε) (fun q => Real.log (Ωε ε q)) p| ≤ A) ∧
      (∀ u : ℝ, (u,u) ∈ D ε →
        partialU (D ε) (fun q => Real.log (Ωε ε q)) (u,u) = 0 ∧
        partialV (D ε) (fun q => Real.log (Ωε ε q)) (u,u) = 0) := by
  obtain ⟨U,hU,Vstar,hVstar,hZ⟩ :=
    bncdZ_on_standing_development n hn Λ hΛ eta heta heta1 C C_I C_H hC hCI hCH
  let U' := min U (1/2)
  refine ⟨U',lt_min hU (by norm_num),Vstar,hVstar,?_⟩
  intro uIn hu V0 hV0 Ω2 r φ hBG B F hΩ hR hφ
  have hu' : uIn ∈ Ioo (-U) 0 := ⟨(neg_le_neg (min_le_left _ _)).trans_lt hu.1,hu.2⟩
  have hu1 : -1 < uIn := by
    have h := (neg_le_neg (min_le_right U (1/2))).trans_lt hu.1
    linarith
  have hCap : 0 < eps1 uIn := by
    unfold eps1
    have hAbs : |uIn| < 1 := by rw [abs_of_neg hu.2]; linarith
    exact one_div_pos.mpr (Real.logb_pos (by norm_num)
      ((lt_div_iff₀ (abs_pos.mpr hu.2.ne)).mpr (by simpa using hAbs)))
  obtain ⟨δ,hδ,hFamily⟩ := hZ uIn hu' V0 hV0 Ω2 r φ hBG B F hΩ hR hφ
  refine ⟨min δ (eps1 uIn),lt_min hδ hCap,?_⟩
  intro E hE hNonempty hRange
  have hE' : E ⊆ Ioo 0 δ := fun e he =>
    ⟨(hRange he).1,(hRange he).2.trans_le (min_le_left _ _)⟩
  obtain ⟨εa,hLeast,vStar,hStar,Ωε,rε,φε,hMember,hCut,⟨m,hm,hRadius⟩,M,hM,hBounds⟩ :=
    hFamily E hE hNonempty hE'
  refine ⟨εa,hLeast,vStar,hStar,?_⟩
  intro H W cut X D
  refine ⟨Ωε,rε,φε,hMember,?_⟩
  let L := max 0 (H V0-uIn)
  have hL : 0 ≤ L := le_max_left _ _
  obtain ⟨A,hA,hBound⟩ := bncdU1_of_bounds Λ m M L hm hM hL
  refine ⟨A,hA,?_⟩
  intro ε he
  obtain ⟨hSol,hCentre,_⟩ := hMember ε he
  have hNeg : uEps ε < 0 := uEps_neg (hRange he).1
  have hTime : uIn < uEps ε := ((bn01_between_iff hu.2 hu1 (hRange he).1).mpr
    ((hRange he).2.trans_le (min_le_right _ _))).1
  have hEarly : uEps ε ≤ vStar :=
    (bn01_strictAntiOn.antitoneOn (hRange hLeast.1).1 (hRange he).1 (hLeast.2 he)).trans hStar.1.le
  have hn₁ : 1 ≤ n := by omega
  have hMono := (bnc01_common_smooth hn₁ hStar.2).2.1
  have hTop : uEps ε < X ε := by
    change uEps ε < H (cut ε)
    rw [← (show H (b0VGamma n (uEps ε)) = uEps ε from
      bnc01_common_centre hn₁ hStar.2 hEarly)]
    exact hMono ((b0Vchart_neg hNeg).trans (hCut ε he).1)
  have hGeom := bncdU1_polygon_geometry hTime hTop
  have hRegCentre := bncdU1_polygon_centre hTime hTop hSol
    (fun u hu => (hCentre u ⟨hu.1,hu.2.1⟩).1)
    (fun u hu => (hCentre u ⟨hu.1,hu.2.1⟩).2.2.2.1)
    (fun p hp => (hBounds ε he p hp).2.2.1)
  have hLapse (u : ℝ) (hu : (u,u) ∈ D ε) : Ωε ε (u,u) = 1 :=
    (hCentre u ⟨hu.1,hu.2.1⟩).2.1
  have hRays (p : ℝ × ℝ) (hp : p ∈ D ε) :
      p.1 < X ε ∧ p.2 ≤ X ε ∧ X ε-p.1 ≤ L ∧
      ∀ s ∈ Icc p.1 (X ε), (p.1,s) ∈ D ε := by
    obtain ⟨hl,hr,hLen,hRay⟩ := hGeom.2.2 p hp
    refine ⟨hl,hr,hLen.trans ((sub_le_sub_right (hMono.monotone (hCut ε he).2) _).trans
      (le_max_right _ _)),hRay⟩
  exact ⟨hBound (X ε) _ _ _ _ hSol hGeom.1 hRegCentre hLapse hRays (hRadius ε he) (hBounds ε he),
    fun u hu => bncdU1_centre_lapse_zero hSol hRegCentre hLapse hu (hGeom.1 hu)⟩

end CriticalCollapse.BnChainB
