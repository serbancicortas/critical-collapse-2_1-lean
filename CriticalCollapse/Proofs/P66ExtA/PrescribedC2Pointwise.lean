module

public import CriticalCollapse.Proofs.P66ExtA.PrescribedExteriorBootstrap

@[expose] public section

namespace CriticalCollapse.P66ExtA

open Set B0 B0x287 B0ChainB DoubleNull Elem Eps290 GammaCe Gcc258 Geom LocRi191 NCData Rrx294 RrChainA BnChainA C3xCont212
open scoped ContDiff

set_option autoImplicit false

/-- Proposition 6.6, TeX L.2795–2814. Apply the generalized bootstrap
at the full natural width on each standing B0 background. The geometric
chart and the outgoing estimates are constructed from that background.
The complete STRIP2-G and P66-B conclusions give the incoming rows. -/
private theorem exterior_bootstrap_pointwise_from_standing_rows
    (n : ℕ) (hn : 4 ≤ n) {Λ κ C₀ C_I CG CB δ₁ δ₂ q : ℝ}
    (hQ : q = b0c n ^ (2 : ℕ)) (hΛ : Λ < 0) (hκ : 0 < κ) (hC₀ : 0 < C₀) (hCG : 1 ≤ CG) (hCB : 0 ≤ CB)
    (hδ₁ : 0 < δ₁) (hδ₁₂ : δ₁ < δ₂) (hδ₂ : δ₂ < q+1) :
    let CE : ℝ := max (max C₀ (C₀*(κ/2))) 1
    let A : ℝ := max (max CE (4/κ)) 1
    let κJ : ℝ := 128*A^2
    ∃ U C CH CP : ℝ, 0 < U ∧ U ≤ 1 ∧ 0 < C ∧ 1 ≤ CH ∧ 0 < CP ∧
    ∀ (a V₀ ε₀ : ℝ) (Ω r φ : ℝ × ℝ → ℝ)
      (Ωs rs φs : ℝ → ℝ × ℝ → ℝ),
    let Dbg := b0P n a V₀
    let b := fun ε => Elem.uEps ε
    let oldLo := fun ε => b0Vchart n (vCurveEps (Elem.b0c n) Λ ε (b ε))
    let F := fun (ε v : ℝ) => ∫ t in (0 : ℝ)..v,
      (2*|b ε|^q/Gt36.bondiGamma Dbg Ω r (b ε,t))^(ε*(2-ε))
    let W := fun (ε : ℝ) => F ε V₀
    let lo := fun ε => F ε (oldLo ε)
    let V := fun ε => Function.invFunOn (F ε) (Icc (oldLo ε) V₀)
    let X := fun ε w => (r (b ε,V ε w),
      -ε*q*(2-ε)*Real.log |b ε|+Real.log (Ω (b ε,V ε w)), (1-ε)*φ (b ε,V ε w))
    let XB := fun ε u => (rs ε (u,0),Real.log (Ωs ε (u,0)),φs ε (u,0))
    let XL := X
    let Rect := fun ε => exteriorRectangle a (b ε) (W ε)
    let Dev := fun ε => BackwardDevelopment 2 Λ (Rect ε) (dataR a (b ε) 0 (W ε)) ∅ (fun _ => 0)
      (fun p => Real.exp (rectangleDatum (b ε) (XB ε) (XL ε) p).2.1)
      (fun p => (rectangleDatum (b ε) (XB ε) (XL ε) p).1)
      (fun p => (rectangleDatum (b ε) (XB ε) (XL ε) p).2.2)
    a < 0 → |a| ≤ U → 0 < V₀ → V₀ ≤ κJ⁻¹ → 0 < ε₀ →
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
      κ / 4 * |p.1| ^ (b0c n ^ (2 : ℕ) + 2) ≤ partialV (regionExt a V₀) r p ∧
      0 < κ / 4 * |p.1| ^ (b0c n ^ (2 : ℕ) + 2)) ∧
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
        |partialV (regionExt a V₀) r p - κ / 2 * |p.1| ^ (b0c n ^ (2 : ℕ) + 2)| ≤
          C₀ * (|κ / 2 * |p.1| ^ (b0c n ^ (2 : ℕ) + 2)| * |p.1| ^ (2 - b0alpha n)) ∧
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
    (∀ ε ∈ Ioo 0 ε₀, ∀ p ∈ Icc a (b ε) ×ˢ Icc (lo ε) 0, 0 < rs ε p) →
    (∀ ε ∈ Ioo 0 ε₀, ∀ w ∈ Icc (lo ε) 0,
      (rs ε (b ε,w),Real.log (Ωs ε (b ε,w)),φs ε (b ε,w)) = X ε w) →
    ∀ (_hStrip2G : ∀ ε ∈ Ioo 0 ε₀,
      let D := Icc a (b ε) ×ˢ Icc (lo ε) 0
      IsDoubleNullSolution 3 Λ D (Ωs ε) (rs ε) (φs ε) ∧
      (∀ p ∈ D,
        let U := |p.1|
        let w := |p.2|
        let H := U^(q+2)+w^(2*(n : ℝ)-1)
        CG⁻¹*H ≤ partialV D (rs ε) p ∧ partialV D (rs ε) p ≤ CG*H ∧
        CG⁻¹*(U^q/H) ≤ Gt36.bondiGamma D (Ωs ε) (rs ε) p ∧
        Gt36.bondiGamma D (Ωs ε) (rs ε) p ≤ CG*(U^q/H) ∧
        CG⁻¹*U^q ≤ (Ωs ε) p ∧ (Ωs ε) p ≤ CG*U^q ∧
        |partialV D (φs ε) p| ≤ CG*(U^(q+1)+w^((n : ℝ)-1)*U^(-1/2 : ℝ)) ∧
        |partialV D (fun p => Real.log ((Ωs ε) p)) p| ≤
          CG*(U^(q+1)+w^((n : ℝ)-1-(n : ℝ)/(q+2))) ∧
        |((partialV D)^[2] (rs ε)) p| ≤
          CG*(U^(2*q+3)+U^(q+2)*w^((n : ℝ)-1-(n : ℝ)/(q+2))+w^(2*(n : ℝ)-2)) ∧
        |((partialV D)^[2] (φs ε)) p| ≤ CG*(U^(2*q+2)+w^((n : ℝ)-2)*U^(-1/2 : ℝ)) ∧
        |((partialV D)^[2] (fun p => Real.log ((Ωs ε) p))) p| ≤
          CG*(U^(2*q+2)+w^((n : ℝ)-2-(n : ℝ)/(q+2))) ∧
        |((partialV D)^[3] (rs ε)) p| ≤
          CG*(U^(3*q+4)+U^(q+2)*w^((n : ℝ)-2-(n : ℝ)/(q+2))+w^(2*(n : ℝ)-3)) ∧
        |((partialV D)^[3] (φs ε)) p| ≤
          CG*(U^(3*q+3)+w^((n : ℝ)-3)*U^(-1/2 : ℝ)+
            w^((n : ℝ)-2-(n : ℝ)/(q+2))*U^(q+1))) ∧
      ContDiffOn ℝ 3 (φs ε) D ∧ ContDiffOn ℝ 3 (fun p => Real.log (Ωs ε p)) D ∧
      ContDiffOn ℝ 4 (rs ε) D ∧
      (∀ p ∈ D,
        |partialV D (fun p => Real.log (Ωs ε p)) p| ≤
          CG*(|p.1|^(q+1)+|p.2|^((n : ℝ)-1-(n : ℝ)/(q+2))) ∧
        |((partialV D)^[2] (fun p => Real.log (Ωs ε p))) p| ≤
          CG*(|p.1|^(2*q+2)+|p.2|^((n : ℝ)-2-(n : ℝ)/(q+2)))) ∧
      (∀ p ∈ D, |partialU D (φs ε) p| ≤ CG*|p.1|^(-1 : ℝ)))
    (_hP66B : ∀ ε ∈ Ioo 0 ε₀,
      ∀ u ∈ Icc a (b ε),
      let D := Icc a (b ε) ×ˢ Icc (lo ε) 0
      |partialU D (φs ε) (u,0)| ≤ CB*|u|^(-1 : ℝ) ∧
      |(rs ε) (u,0)+u/2| ≤ CB*|u|^(q+2) ∧
      |partialU D (rs ε) (u,0)+1/2| ≤ CB*|u|^(q+1) ∧
      |u|/4 ≤ (rs ε) (u,0) ∧ (rs ε) (u,0) ≤ 3*|u|/4 ∧
      1/4 ≤ -partialU D (rs ε) (u,0) ∧ -partialU D (rs ε) (u,0) ≤ 3/4),
    ∃ ε₁ ∈ Ioc (0 : ℝ) ε₀, ∀ ε ∈ Ioo 0 ε₁,
      let Q := Rect ε
      ∃ d : Dev ε,
        d.domain = Q ∧
        IsMaximalBackwardDevelopment d ∧
        IsDoubleNullSolution 2 Λ Q d.lapse d.radius d.scalar ∧
        IsDoubleNullSolution 3 Λ Q d.lapse d.radius d.scalar ∧
      (∀ p ∈ Q,
        ((2*CH)⁻¹*|p.1|^(q+1+1) ≤ partialV Q d.radius p ∧
          partialV Q d.radius p ≤ 2*CH*|p.1|^(q+1+1)) ∧
        ((2*CH)⁻¹*|p.1| ≤ d.radius p ∧ d.radius p ≤ 2*CH*|p.1|) ∧
        ((2*CH)⁻¹ ≤ -partialU Q d.radius p ∧ -partialU Q d.radius p ≤ 2*CH) ∧
        (∀ m : ℕ, 1 ≤ m → m ≤ 3 → |((partialV Q)^[m] d.radius) p| ≤ CP*|p.1|^((m:ℝ)*(q+1)+1)) ∧
        (∀ i ≤ 1, |((partialV Q)^[i] d.radius) p-((partialV Q)^[i] d.radius) (p.1,0)| ≤
          CP*p.2*|p.1|^(((i:ℝ)+1)*(q+1)+1)) ∧
        ((2*CH)⁻¹*|p.1|^((q+1)-1) ≤ d.lapse p ∧ d.lapse p ≤ 2*CH*|p.1|^((q+1)-1)) ∧
        (∀ j : ℕ, 1 ≤ j → j ≤ 2 →
          |((partialV Q)^[j] (fun z => Real.log (d.lapse z))) p| ≤ CP*|p.1|^((j:ℝ)*(q+1))) ∧
        (∀ j : ℕ, 1 ≤ j → j ≤ 2 →
          |((partialV Q)^[j] d.scalar) p| ≤ CP*|p.1|^((j:ℝ)*(q+1))) ∧
        |partialU Q d.scalar p| ≤ CP*|p.1|⁻¹ ∧
        (∀ i ≤ 1, |partialU Q ((partialV Q)^[i] d.scalar) p-
          partialU Q ((partialV Q)^[i] d.scalar) (p.1,0)| ≤ CP*p.2*|p.1|^(((i:ℝ)+1)*(q+1)-1)) ∧
        (∀ i ≤ 1, |partialU Q ((partialV Q)^[i] d.radius) p-
          partialU Q ((partialV Q)^[i] d.radius) (p.1,0)| ≤ CP*p.2*|p.1|^(((i:ℝ)+1)*(q+1)))) ∧
      (∀ p ∈ Q,
        |d.radius p + p.1/2| ≤ C * |p.1| ^ (q+2) ∧
        |partialU Q d.radius p + 1/2| ≤ C * |p.1| ^ (q+1) ∧
        C⁻¹ * |p.1| ^ (q+2) ≤ partialV Q d.radius p ∧
        partialV Q d.radius p ≤ C * |p.1| ^ (q+2) ∧
        (∀ i ≤ 4, |((partialV Q)^[i] d.radius) p| ≤
          C * |p.1| ^ ((i : ℝ)*(q+1)+1)) ∧
        C⁻¹ * |p.1| ^ q ≤ d.lapse p ∧ d.lapse p ≤ C * |p.1| ^ q ∧
        (∀ j ∈ Icc (1 : ℕ) 3,
          |((partialV Q)^[j] (fun p => Real.log (d.lapse p))) p| ≤
            C * |p.1| ^ ((j : ℝ)*(q+1))) ∧
        (∀ j ∈ Icc (1 : ℕ) 3,
          |((partialV Q)^[j] d.scalar) p| ≤
            C * |p.1| ^ ((j : ℝ)*(q+1))) ∧
        |partialU Q d.scalar p| ≤ C * |p.1| ^ (-1 : ℝ)) := by
  subst q
  let q : ℝ := b0c n ^ (2 : ℕ)
  intro CE A κJ
  let K : ℝ := 38*κJ^3*A^4
  let CH : ℝ := max (max CG CB) 4
  let CL := 5*K^3*CE
  have hCE : 1 ≤ CE := le_max_right _ _
  have hCEpos : 0 < CE := zero_lt_one.trans_le hCE
  have hC₀CE : C₀ ≤ CE := (le_max_left _ _).trans (le_max_left _ _)
  have hCκCE : C₀*(κ/2) ≤ CE := (le_max_right _ _).trans (le_max_left _ _)
  have hA : 1 ≤ A := le_max_right _ _
  have hκJ : 1 ≤ κJ := by dsimp [κJ]; nlinarith [sq_nonneg (A-1)]
  have hK : 1 ≤ K := by
    dsimp [K]
    nlinarith [one_le_pow₀ hκJ (n := 3),one_le_pow₀ hA (n := 4)]
  have hCL : 1 ≤ CL := by
    have h := one_le_pow₀ hK (n := 3)
    dsimp [CL]
    nlinarith
  have hq0 : 0 ≤ q := sq_nonneg _
  have hq1 : q ≤ 1 := (b0Par_c_sq_mem n hn).1.2.le
  have hq : q = (2*(n:ℝ)-1)/(2*(n:ℝ)) := by
    dsimp [q]
    rw [b0Par_c_sq n hn]
    have hn0 : (n:ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
    field_simp
  have hα := (b0Par_two_sub_alpha n hn).2.1
  obtain ⟨CP,CT,U,C,B,hCP,hCT,hU,hU1,hC,hB,hApp⟩ :=
    exteriorRegionEpsilonProposition_fullBondiApplication_from_closedStrip
      (CH := CH) (κ := κ) (K := K) (CE := CE)
      hq0 hΛ ((by norm_num : (1 : ℝ) ≤ 4).trans (le_max_right _ _))
      hCB hCL hκ (by linarith : 0 < K) hδ₁ hδ₁₂ hδ₂
  obtain ⟨UG,hUG,hChart⟩ := sourceChart_prescribedDatum_from_perturbedSeam n hn Λ hΛ
  let U₁ := min U (UG/2)
  refine ⟨U₁,C,CH,CP,lt_min hU (by positivity),(min_le_left _ _).trans hU1,hC,
    (by norm_num : (1 : ℝ) ≤ 4).trans (le_max_right _ _),hCP,?_⟩
  intro a V₀ ε₀ Ω r φ Ωs rs φs Dbg b oldLo F W lo V X XB XL Rect Dev
    ha haU hV₀ hV₀small hε₀ hStanding hRadius hData hStrip hP66B
  obtain ⟨hGlobal,hPhysical,hSlopeE,_hPositive,_hInitial,_hCI,_hCbg,_hInterior,hExterior⟩ :=
    hStanding
  have hSol := hGlobal.1
  have haG : a ∈ Ioo (-UG) (0 : ℝ) := by
    have hh := haU.trans (min_le_right _ _)
    rw [abs_of_neg ha] at hh
    exact ⟨by linarith,ha⟩
  have hV₁ : V₀ ∈ Ioc (0 : ℝ) 1 :=
    ⟨hV₀,hV₀small.trans (inv_le_one_of_one_le₀ hκJ)⟩
  obtain ⟨δG,hδG,hGeometry⟩ := hChart a V₀ haG hV₁
  let εG := min ε₀ δG
  have hεG : 0 < εG := lt_min hε₀ hδG
  have geo (ε : ℝ) (he : ε ∈ Ioo 0 εG) :=
    hGeometry κ Ω r φ hGlobal hSlopeE ε ⟨he.1,he.2.trans_le (min_le_right _ _)⟩
  let E := Ico a (0 : ℝ) ×ˢ Icc 0 V₀
  have hDE : regionExt a V₀ = E := by
    ext p
    exact ⟨fun hp => ⟨⟨hp.1,hp.2.1⟩,hp.2.2⟩,fun hp => ⟨hp.1.1,hp.1.2,hp.2⟩⟩
  have hED : E ⊆ Dbg := fun p hp =>
    ⟨hp.1.1,hp.1.2,(b0Vchart_neg hp.1.2).le.trans hp.2.1,hp.2.2⟩
  have hUnique : UniqueDiffOn ℝ E :=
    (uniqueDiffOn_Ico a 0).prod (uniqueDiffOn_Icc hV₀)
  have hLog : ContDiffOn ℝ 3 (fun p => Real.log (Ω p)) Dbg :=
    hSol.2.2.1.log (fun p hp => (hSol.2.2.2.2.2.1 p hp).ne')
  have jets {N : ℕ} {f : ℝ × ℝ → ℝ} (hf : ContDiffOn ℝ N f Dbg) (j : ℕ) (hj : j ≤ N) :=
    Ren227.iterate_partialV_subset hED hUnique hSol.2.1 hf hj
  have hPure : ∀ p ∈ E,
      (∀ j ∈ Icc (1 : ℕ) 3, |((partialV Dbg)^[j] φ) p| ≤ CE*|p.1|^((j : ℝ)*(q+1))) ∧
      |partialV Dbg r p-κ/2*|p.1|^(q+2)| ≤ CE*|p.1|^(q+2)*|p.1|^(2-b0alpha n) ∧
      (∀ i ≤ 4, |((partialV Dbg)^[i] r) p| ≤ CE*|p.1|^((i : ℝ)*(q+1)+1)) ∧
      CE⁻¹*|p.1|^q ≤ Ω p ∧ Ω p ≤ CE*|p.1|^q ∧
      (∀ j ∈ Icc (1 : ℕ) 3, |((partialV Dbg)^[j] (fun p => Real.log (Ω p))) p| ≤
        CE*|p.1|^((j : ℝ)*(q+1))) := by
    intro p hp
    obtain ⟨_,_,_,_,hφ,_,_,_,hrErr,hrDer,_,_,hΩL,hΩU,_,hω,_⟩ :=
      hExterior p (hDE ▸ hp)
    simp only [hDE] at hφ hrErr hrDer hω
    have bound {x t : ℝ} (hh : |x| ≤ C₀*t) (ht : 0 ≤ t) : |x| ≤ CE*t :=
      hh.trans (mul_le_mul_of_nonneg_right hC₀CE ht)
    refine ⟨?_,?_,?_,?_,?_,?_⟩
    · intro j hj
      rw [← jets hSol.2.2.2.2.1 j hj.2 hp]
      exact bound (hφ j hj.1 hj.2) (by positivity)
    · have he := jets hSol.2.2.2.1 1 (by omega) hp
      simp only [Function.iterate_one] at he
      rw [← he]
      calc
        _ ≤ C₀*(|κ/2*|p.1|^(q+2)| * |p.1|^(2-b0alpha n)) := hrErr
        _ = (C₀*(κ/2))*|p.1|^(q+2)*|p.1|^(2-b0alpha n) := by
          rw [abs_of_nonneg (by positivity : 0 ≤ κ/2*|p.1|^(q+2))]
          ring
        _ ≤ CE*|p.1|^(q+2)*|p.1|^(2-b0alpha n) := by gcongr
    · intro j hj
      rw [← jets hSol.2.2.2.1 j hj hp]
      exact bound (hrDer j hj) (by positivity)
    · exact (mul_le_mul_of_nonneg_right ((inv_le_inv₀ hCEpos hC₀).mpr hC₀CE)
        (by positivity)).trans hΩL
    · exact hΩU.trans (mul_le_mul_of_nonneg_right hC₀CE (by positivity))
    · intro j hj
      rw [← jets hLog j hj.2 hp]
      exact bound (hω j hj.1 hj.2) (by positivity)
  have hPaper := (paperChart_solutionAndPartialV hn ha hV₀ hSol).2
  have hSlope : ∀ p ∈ Dbg, 0 < partialV Dbg r p := by
    intro p hp
    by_cases hv : p.2 < 0
    · let t := b0vOfV n p.2
      have ht : t < 0 := b0vOfV_neg hv
      have heq : b0Vchart n t = p.2 := b0Vchart_b0vOfV (by omega) hv
      have hpt : p.1 ≤ t := (b0Vchart_le_iff (by omega : 1 ≤ n) hp.2.1 ht).mp
        (heq.symm ▸ hp.2.2.1)
      have hneg : (p.1,t) ∈ b0D a := ⟨hp.1,hpt,ht⟩
      have hl := (hPhysical (p.1,t) hneg).2.1
      rw [hPaper (p.1,t) hneg] at hl
      have hdiv : 0 < partialV Dbg r p /
          (2*(n:ℝ)*|p.2|^(2*(n:ℝ)-1)) := by
        have hh : (0 : ℝ) < 1/2 := by norm_num
        exact hh.trans_le (by simpa only [Dbg,toUV,b0VGamma,heq,Prod.mk.eta] using hl)
      exact (div_pos_iff.mp hdiv).elim And.left fun hn' => False.elim
        ((not_lt_of_ge (by positivity : 0 ≤ 2*(n:ℝ)*|p.2|^(2*(n:ℝ)-1))) hn'.2)
    · have hpE : p ∈ E := ⟨⟨hp.1,hp.2.1⟩,⟨le_of_not_gt hv,hp.2.2.2⟩⟩
      have hh := hSlopeE p (hDE ▸ hpE)
      rw [hDE] at hh
      rw [← Model2.partialV_subset hED hUnique hpE
        (hSol.2.2.2.1.differentiableOn (by norm_num) _ hp)]
      exact hh.2.trans_le hh.1
  have hLo (ε : ℝ) (he : ε ∈ Ioo 0 εG) : oldLo ε ≤ 0 := (geo ε he).2.2.1.le
  have hMap (ε : ℝ) (he : ε ∈ Ioo 0 εG) (_ : a < b ε) :
      MapsTo (fun v => (b ε,v)) (Icc (oldLo ε) V₀) Dbg :=
    (geo ε he).2.2.2.2.2.2.1
  obtain ⟨δC,hδC,hCone⟩ :=
    coneData_of_pure_background_rows hCEpos hκ hq0 hq1 hα ha hV₀ hεG
      hSol hED hSlope hLo hMap hPure
  obtain ⟨δJ,hδJ,hJac⟩ :=
    p66Jac_of_pure_background_rows hCE hκ hq0 hq1 hα ha hV₀ hεG
      hSol hSlope hLo hMap hPure
  let ε₁ := min εG (min δC δJ)
  have hε₁ : 0 < ε₁ := lt_min hεG (lt_min hδC hδJ)
  have heG (ε : ℝ) (he : ε ∈ Ioo 0 ε₁) : ε ∈ Ioo 0 εG :=
    ⟨he.1,he.2.trans_le (min_le_left _ _)⟩
  have heC (ε : ℝ) (he : ε ∈ Ioo 0 ε₁) : ε ∈ Ioo 0 δC :=
    ⟨he.1,he.2.trans_le ((min_le_right _ _).trans (min_le_left _ _))⟩
  have heJ (ε : ℝ) (he : ε ∈ Ioo 0 ε₁) : ε ∈ Ioo 0 δJ :=
    ⟨he.1,he.2.trans_le ((min_le_right _ _).trans (min_le_right _ _))⟩
  have old (ε : ℝ) (he : ε ∈ Ioo 0 ε₁) : ε ∈ Ioo 0 ε₀ :=
    ⟨he.1,(heG ε he).2.trans_le (min_le_left _ _)⟩
  have hWidth (ε : ℝ) (he : ε ∈ Ioo 0 ε₁) : W ε ≤ 1 := by
    calc
      W ε ≤ κJ*V₀ := (hJac ε (heJ ε he)).2.2.1.2
      _ ≤ κJ*κJ⁻¹ := mul_le_mul_of_nonneg_left hV₀small (by linarith)
      _ = 1 := mul_inv_cancel₀ (by linarith)
  have hStripCore (ε : ℝ) (he : ε ∈ Ioo 0 ε₁) :=
    (hStrip ε (old ε he)).1
  have hIncoming (ε : ℝ) (he : ε ∈ Ioo 0 ε₁) :=
    incomingStrip_rows_of_full_predecessors n hn hq hCG (geo ε (heG ε he)).2.2.2.1
      ⟨hStripCore ε he,fun p hp => by
        obtain ⟨h1,h2,h3,h4,h5,h6,h7⟩ := (hStrip ε (old ε he)).2.1 p hp
        exact ⟨h1,h2,h3,h4,h5,h6,(hStrip ε (old ε he)).2.2.2.2.2.2 p hp,h7⟩⟩
      (hP66B ε (old ε he))
  refine ⟨ε₁,⟨hε₁,(min_le_left _ _).trans (min_le_left _ _)⟩,?_⟩
  have hApplication := hApp a ε₁ b W lo Ωs rs φs X (haU.trans (min_le_left _ _)) hε₁
    (fun ε he => ⟨uEps_neg he.1,hWidth ε he⟩)
    (fun ε he => ⟨(geo ε (heG ε he)).1,(geo ε (heG ε he)).2.2.2.2.1,
      (geo ε (heG ε he)).2.2.2.1⟩)
    hStripCore (fun ε he => hRadius ε (old ε he))
    (fun ε he => by
      obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,hr,hω,hφ,_⟩ := geo ε (heG ε he)
      exact ⟨hφ,hω,hr⟩)
    (fun ε he => hData ε (old ε he))
    (fun ε he => (hIncoming ε he).2.1)
    (fun ε he => hCone ε (heC ε he))
    (fun ε he => (hIncoming ε he).2.2)
  intro ε he
  obtain ⟨d,hBoot,_hΩdata,_hrdata,_hφdata,_hpos,_hTop,hSol3,hSize,_hBondi⟩ :=
    hApplication ε he
  refine ⟨d,hBoot.1.2.1,hBoot.1.1,hBoot.1.2.2.1,hSol3,?_,hSize⟩
  have hPoint := hBoot.2.2.1
  rw [hBoot.1.2.1] at hPoint
  simpa only [Rect, exteriorRectangle, kR, q,
    show (2 : ℕ) - 1 = 1 by rfl, show (2 : ℕ) + 1 = 3 by rfl] using hPoint

/-- Proposition 6.6, TeX L.2795–2808. The uniform full-width
bootstrap on a standing background uses the complete closed-strip
estimates. The incoming B1/B3 estimates are derived from the matched
first-strip radius trace and the negative-width bound before applying
the landed exterior continuation. -/
private theorem exterior_bootstrap_pointwise_from_matched_trace
    (n : ℕ) (hn : 4 ≤ n) {Λ κ C₀ C_I CG A₀ K_W δ₁ δ₂ q : ℝ}
    (hQ : q = b0c n ^ (2 : ℕ)) (hΛ : Λ < 0) (hκ : 0 < κ) (hC₀ : 0 < C₀) (hCG : 1 ≤ CG) (hA₀ : 0 ≤ A₀) (hKW : 0 ≤ K_W)
    (hδ₁ : 0 < δ₁) (hδ₁₂ : δ₁ < δ₂) (hδ₂ : δ₂ < q+1) :
    let CE : ℝ := max (max C₀ (C₀*(κ/2))) 1
    let A : ℝ := max (max CE (4/κ)) 1
    let κJ : ℝ := 128*A^2
    ∃ U C CH CP : ℝ, 0 < U ∧ U ≤ 1 ∧ 0 < C ∧ 1 ≤ CH ∧ 0 < CP ∧
    ∀ (a V₀ ε₀ : ℝ) (Ω r φ : ℝ × ℝ → ℝ)
      (Ωs rs φs : ℝ → ℝ × ℝ → ℝ) (rBelow : ℝ → ℝ → ℝ),
    let Dbg := b0P n a V₀
    let b := fun ε => Elem.uEps ε
    let oldLo := fun ε => b0Vchart n (vCurveEps (Elem.b0c n) Λ ε (b ε))
    let F := fun (ε v : ℝ) => ∫ t in (0 : ℝ)..v,
      (2*|b ε|^q/Gt36.bondiGamma Dbg Ω r (b ε,t))^(ε*(2-ε))
    let W := fun (ε : ℝ) => F ε V₀
    let lo := fun ε => F ε (oldLo ε)
    let V := fun ε => Function.invFunOn (F ε) (Icc (oldLo ε) V₀)
    let X := fun ε w => (r (b ε,V ε w),
      -ε*q*(2-ε)*Real.log |b ε|+Real.log (Ω (b ε,V ε w)), (1-ε)*φ (b ε,V ε w))
    let XB := fun ε u => (rs ε (u,0),Real.log (Ωs ε (u,0)),φs ε (u,0))
    let XL := X
    let Rect := fun ε => exteriorRectangle a (b ε) (W ε)
    let Dev := fun ε => BackwardDevelopment 2 Λ (Rect ε) (dataR a (b ε) 0 (W ε)) ∅ (fun _ => 0)
      (fun p => Real.exp (rectangleDatum (b ε) (XB ε) (XL ε) p).2.1)
      (fun p => (rectangleDatum (b ε) (XB ε) (XL ε) p).1)
      (fun p => (rectangleDatum (b ε) (XB ε) (XL ε) p).2.2)
    a < 0 → |a| ≤ U → 0 < V₀ → V₀ ≤ κJ⁻¹ → ε₀ ∈ Ioc (0 : ℝ) 1 →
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
      κ / 4 * |p.1| ^ (b0c n ^ (2 : ℕ) + 2) ≤ partialV (regionExt a V₀) r p ∧
      0 < κ / 4 * |p.1| ^ (b0c n ^ (2 : ℕ) + 2)) ∧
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
        |partialV (regionExt a V₀) r p - κ / 2 * |p.1| ^ (b0c n ^ (2 : ℕ) + 2)| ≤
          C₀ * (|κ / 2 * |p.1| ^ (b0c n ^ (2 : ℕ) + 2)| * |p.1| ^ (2 - b0alpha n)) ∧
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
    (∀ ε ∈ Ioo 0 ε₀, a < b ε ∧ lo ε < 0 ∧ |lo ε| ≤ 1 ∧
      |lo ε| ≤ K_W*|b ε|^((q+2)/(2*(n : ℝ)))) →
    (∀ ε ∈ Ioo 0 ε₀, ∀ u ∈ Icc a (b ε),
      rs ε (u,lo ε) = rBelow ε u ∧
      |rBelow ε u+u/2| ≤ A₀*|u|^((1-ε)^2*q+2) ∧
      |derivWithin (rBelow ε) (Icc a (b ε)) u+1/2| ≤ A₀*|u|^(2 : ℝ)) →
    (∀ ε ∈ Ioo 0 ε₀, ∀ w ∈ Icc (lo ε) 0,
      (rs ε (b ε,w),Real.log (Ωs ε (b ε,w)),φs ε (b ε,w)) = X ε w) →
    ∀ (_hStrip2G : ∀ ε ∈ Ioo 0 ε₀,
      let D := Icc a (b ε) ×ˢ Icc (lo ε) 0
      IsDoubleNullSolution 3 Λ D (Ωs ε) (rs ε) (φs ε) ∧
      (∀ p ∈ D,
        let U := |p.1|
        let w := |p.2|
        let H := U^(q+2)+w^(2*(n : ℝ)-1)
        CG⁻¹*H ≤ partialV D (rs ε) p ∧ partialV D (rs ε) p ≤ CG*H ∧
        CG⁻¹*(U^q/H) ≤ Gt36.bondiGamma D (Ωs ε) (rs ε) p ∧
        Gt36.bondiGamma D (Ωs ε) (rs ε) p ≤ CG*(U^q/H) ∧
        CG⁻¹*U^q ≤ (Ωs ε) p ∧ (Ωs ε) p ≤ CG*U^q ∧
        |partialV D (φs ε) p| ≤ CG*(U^(q+1)+w^((n : ℝ)-1)*U^(-1/2 : ℝ)) ∧
        |partialV D (fun p => Real.log ((Ωs ε) p)) p| ≤
          CG*(U^(q+1)+w^((n : ℝ)-1-(n : ℝ)/(q+2))) ∧
        |((partialV D)^[2] (rs ε)) p| ≤
          CG*(U^(2*q+3)+U^(q+2)*w^((n : ℝ)-1-(n : ℝ)/(q+2))+w^(2*(n : ℝ)-2)) ∧
        |((partialV D)^[2] (φs ε)) p| ≤ CG*(U^(2*q+2)+w^((n : ℝ)-2)*U^(-1/2 : ℝ)) ∧
        |((partialV D)^[2] (fun p => Real.log ((Ωs ε) p))) p| ≤
          CG*(U^(2*q+2)+w^((n : ℝ)-2-(n : ℝ)/(q+2))) ∧
        |((partialV D)^[3] (rs ε)) p| ≤
          CG*(U^(3*q+4)+U^(q+2)*w^((n : ℝ)-2-(n : ℝ)/(q+2))+w^(2*(n : ℝ)-3)) ∧
        |((partialV D)^[3] (φs ε)) p| ≤
          CG*(U^(3*q+3)+w^((n : ℝ)-3)*U^(-1/2 : ℝ)+
            w^((n : ℝ)-2-(n : ℝ)/(q+2))*U^(q+1))) ∧
      ContDiffOn ℝ 3 (φs ε) D ∧ ContDiffOn ℝ 3 (fun p => Real.log (Ωs ε p)) D ∧
      ContDiffOn ℝ 4 (rs ε) D ∧
      (∀ p ∈ D,
        |partialV D (fun p => Real.log (Ωs ε p)) p| ≤
          CG*(|p.1|^(q+1)+|p.2|^((n : ℝ)-1-(n : ℝ)/(q+2))) ∧
        |((partialV D)^[2] (fun p => Real.log (Ωs ε p))) p| ≤
          CG*(|p.1|^(2*q+2)+|p.2|^((n : ℝ)-2-(n : ℝ)/(q+2)))) ∧
      (∀ p ∈ D, |partialU D (φs ε) p| ≤ CG*|p.1|^(-1 : ℝ))),
    ∃ ε₁ ∈ Ioc (0 : ℝ) ε₀, ∀ ε ∈ Ioo 0 ε₁,
      let Q := Rect ε
      ∃ d : Dev ε,
        d.domain = Q ∧
        IsMaximalBackwardDevelopment d ∧
        IsDoubleNullSolution 2 Λ Q d.lapse d.radius d.scalar ∧
        IsDoubleNullSolution 3 Λ Q d.lapse d.radius d.scalar ∧
      (∀ p ∈ Q,
        ((2*CH)⁻¹*|p.1|^(q+1+1) ≤ partialV Q d.radius p ∧
          partialV Q d.radius p ≤ 2*CH*|p.1|^(q+1+1)) ∧
        ((2*CH)⁻¹*|p.1| ≤ d.radius p ∧ d.radius p ≤ 2*CH*|p.1|) ∧
        ((2*CH)⁻¹ ≤ -partialU Q d.radius p ∧ -partialU Q d.radius p ≤ 2*CH) ∧
        (∀ m : ℕ, 1 ≤ m → m ≤ 3 → |((partialV Q)^[m] d.radius) p| ≤ CP*|p.1|^((m:ℝ)*(q+1)+1)) ∧
        (∀ i ≤ 1, |((partialV Q)^[i] d.radius) p-((partialV Q)^[i] d.radius) (p.1,0)| ≤
          CP*p.2*|p.1|^(((i:ℝ)+1)*(q+1)+1)) ∧
        ((2*CH)⁻¹*|p.1|^((q+1)-1) ≤ d.lapse p ∧ d.lapse p ≤ 2*CH*|p.1|^((q+1)-1)) ∧
        (∀ j : ℕ, 1 ≤ j → j ≤ 2 →
          |((partialV Q)^[j] (fun z => Real.log (d.lapse z))) p| ≤ CP*|p.1|^((j:ℝ)*(q+1))) ∧
        (∀ j : ℕ, 1 ≤ j → j ≤ 2 →
          |((partialV Q)^[j] d.scalar) p| ≤ CP*|p.1|^((j:ℝ)*(q+1))) ∧
        |partialU Q d.scalar p| ≤ CP*|p.1|⁻¹ ∧
        (∀ i ≤ 1, |partialU Q ((partialV Q)^[i] d.scalar) p-
          partialU Q ((partialV Q)^[i] d.scalar) (p.1,0)| ≤ CP*p.2*|p.1|^(((i:ℝ)+1)*(q+1)-1)) ∧
        (∀ i ≤ 1, |partialU Q ((partialV Q)^[i] d.radius) p-
          partialU Q ((partialV Q)^[i] d.radius) (p.1,0)| ≤ CP*p.2*|p.1|^(((i:ℝ)+1)*(q+1)))) ∧
      (∀ p ∈ Q,
        |d.radius p + p.1/2| ≤ C * |p.1| ^ (q+2) ∧
        |partialU Q d.radius p + 1/2| ≤ C * |p.1| ^ (q+1) ∧
        C⁻¹ * |p.1| ^ (q+2) ≤ partialV Q d.radius p ∧
        partialV Q d.radius p ≤ C * |p.1| ^ (q+2) ∧
        (∀ i ≤ 4, |((partialV Q)^[i] d.radius) p| ≤
          C * |p.1| ^ ((i : ℝ)*(q+1)+1)) ∧
        C⁻¹ * |p.1| ^ q ≤ d.lapse p ∧ d.lapse p ≤ C * |p.1| ^ q ∧
        (∀ j ∈ Icc (1 : ℕ) 3,
          |((partialV Q)^[j] (fun p => Real.log (d.lapse p))) p| ≤
            C * |p.1| ^ ((j : ℝ)*(q+1))) ∧
        (∀ j ∈ Icc (1 : ℕ) 3,
          |((partialV Q)^[j] d.scalar) p| ≤
            C * |p.1| ^ ((j : ℝ)*(q+1))) ∧
        |partialU Q d.scalar p| ≤ C * |p.1| ^ (-1 : ℝ)) := by
  intro CE A κJ
  let A₁ := A₀*(4 : ℝ)^q
  let M := K_W^(2*(n : ℝ))
  let R := A₁+CG*(1+M)
  let CB := max CG (max R (A₁+(|Λ|/2)*CG*(R+1)))
  have hCG0 : 0 ≤ CG := zero_le_one.trans hCG
  have hCB : 0 ≤ CB := hCG0.trans (le_max_left _ _)
  have hCBpos : 0 < CB := one_pos.trans_le (hCG.trans (le_max_left _ _))
  obtain ⟨U,C,CH,CP,hU,hU₁,hC,hCH,hCP,hBoot⟩ :=
    exterior_bootstrap_pointwise_from_standing_rows
      n hn hQ hΛ hκ hC₀ hCG hCB hδ₁ hδ₁₂ hδ₂
  let U' := min U ((4*CB)⁻¹)
  refine ⟨U',C,CH,CP,lt_min hU (by positivity),(min_le_left _ _).trans hU₁,hC,hCH,hCP,?_⟩
  intro a V₀ ε₀ Ω r φ Ωs rs φs rBelow Dbg b oldLo F W lo V X XB XL Rect Dev
    ha haU hV₀ hV₀small hε₀ hStanding hWidth hBelow hData hStrip
  have haU' := haU.trans (min_le_left U ((4*CB)⁻¹))
  have hSmall : CB*|a| ≤ 1/4 := calc
    _ ≤ CB*(4*CB)⁻¹ := mul_le_mul_of_nonneg_left (haU.trans (min_le_right _ _)) hCB
    _ = _ := by field_simp [hCBpos.ne']
  have hq : q ∈ Icc (0 : ℝ) 1 := by
    rw [hQ]
    exact ⟨sq_nonneg _, (b0Par_c_sq_mem n hn).1.2.le⟩
  have hTrace (ε : ℝ) (he : ε ∈ Ioo 0 ε₀) :=
    incomingRadius_asymptotics_from_matched_trace hn
      (show ε ∈ Ioc 0 1 from ⟨he.1,he.2.le.trans hε₀.2⟩)
      (hWidth ε he).1 (haU'.trans hU₁) (hWidth ε he).2.1 (hWidth ε he).2.2.1
      hq hA₀ hCG0 hKW (hWidth ε he).2.2.2 (hStrip ε he).1
      (fun p hp => by
        obtain ⟨hRows,_,_,_,_,hScalar⟩ := (hStrip ε he).2
        obtain ⟨hLo,hHi,_,_,_,hLapse,_⟩ := hRows p hp
        exact ⟨(by positivity : 0 ≤ CG⁻¹*(|p.1|^(q+2)+|p.2|^(2*(n : ℝ)-1))).trans hLo,
          hHi,hLapse,hScalar p hp⟩)
      (fun u hu => (hBelow ε he u hu).1) (fun u hu => (hBelow ε he u hu).2) hSmall
  exact hBoot a V₀ ε₀ Ω r φ Ωs rs φs ha haU' hV₀ hV₀small hε₀.1 hStanding
    (fun ε he => (hTrace ε he).1) hData hStrip (fun ε he => (hTrace ε he).2)

/-- Graph nodes #generalized-aux-bootstrap and #extra-commutation-c3
(Proposition 6.6 L.2795–2808). Apply the landed exterior continuation to
the prescribed strip and identify the entire full-width rectangle with
the prescribed native mixed development. -/
theorem exterior_bootstrap_pointwise_prescribed_family
    (n : ℕ) (hn : 4 ≤ n) {Λ eta C₀ C_I : ℝ}
    (hΛ : Λ < 0) (heta : 0 < eta) (heta1 : eta ≤ 1/(4*(n : ℝ)))
    (hC₀ : 0 < C₀) :
    ∃ U C CH CP : ℝ, 0 < U ∧ U ≤ 1 ∧ 0 < C ∧ 1 ≤ CH ∧ 0 < CP ∧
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
    ∃ ε₁ : ℝ, 0 < ε₁ ∧ ∀ eps : ℝ, eps ∈ Ioo 0 ε₁ →
    let t : ℝ := uEps eps
    let S : ℝ := epsilonVSeam n (b0c n) Λ eps
    let L : ℝ := b0VGamma n t
    let center : ℝ → ℝ := phiCenterLog (cEps (b0c n) eps)
    let F : ℝ → ℝ := tildeV eps (b0c n ^ (2 : ℕ)) |t| (fun z => Ω (t,z)/partialV (b0P n a V₀) r (t,z))
    let W : ℝ := F V₀
    let Q : Set (ℝ × ℝ) := exteriorRectangle a t W
    ∃ K J O G : ℝ → ℝ, ∃ XL : ℝ → ℝ × ℝ × ℝ,
    let H : ℝ → ℝ := K ∘ Function.invFunOn F (Icc S V₀)
    let Ωdata : ℝ × ℝ → ℝ := fun p => Real.exp (Gcc258.mixedDatum t center XL p).2.1
    let rdata : ℝ × ℝ → ℝ := fun p => (Gcc258.mixedDatum t center XL p).1
    let φdata : ℝ × ℝ → ℝ := fun p => (Gcc258.mixedDatum t center XL p).2.2
    ∃ d : BackwardDevelopment 3 Λ (kM a t (K V₀)) (dataM a t (K V₀)) centerLine center
      Ωdata rdata φdata,
    IsMaximalBackwardDevelopment d ∧
    (∀ V : ℝ, HasDerivAt K (J V) V ∧ 0 < J V) ∧
    EqOn K (GammaCe.inverseOutgoingChart n) (Icc L (b0VC n Λ t)) ∧
    IsIncrDiffeoOn 4 K (Function.invFunOn K (Icc L V₀)) (Icc L V₀) (Icc t (K V₀)) ∧
    (∀ V : ℝ, V ∈ Icc L V₀ →
      d.radius (t,K V) = r (t,V) ∧ d.lapse (t,K V)*J V = G V ∧
      d.scalar (t,K V) = (1-eps)*φ (t,V)) ∧
    (∀ V : ℝ, V ∈ Ico L 0 →
      G V = 2*(n:ℝ)*|V|^((2*n-1:ℕ):ℝ)*O (GammaCe.inverseOutgoingChart n V)) ∧
    ContDiffOn ℝ ∞ O (Ico t 0) ∧ (∀ x : ℝ, x ∈ Ico t 0 → 0 < O x) ∧ O t = 1 ∧
    (∀ x : ℝ, x ∈ Ico t 0 → HasDerivWithinAt (fun s => Real.log (O s))
      (interiorLapseCoefficient t eps (fun s => r (t,b0Vchart n s))
        (fun s => φ (t,b0Vchart n s)) x) (Ico t 0) x) ∧
    a < t ∧ t < K S ∧ S < 0 ∧ F S < 0 ∧ 0 < W ∧
    IsIncrDiffeoOn 4 F (Function.invFunOn F (Icc S V₀)) (Icc S V₀) (Icc (F S) W) ∧
    IsIncrDiffeoOn 4 K (Function.invFunOn K (Icc S V₀)) (Icc S V₀) (Icc (K S) (K V₀)) ∧
    (∀ w : ℝ, w ∈ Icc (F S) W →
      let z := Function.invFunOn F (Icc S V₀) w
      (outgoingChartField H d.radius (t,w),
        Real.log (outgoingChartLapse (Icc (F S) W) H d.lapse (t,w)),
        outgoingChartField H d.scalar (t,w)) =
      (r (t,z),-eps*(b0c n ^ (2 : ℕ))*(2-eps)*Real.log |t|+Real.log (Ω (t,z)),(1-eps)*φ (t,z))) ∧
    d.domain = kM a t (K V₀) ∧
    outgoingChartDomain (Icc a t) (Icc 0 W) H d.domain = Q ∧
    ∃ Ωw rOut φw : ℝ × ℝ → ℝ,
    EqOn Ωw (outgoingChartLapse (Icc 0 W) H d.lapse) Q ∧
    EqOn rOut (outgoingChartField H d.radius) Q ∧
    EqOn φw (outgoingChartField H d.scalar) Q ∧
    IsDoubleNullSolution 2 Λ Q Ωw rOut φw ∧
    IsDoubleNullSolution 3 Λ Q Ωw rOut φw ∧
    (let q := b0c n ^ (2 : ℕ);
      ∀ p ∈ Q,
        ((2*CH)⁻¹*|p.1|^(q+1+1) ≤ partialV Q rOut p ∧
          partialV Q rOut p ≤ 2*CH*|p.1|^(q+1+1)) ∧
        ((2*CH)⁻¹*|p.1| ≤ rOut p ∧ rOut p ≤ 2*CH*|p.1|) ∧
        ((2*CH)⁻¹ ≤ -partialU Q rOut p ∧ -partialU Q rOut p ≤ 2*CH) ∧
        (∀ m : ℕ, 1 ≤ m → m ≤ 3 → |((partialV Q)^[m] rOut) p| ≤ CP*|p.1|^((m:ℝ)*(q+1)+1)) ∧
        (∀ i ≤ 1, |((partialV Q)^[i] rOut) p-((partialV Q)^[i] rOut) (p.1,0)| ≤
          CP*p.2*|p.1|^(((i:ℝ)+1)*(q+1)+1)) ∧
        ((2*CH)⁻¹*|p.1|^((q+1)-1) ≤ Ωw p ∧ Ωw p ≤ 2*CH*|p.1|^((q+1)-1)) ∧
        (∀ j : ℕ, 1 ≤ j → j ≤ 2 →
          |((partialV Q)^[j] (fun z => Real.log (Ωw z))) p| ≤ CP*|p.1|^((j:ℝ)*(q+1))) ∧
        (∀ j : ℕ, 1 ≤ j → j ≤ 2 →
          |((partialV Q)^[j] φw) p| ≤ CP*|p.1|^((j:ℝ)*(q+1))) ∧
        |partialU Q φw p| ≤ CP*|p.1|⁻¹ ∧
        (∀ i ≤ 1, |partialU Q ((partialV Q)^[i] φw) p-
          partialU Q ((partialV Q)^[i] φw) (p.1,0)| ≤ CP*p.2*|p.1|^(((i:ℝ)+1)*(q+1)-1)) ∧
        (∀ i ≤ 1, |partialU Q ((partialV Q)^[i] rOut) p-
          partialU Q ((partialV Q)^[i] rOut) (p.1,0)| ≤ CP*p.2*|p.1|^(((i:ℝ)+1)*(q+1)))) ∧
      (∀ p : ℝ × ℝ, p ∈ Q →
        |rOut p + p.1/2| ≤ C * |p.1| ^ ((b0c n ^ (2 : ℕ))+2) ∧
        |partialU Q rOut p + 1/2| ≤ C * |p.1| ^ ((b0c n ^ (2 : ℕ))+1) ∧
        C⁻¹ * |p.1| ^ ((b0c n ^ (2 : ℕ))+2) ≤ partialV Q rOut p ∧
        partialV Q rOut p ≤ C * |p.1| ^ ((b0c n ^ (2 : ℕ))+2) ∧
        (∀ i : ℕ, i ≤ 4 → |((partialV Q)^[i] rOut) p| ≤
          C * |p.1| ^ ((i : ℝ)*((b0c n ^ (2 : ℕ))+1)+1)) ∧
        C⁻¹ * |p.1| ^ (b0c n ^ (2 : ℕ)) ≤ Ωw p ∧ Ωw p ≤ C * |p.1| ^ (b0c n ^ (2 : ℕ)) ∧
        (∀ j : ℕ, j ∈ Icc (1 : ℕ) 3 →
          |((partialV Q)^[j] (fun p => Real.log (Ωw p))) p| ≤
            C * |p.1| ^ ((j : ℝ)*((b0c n ^ (2 : ℕ))+1))) ∧
        (∀ j : ℕ, j ∈ Icc (1 : ℕ) 3 →
          |((partialV Q)^[j] φw) p| ≤
            C * |p.1| ^ ((j : ℝ)*((b0c n ^ (2 : ℕ))+1))) ∧
        |partialU Q φw p| ≤ C * |p.1| ^ (-1 : ℝ)) := by
  let c := b0c n
  let q : ℝ := c^2
  let κ := kappaLN n c Λ
  let CE := max (max C₀ (C₀*(κ/2))) 1
  let A := max (max CE (4/κ)) 1
  let κJ : ℝ := 128*A^2
  have hκ : 0 < κ := by
    have hnR : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    have hΛabs : 0 < |Λ| := abs_pos.mpr hΛ.ne
    dsimp [κ]
    unfold kappaLN
    positivity
  have hq : 0 ≤ q := sq_nonneg _
  have hc := (b0Par_c_sq_mem n hn).2 (b0Par_c_sq_mem n hn).1
  obtain ⟨UI,hUI,Adata,hAdata,HI⟩ :=
    Riid288.mainPropositionRegionII_dataOnCurveC_of_solution Λ hΛ c hc.1 hc.2
  obtain ⟨UG,hUG,_,HG⟩ := B0ChainA.b0_source_cutoff n Λ hΛ
  obtain ⟨US,hUS,_,epsB,hEpsB,hEpsB16,CG,hCG,_,_,_,_,A₀,hA₀,K_W,hKW,hFamily⟩ :=
    exteriorStrip_prescribedFullChart hn hΛ heta heta1 Adata hAdata
  obtain ⟨UB,C,CH,CP,hUB,hUB1,hC,hCH,hCP,hBootstrap⟩ :=
    exterior_bootstrap_pointwise_from_matched_trace
      (κ := κ) (C₀ := C₀) (C_I := C_I) (q := q) (δ₁ := 1/4) (δ₂ := 1/2)
      n hn rfl hΛ hκ hC₀ hCG hA₀.le (zero_le_one.trans hKW)
      (by norm_num) (by norm_num) (by linarith)
  let U := min US (min (1/2) UB)
  let Ufinal := min (min UI UG) U
  have hU1 : U ≤ 1 := ((min_le_right _ _).trans (min_le_right _ _)).trans hUB1
  refine ⟨Ufinal,C,CH,CP,lt_min (lt_min hUI hUG) (lt_min hUS (lt_min (by norm_num) hUB)),
    (min_le_right _ _).trans hU1,hC,hCH,hCP,?_⟩
  intro a V₀ Ω r φ ha haFinal hV₀ hV₀small hStanding
  have haU : |a| ≤ U := haFinal.trans (min_le_right _ _)
  have haI : a ∈ Ico (-UI) 0 :=
    ⟨neg_le_of_abs_le (haFinal.trans ((min_le_left _ _).trans (min_le_left _ _))),ha⟩
  have hGap := HG a (haFinal.trans ((min_le_left _ _).trans (min_le_right _ _)))
  obtain ⟨hRegI,_,_⟩ := B0ChainA.glue_physical_domains hΛ ha hGap
  have hRI := B0in286.b0RegionI_eq_regionI hn Λ a
  have hSub : CriticalCollapse.regionI c Λ a ⊆ b0D a := by
    change CriticalCollapse.regionI (b0c n) Λ a ⊆ b0D a
    rw [← hRI,← B0.regionI_union_regionII hΛ (B0ChainA.glue_curve_gap hΛ ha hGap)]
    exact subset_union_left
  have hDiff : UniqueDiffOn ℝ (CriticalCollapse.regionI c Λ a) := hRI ▸ hRegI.unique
  obtain ⟨hPaper,hCenter⟩ := NonColl.nonCollapsingDataDefinition_smoothPaperBackground
    hn hΛ ha hV₀ hStanding.1
  have hTwo := hPaper 2 le_rfl
  have hCurve := HI a haI (paperLapse n Ω) (r ∘ toUV n) (φ ∘ toUV n)
    (Model2.isDoubleNullSolution_mono hTwo hSub hDiff)
    (RiiOwnerB.centerData_restrict hTwo hDiff hSub hCenter)
  let e := min epsB (eps1 a)
  have hhalf : |a| ≤ 1/2 := haU.trans ((min_le_right US _).trans (min_le_left _ _))
  have hLog : 0 < Real.logb 2 (1/|a|) := by
    apply Real.logb_pos (by norm_num)
    rw [lt_div_iff₀ (abs_pos.mpr ha.ne)]
    linarith
  have hepos : 0 < e := lt_min hEpsB (one_div_pos.mpr hLog)
  have he1 : e ≤ 1 := (min_le_left _ _).trans (hEpsB16.trans (by norm_num))
  have haS : a ∈ Ico (-US) 0 := by
    refine ⟨?_,ha⟩
    have h := haU.trans (min_le_left US (min (1/2) UB))
    rw [abs_of_neg ha] at h
    linarith only [h]
  classical
  let b := fun eps => uEps eps
  let S := fun eps => epsilonVSeam n c Λ eps
  let v := fun eps => epsilonSeam c Λ eps
  let F := fun eps => tildeV eps q |b eps|
    (fun z => Ω (b eps,z)/partialV (b0P n a V₀) r (b eps,z))
  let W := fun eps => F eps V₀
  let lo := fun eps => F eps (S eps)
  let V := fun eps => Function.invFunOn (F eps) (Icc (S eps) V₀)
  have fam (eps : ℝ) (he : eps ∈ Ioo 0 e) :=
    hFamily a haS V₀ ⟨hV₀,hV₀small.trans (min_le_left _ _)⟩ Ω r φ hStanding.1
      hStanding.2.2.1 hCurve eps he.1
      (he.2.trans_le (min_le_left _ _)) (he.2.trans_le (min_le_right _ _))
  choose K J O G XL d h using fam
  let χ := fun eps he => K eps he ∘ V eps
  let Ωs : ℝ → ℝ × ℝ → ℝ := fun eps =>
    if he : eps ∈ Ioo 0 e then outgoingChartLapse (Icc (lo eps) (W eps)) (χ eps he) (d eps he).lapse
    else fun _ => 0
  let rs : ℝ → ℝ × ℝ → ℝ := fun eps =>
    if he : eps ∈ Ioo 0 e then outgoingChartField (χ eps he) (d eps he).radius else fun _ => 0
  let φs : ℝ → ℝ × ℝ → ℝ := fun eps =>
    if he : eps ∈ Ioo 0 e then outgoingChartField (χ eps he) (d eps he).scalar else fun _ => 0
  let rBelow : ℝ → ℝ → ℝ := fun eps =>
    if he : eps ∈ Ioo 0 e then fun s => (d eps he).radius (s,v eps) else fun _ => 0
  have carrier (eps : ℝ) (he : eps ∈ Ioo 0 e) :=
    (h eps he).2.2.2.2.2.2.2.2.2.2.2
  choose I E hCarrier using carrier
  have hStrip (eps : ℝ) (he : eps ∈ Ioo 0 e) := (hCarrier eps he).2.2.2.2
  obtain ⟨e₁,he₁,hRect⟩ := hBootstrap a V₀ e Ω r φ Ωs rs φs rBelow
    ha (haU.trans ((min_le_right US _).trans (min_le_right _ _)))
    hV₀ (hV₀small.trans (min_le_right _ _)) ⟨hepos,he1⟩ hStanding
    (fun eps he => by
      obtain ⟨hu,_,_,hl,_,hl1,hlK,_⟩ := hStrip eps he
      exact ⟨hu,hl,hl1,hlK⟩)
    (fun eps he u hu => by
      obtain ⟨_,_,_,_,_,_,_,_,_,_,_,hLower,_⟩ := hStrip eps he
      simpa only [rs,rBelow,χ,V,F,b,q,c,S,lo,v,dite_eq_left he,
        tildeV,epsilonVSeam,epsilonSeam,b0Vchart,Gt36.bondiGamma] using hLower u hu)
    (fun eps he z hz => by
      obtain ⟨_,_,_,hl,hW,_,_,_,_,_,_,_,hOut,_⟩ := hStrip eps he
      let Y := fun w => (r (b eps,V eps w),
        -eps*q*(2-eps)*Real.log |b eps|+Real.log (Ω (b eps,V eps w)),(1-eps)*φ (b eps,V eps w))
      change (rs eps (b eps,z),Real.log (Ωs eps (b eps,z)),φs eps (b eps,z)) = Y z
      simp only [rs,Ωs,φs,dite_eq_left he]
      exact hOut z (show z ∈ Icc (lo eps) (W eps) from ⟨hz.1,hz.2.trans hW.le⟩))
    (fun eps he => by
      obtain ⟨_,_,_,_,_,_,_,_,_,_,hs,_,_,⟨hP,hL,hR,hRows⟩,_,_⟩ := hStrip eps he
      simp only [Ωs,rs,φs,dite_eq_left he]
      refine ⟨hs,?_,hP,hL,hR,?_,?_⟩
      · intro p hp
        have h := hRows p hp
        exact ⟨h.1,h.2.1,h.2.2.1,h.2.2.2.1,h.2.2.2.2.1,h.2.2.2.2.2.1,
          h.2.2.2.2.2.2.1,h.2.2.2.2.2.2.2.1,h.2.2.2.2.2.2.2.2.1,
          h.2.2.2.2.2.2.2.2.2.1,h.2.2.2.2.2.2.2.2.2.2.1,
          h.2.2.2.2.2.2.2.2.2.2.2.1,h.2.2.2.2.2.2.2.2.2.2.2.2.1⟩
      · intro p hp
        have h := hRows p hp
        exact ⟨h.2.2.2.2.2.2.2.1,h.2.2.2.2.2.2.2.2.2.2.1⟩
      · intro p hp
        exact (hRows p hp).2.2.2.2.2.2.2.2.2.2.2.2.2)
  refine ⟨e₁,he₁.1,?_⟩
  intro eps he
  dsimp only
  have heB : eps ∈ Ioo 0 e := ⟨he.1,he.2.trans_le he₁.2⟩
  obtain ⟨dR,hDomain,_,hC2,hC3,hPointwise,hRows⟩ := hRect eps he
  obtain ⟨hMax,hJ,hK,hChart,_,hTrace,hNeg,hO,hOpos,hO0,hORay,_⟩ := h eps heB
  obtain ⟨hu,hbK,hS,hlo,hW,_,_,hF,hKFull,hCover,_,_,hOut,_⟩ := hStrip eps heB
  let X := fun w => (r (b eps,V eps w),
    -eps*q*(2-eps)*Real.log |b eps|+Real.log (Ω (b eps,V eps w)),(1-eps)*φ (b eps,V eps w))
  let XB := fun u => (rs eps (u,0),Real.log (Ωs eps (u,0)),φs eps (u,0))
  have hX (z : ℝ) (hz : z ∈ Icc 0 (W eps)) :
      X z = (outgoingChartField (χ eps heB) (d eps heB).radius (b eps,z),
        Real.log (outgoingChartLapse (Icc (lo eps) (W eps)) (χ eps heB) (d eps heB).lapse (b eps,z)),
        outgoingChartField (χ eps heB) (d eps heB).scalar (b eps,z)) :=
    (hOut z (show z ∈ Icc (lo eps) (W eps) from ⟨hlo.le.trans hz.1,hz.2⟩)).symm
  have hIncoming : (fun u =>
      (outgoingChartField (χ eps heB) (d eps heB).radius (u,0),
       Real.log (outgoingChartLapse (Icc (lo eps) (W eps)) (χ eps heB) (d eps heB).lapse (u,0)),
       outgoingChartField (χ eps heB) (d eps heB).scalar (u,0))) = XB := by
    simp only [XB,rs,Ωs,φs,dite_eq_left heB]
  have glue := exteriorStrip_glue_normalized_rectangle hu hW hlo hV₀ hΛ hF rfl rfl hS hbK hKFull
      (d eps heB) hMax hCover hX
  rw [hIncoming] at glue
  obtain ⟨hNative,hChartDomain,hEq⟩ := glue dR hDomain hC3
  have hΩ : EqOn dR.lapse (outgoingChartLapse (Icc 0 (W eps)) (χ eps heB) (d eps heB).lapse)
      (exteriorRectangle a (b eps) (W eps)) := fun p hp => (hEq p hp).1
  have hr : EqOn dR.radius (outgoingChartField (χ eps heB) (d eps heB).radius)
      (exteriorRectangle a (b eps) (W eps)) := fun p hp => (hEq p hp).2.1
  have hφ : EqOn dR.scalar (outgoingChartField (χ eps heB) (d eps heB).scalar)
      (exteriorRectangle a (b eps) (W eps)) := fun p hp => (hEq p hp).2.2
  exact ⟨K eps heB,J eps heB,O eps heB,G eps heB,XL eps heB,d eps heB,
    hMax,hJ,hK,hChart,hTrace,hNeg,hO,hOpos,hO0,hORay,hu,hbK,hS,hlo,hW,hF,hKFull,hOut,hNative,hChartDomain,
    dR.lapse,dR.radius,dR.scalar,hΩ,hr,hφ,hC2,hC3,hPointwise,hRows⟩

end CriticalCollapse.P66ExtA
