module

public import CriticalCollapse.Proofs.P66ExtA.StandingBootstrap
public import CriticalCollapse.Proofs.P66ExtA.IncomingLowerTrace

@[expose] public section
namespace CriticalCollapse.P66ExtA
open Set Geom LocRi191 C3xCont212 B0 B0ChainB B0x287 NCData Elem
set_option autoImplicit false

/-- Proposition 6.6, TeX L.2795–2808. The uniform full-width
bootstrap on a standing background uses the complete closed-strip
estimates. The incoming B1/B3 estimates are derived from the matched
first-strip radius trace and the negative-width bound before applying
the landed exterior continuation. -/
theorem exteriorRegionEpsilonProposition_bootstrap_from_matched_trace
    (n : ℕ) (hn : 4 ≤ n) {Λ κ C₀ C_I CG A₀ K_W δ₁ δ₂ q : ℝ}
    (hQ : q = b0c n ^ (2 : ℕ)) (hΛ : Λ < 0) (hκ : 0 < κ) (hC₀ : 0 < C₀) (hCG : 1 ≤ CG) (hA₀ : 0 ≤ A₀) (hKW : 0 ≤ K_W)
    (hδ₁ : 0 < δ₁) (hδ₁₂ : δ₁ < δ₂) (hδ₂ : δ₂ < q+1) :
    let CE : ℝ := max (max C₀ (C₀*(κ/2))) 1
    let A : ℝ := max (max CE (4/κ)) 1
    let κJ : ℝ := 128*A^2
    ∃ U C : ℝ, 0 < U ∧ U ≤ 1 ∧ 0 < C ∧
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
  obtain ⟨U,C,hU,hU₁,hC,hBoot⟩ :=
    exteriorRegionEpsilonProposition_bootstrap_on_standing_background
      n hn hQ hΛ hκ hC₀ hCG hCB hδ₁ hδ₁₂ hδ₂
  let U' := min U ((4*CB)⁻¹)
  refine ⟨U',C,lt_min hU (by positivity),(min_le_left _ _).trans hU₁,hC,?_⟩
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

end CriticalCollapse.P66ExtA
