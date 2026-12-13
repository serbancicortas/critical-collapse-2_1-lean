module

public import CriticalCollapse.Proofs.P66ExtA.PureSourceTransfer
public import CriticalCollapse.Proofs.P66ExtA.ConeRadiusFourth
public import CriticalCollapse.Proofs.P66ExtA.PerturbedStripCoordinate
public import CriticalCollapse.Proofs.B0ChainC.BackgroundSource

@[expose] public section
namespace CriticalCollapse.P66ExtA

open Set B0 Elem B0x287 B0ChainB DoubleNull BnChainA NCData
open scoped ContDiff
set_option autoImplicit false

/-- Proposition 6.6, TeX L.2779–2793. On every supplied B0 background
with the standing Section 3–5 properties, the exterior source chart
and the prescribed outgoing fields satisfy the quantitative closed-cone
bounds. The background coefficient is fixed before the cone and all
transfer constants are uniform in the perturbation. -/
theorem exteriorRegionEpsilonProposition_outgoing_of_b0_properties
    (n : ℕ) (hn : 4 ≤ n) (Λ κ C₀ C_I : ℝ) (hΛ : Λ < 0) (hκ : 0 < κ) (hC₀ : 0 < C₀) :
    let CE := max (max C₀ (C₀*(κ/2))) 1
    let q := b0c n^2
    let A := max (max CE (4/κ)) 1
    let κJ := 128*A^2
    let K := 38*κJ^3*A^4
    ∃ U > 0, ∃ C > 0, ∃ CR > 0, ∀ a V₀ : ℝ,
    a ∈ Ioo (-U) (0 : ℝ) → V₀ ∈ Ioc (0 : ℝ) 1 →
    ∀ Ω r φ : ℝ × ℝ → ℝ,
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
      partialV (b0D a) (fun q => r (toUV n q)) p = 1 / 2 + (|Λ| / 2) *
        ∫ u' in p.1..p.2, paperLapse n Ω (u',p.2) * r (toUV n (u',p.2)) ∧
      1 / 2 ≤ partialV (b0D a) (fun q => r (toUV n q)) p ∧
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
          |((partialV (regionExt a V₀))^[j] (fun q => Real.log (Ω q))) p| ≤
            C₀ * |p.1| ^ ((j : ℝ) * (b0c n ^ (2 : ℕ) + 1))) ∧
        (∀ j : ℕ, 1 ≤ j → j ≤ 3 →
          |((partialV (regionExt a V₀))^[j - 1]
            (partialU (regionExt a V₀)
              (partialV (regionExt a V₀) (fun q => Real.log (Ω q))))) p| ≤
            C₀ * |p.1| ^ ((j : ℝ) * (b0c n ^ (2 : ℕ) + 1) - 1))))) →
    ∃ δ ∈ Ioc (0 : ℝ) 1, ∀ ε ∈ Ioo 0 δ,
    let b := Elem.uEps ε
    let D := Ico a (0 : ℝ) ×ˢ Icc 0 V₀
    let F := fun v => ∫ t in (0 : ℝ)..v,
      (2*|b|^q/Gt36.bondiGamma D Ω r (b,t))^(ε*(2-ε))
    let W := F V₀
    let V := Function.invFunOn F (Icc (0 : ℝ) V₀)
    a < b ∧
    (ContDiffOn ℝ 4 F (Icc 0 V₀) ∧ ContDiffOn ℝ 4 V (Icc 0 W) ∧
      κJ⁻¹*V₀ ≤ W ∧ W ≤ κJ*V₀ ∧
      MapsTo V (Icc 0 W) (Icc 0 V₀) ∧
      ∀ w ∈ Icc 0 W,
        C⁻¹ ≤ derivWithin V (Icc 0 W) w ∧ derivWithin V (Icc 0 W) w ≤ C ∧
        |iteratedDerivWithin 2 V (Icc 0 W) w| ≤ C*|b|^(q+1) ∧
        |iteratedDerivWithin 3 V (Icc 0 W) w| ≤ C*|b|^(2*(q+1))) ∧
    (let β := q+1
    let shift := -ε*q*(2-ε)*Real.log |b|
    let φL := fun w => (1-ε)*φ (b,V w)
    let ωL := fun w => shift+Real.log (Ω (b,V w))
    let rL := fun w => r (b,V w)
    let CL := 5*K^3*CE
    let ψ := exteriorPsi φL (fun j => iteratedDerivWithin j φL (Icc 0 W) 0)
    ContDiffOn ℝ 3 φL (Icc 0 W) ∧ ContDiffOn ℝ 3 ωL (Icc 0 W) ∧
    ContDiffOn ℝ 4 rL (Icc 0 W) ∧
    ∀ w ∈ Icc 0 W,
      (∀ j ∈ Icc (1 : ℕ) 3, |iteratedDerivWithin j φL (Icc 0 W) w| ≤ CL*|b|^((j : ℝ)*β)) ∧
      (∀ j ∈ Icc (1 : ℕ) 3, |iteratedDerivWithin j ωL (Icc 0 W) w| ≤ CL*|b|^((j : ℝ)*β)) ∧
      (∀ j ∈ Icc (1 : ℕ) 3, |iteratedDerivWithin j rL (Icc 0 W) w| ≤ CL*|b|^((j : ℝ)*β+1)) ∧
      (κ/4)/K*|b|^(β+1) ≤ derivWithin rL (Icc 0 W) w ∧
      derivWithin rL (Icc 0 W) w ≤ K*CE*|b|^(β+1) ∧
      iteratedDerivWithin 2 rL (Icc 0 W) w =
        derivWithin ωL (Icc 0 W) w*derivWithin rL (Icc 0 W) w-
          rL w*(derivWithin φL (Icc 0 W) w)^2 ∧
      (|ψ w| ≤ CL*w^3*|b|^(3*β) ∧
        |derivWithin ψ (Icc 0 W) w| ≤ CL*w^2*|b|^(3*β) ∧
        |iteratedDerivWithin 2 ψ (Icc 0 W) w| ≤ CL*w*|b|^(3*β)) ∧
      (∀ j ≤ 1,
        |iteratedDerivWithin j ωL (Icc 0 W) w-iteratedDerivWithin j ωL (Icc 0 W) 0| ≤
          CL*w*|b|^(((j : ℝ)+1)*β)) ∧
      (∀ i ≤ 1,
        |iteratedDerivWithin (i+1) rL (Icc 0 W) w-iteratedDerivWithin (i+1) rL (Icc 0 W) 0| ≤
          CL*w*|b|^(((i : ℝ)+2)*β+1)) ∧
      (2*C₀)⁻¹*|Real.log (-b)| ≤ |φL w| ∧ |φL w| ≤ C₀*|Real.log (-b)| ∧
      C₀⁻¹*|b|^q ≤ Real.exp (ωL w) ∧ Real.exp (ωL w) ≤ 4*C₀*|b|^q ∧
      |rL w + b/2| ≤ C₀*|b|^(q+2) ∧
      |rL w| ≤ CR*|b| ∧
      |iteratedDerivWithin 4 rL (Icc 0 W) w| ≤ CR*|b|^(4*β+1)) ∧
    (let L := b0VGamma n b
    let Start := b0Vchart n (vCurveEps (b0c n) Λ ε b)
    let Amb := b0P n a V₀
    let Ffull := fun v => ∫ t in (0 : ℝ)..v,
      (2*|b|^q/Gt36.bondiGamma Amb Ω r (b,t))^(ε*(2-ε))
    let Wfull := Ffull V₀
    let Img := Icc (Ffull Start) Wfull
    let Vfull := Function.invFunOn Ffull (Icc Start V₀)
    a < b ∧ L < Start ∧ Start < 0 ∧ Ffull Start < 0 ∧ 0 < Wfull ∧
    Wfull = W ∧ MapsTo (fun v => (b,v)) (Icc Start V₀) Amb ∧
    ContDiffOn ℝ 4 Ffull (Icc Start V₀) ∧ ContDiffOn ℝ 4 Vfull Img ∧
    MapsTo Vfull Img (Icc Start V₀) ∧ RightInvOn Vfull Ffull Img ∧ Vfull 0 = 0 ∧ Vfull Wfull = V₀ ∧
    DoubleNull.IsIncrDiffeoOn 4 Ffull Vfull (Icc 0 V₀) (Icc 0 Wfull) ∧
    EqOn Vfull V (Icc 0 Wfull) ∧
    (∀ j ≤ 4, ∀ w ∈ Icc 0 Wfull,
      iteratedDerivWithin j Vfull Img w = iteratedDerivWithin j V (Icc 0 Wfull) w) ∧
    ContDiffOn ℝ 4 (fun w => r (b,Vfull w)) Img ∧
    ContDiffOn ℝ 3 (fun w => -ε*q*(2-ε)*Real.log |b|+Real.log (Ω (b,Vfull w))) Img ∧
    ContDiffOn ℝ 3 (fun w => (1-ε)*φ (b,Vfull w)) Img ∧
    ∃ O OB R Φ G : ℝ → ℝ,
      ContDiffOn ℝ ∞ O (Ico b 0) ∧ (∀ v ∈ Ico b 0, 0 < O v) ∧ O b = 1 ∧
      (∀ v ∈ Ico b 0, HasDerivWithinAt (fun t => Real.log (O t))
        (Eps290.interiorLapseCoefficient b ε (fun t => r (b,b0Vchart n t))
          (fun t => φ (b,b0Vchart n t)) v) (Ico b 0) v) ∧
      ContDiffOn ℝ 3 OB (Icc (b0VC n Λ b) V₀) ∧
      (∀ v ∈ Icc (b0VC n Λ b) V₀, 0 < OB v) ∧
      OB (b0VC n Λ b) = 2*(n:ℝ)*|b0VC n Λ b|^((2*n-1:ℕ):ℝ)*
        O (GammaCe.inverseOutgoingChart n (b0VC n Λ b)) ∧
      (∀ v ∈ Icc (b0VC n Λ b) V₀, HasDerivWithinAt (fun t => Real.log (OB t))
        (Eps290.exteriorLapseCoefficient (b0VC n Λ b) V₀ ε (fun t => r (b,t))
          (fun t => φ (b,t)) v) (Icc (b0VC n Λ b) V₀) v) ∧
      (∀ v ∈ Ico L 0, G v = 2*(n:ℝ)*|v|^((2*n-1:ℕ):ℝ)*O (GammaCe.inverseOutgoingChart n v)) ∧
      (∀ v ∈ Icc (b0VC n Λ b) V₀, G v = OB v) ∧
      (∀ w ∈ Img, R (Vfull w) = r (b,Vfull w) ∧ Φ (Vfull w) = (1-ε)*φ (b,Vfull w) ∧
        G (Vfull w)/derivWithin Ffull (Icc Start V₀) (Vfull w) = |b|^(-ε*q*(2-ε))*Ω (b,Vfull w))) := by
  intro CE q A κJ K
  have hCE : 1 ≤ CE := le_max_right _ _
  have hCC : C₀ ≤ CE := (le_max_left _ _).trans (le_max_left _ _)
  have hCκ : C₀*(κ/2) ≤ CE := (le_max_right _ _).trans (le_max_left _ _)
  have hCE0 : 0 < CE := zero_lt_one.trans_le hCE
  have hInv : CE⁻¹ ≤ C₀⁻¹ := (inv_le_inv₀ hCE0 hC₀).mpr hCC
  let C := κJ+4*κJ^2*A^2+22*κJ^3*A^4+1
  have hA : 1 ≤ A := le_max_right _ _
  have hA0 : 0 < A := by linarith
  have hJ : 0 < κJ := by dsimp [κJ]; positivity
  have hC : 0 < C := by dsimp [C]; positivity
  have hN2 : 0 ≤ 4*κJ^2*A^2 := by positivity
  have hN3 : 0 ≤ 22*κJ^3*A^4 := by positivity
  have hJC : κJ ≤ C := by dsimp [C]; linarith
  have h2C : 4*κJ^2*A^2 ≤ C := by dsimp [C]; linarith
  have h3C : 22*κJ^3*A^4 ≤ C := by dsimp [C]; linarith
  have hq : 0 ≤ q := sq_nonneg _
  have hq1 : q ≤ 1 := (Elem.b0Par_c_sq_mem n hn).1.2.le
  have hα := (Elem.b0Par_two_sub_alpha n hn).2.1
  let CL := 5*K^3*CE
  let B := C₀+CL+1
  let CR := B+4*B^2+9*B^3
  have hCL : 0 ≤ CL := by dsimp [CL,K,κJ,A]; positivity
  have hB : 0 < B := by dsimp [B]; positivity
  have hQuad : 0 ≤ 4*B^2 := mul_nonneg (by norm_num) (sq_nonneg B)
  have hCube : 0 ≤ 9*B^3 := mul_nonneg (by norm_num) (pow_nonneg hB.le 3)
  have hCR : 0 < CR := by dsimp only [CR]; linarith only [hB,hQuad,hCube]
  have hBCR : B ≤ CR := by dsimp only [CR]; linarith only [hQuad,hCube]
  have hFourthCR : 4*B^2+9*B^3 ≤ CR := by dsimp only [CR]; linarith only [hB]
  obtain ⟨U,hU,hFullChart⟩ := sourceChart_prescribedDatum_from_perturbedSeam n hn Λ hΛ
  refine ⟨U,hU,C,hC,CR,hCR,?_⟩
  intro a V₀ ha₀ hV₁ Ω r φ hBackground
  have ha := ha₀.2
  have hV := hV₁.1
  obtain ⟨hGlobal,_hPhysical,hSlope,_hPositive,_hInitial,_hCI,_hC₀,_hInterior,hExterior⟩ := hBackground
  let E := Ico a (0 : ℝ) ×ˢ Icc 0 V₀
  have hDE : regionExt a V₀ = E := by
    ext p
    simp only [regionExt,E,mem_ofPred_eq,mem_prod,mem_Ico,mem_Icc]
    tauto
  have hED : E ⊆ b0P n a V₀ := by
    intro p hp
    exact ⟨hp.1.1,hp.1.2,(b0Vchart_neg hp.1.2).le.trans hp.2.1,hp.2.2⟩
  have hE : UniqueDiffOn ℝ E := (uniqueDiffOn_Ico a 0).prod (uniqueDiffOn_Icc hV)
  have hsE := Model2.isDoubleNullSolution_mono hGlobal.1 hED hE
  have hSlopeE : ∀ p ∈ E, 0 < partialV E r p := by
    intro p hp
    have hh := hSlope p (hDE ▸ hp)
    rw [hDE] at hh
    exact hh.2.trans_le hh.1
  have hPure : ∀ p ∈ E,
      (∀ j ∈ Icc (1 : ℕ) 3, |((partialV E)^[j] φ) p| ≤ CE*|p.1|^((j : ℝ)*(q+1))) ∧
      |partialV E r p-κ/2*|p.1|^(q+2)| ≤ CE*|p.1|^(q+2)*|p.1|^(2-b0alpha n) ∧
      (∀ i ≤ 4, |((partialV E)^[i] r) p| ≤ CE*|p.1|^((i : ℝ)*(q+1)+1)) ∧
      CE⁻¹*|p.1|^q ≤ Ω p ∧ Ω p ≤ CE*|p.1|^q ∧
      (∀ j ∈ Icc (1 : ℕ) 3,
        |((partialV E)^[j] (fun p => Real.log (Ω p))) p| ≤ CE*|p.1|^((j : ℝ)*(q+1))) := by
    intro p hp
    have hpE : p ∈ E := hp
    obtain ⟨_h1,_h2,_h3,_h4,hφ,_hmφ,_hr,_hru,hrErr,hrDer,_hruB,_hmr,
      hΩL,hΩU,_hΩu,hω,_hmω⟩ := hExterior p (hDE ▸ hpE)
    simp only [hDE] at hφ hrErr hrDer hΩL hΩU hω
    have bound {x t : ℝ} (hh : |x| ≤ C₀*t) (ht : 0 ≤ t) : |x| ≤ CE*t :=
      hh.trans (mul_le_mul_of_nonneg_right hCC ht)
    refine ⟨?_,?_,?_,?_,?_,?_⟩
    · intro j hj
      exact bound (hφ j hj.1 hj.2) (by positivity)
    · calc
        _ ≤ C₀*(|κ/2*|p.1|^(b0c n^2+2)| * |p.1|^(2-b0alpha n)) := hrErr
        _ = (C₀*(κ/2))*|p.1|^(b0c n^2+2)*|p.1|^(2-b0alpha n) := by
          rw [abs_of_nonneg (by positivity : 0 ≤ κ/2*|p.1|^(b0c n^2+2))]
          ring
        _ ≤ CE*|p.1|^(b0c n^2+2)*|p.1|^(2-b0alpha n) := by gcongr
    · intro j hj
      exact bound (hrDer j hj) (by positivity)
    · exact (mul_le_mul_of_nonneg_right hInv (by positivity)).trans hΩL
    · exact hΩU.trans (mul_le_mul_of_nonneg_right hCC (by positivity))
    · intro j hj
      exact bound (hω j hj.1 hj.2) (by positivity)
  let D := Ico a (0 : ℝ) ×ˢ Icc 0 V₀
  have hMap (ε : ℝ) (_hε : ε ∈ Ioo (0 : ℝ) 1) (hab : a < Elem.uEps ε) :
      MapsTo (fun v => (Elem.uEps ε,v)) (Icc (0 : ℝ) V₀) D :=
    fun v hv => ⟨⟨hab.le,Elem.uEps_neg _hε.1⟩,hv⟩
  obtain ⟨δJ,hδJ,hJac⟩ := p66Jac_of_pure_background_rows
    hCE hκ hq hq1 hα ha hV (by norm_num : (0 : ℝ) < 1)
    (lo := fun _ => 0) hsE hSlopeE (fun _ _ => le_rfl) hMap hPure
  obtain ⟨δL,hδL,hCone⟩ := coneData_of_pure_background_rows
    (by linarith : 0 < CE) hκ hq hq1 hα ha hV (by norm_num : (0 : ℝ) < 1)
    (lo := fun _ => 0) hsE Subset.rfl hSlopeE (fun _ _ => le_rfl) hMap hPure
  obtain ⟨δU,hδU,hCut⟩ := cutoff_uniform_threshold (abs_pos.mpr ha.ne)
    (by norm_num : (0 : ℝ) < 1)
  obtain ⟨δF,hδF,hChart⟩ := hFullChart a V₀ ha₀ hV₁
  let δ := min (1/2) (min δJ (min δL (min δU δF)))
  have hδ : 0 < δ := lt_min (by norm_num) (lt_min hδJ (lt_min hδL (lt_min hδU.1 hδF)))
  refine ⟨δ,⟨hδ,(min_le_left _ _).trans (by norm_num)⟩,?_⟩
  intro ε hε
  have heHalf : ε ≤ 1/2 := hε.2.le.trans (min_le_left _ _)
  have he1 : ε < 1 := heHalf.trans_lt (by norm_num)
  have heJ : ε ∈ Ioo 0 δJ := ⟨hε.1,hε.2.trans_le
    ((min_le_right _ _).trans (min_le_left _ _))⟩
  have heL : ε ∈ Ioo 0 δL := ⟨hε.1,hε.2.trans_le
    ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))⟩
  have heU : ε ∈ Ioo 0 δU := ⟨hε.1,hε.2.trans_le
    ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans
      (min_le_left _ _))))⟩
  have heF : ε ∈ Ioo 0 δF := ⟨hε.1,hε.2.trans_le
    ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans
      (min_le_right _ _))))⟩
  have hab : a < Elem.uEps ε := by
    have hh := (hCut ε heU).2.2
    rw [abs_of_neg ha,abs_of_neg (Elem.uEps_neg hε.1)] at hh
    linarith
  have hJacobian :
      let b := uEps ε
      let F := fun v => ∫ t in (0 : ℝ)..v,
        (2*|b|^q/Gt36.bondiGamma D Ω r (b,t))^(ε*(2-ε))
      let W := F V₀
      let V := Function.invFunOn F (Icc (0 : ℝ) V₀)
      ContDiffOn ℝ 4 F (Icc 0 V₀) ∧ ContDiffOn ℝ 4 V (Icc 0 W) ∧
      κJ⁻¹*V₀ ≤ W ∧ W ≤ κJ*V₀ ∧
      MapsTo V (Icc 0 W) (Icc 0 V₀) ∧
      ∀ w ∈ Icc 0 W,
        C⁻¹ ≤ derivWithin V (Icc 0 W) w ∧ derivWithin V (Icc 0 W) w ≤ C ∧
        |iteratedDerivWithin 2 V (Icc 0 W) w| ≤ C*|b|^(q+1) ∧
        |iteratedDerivWithin 3 V (Icc 0 W) w| ≤ C*|b|^(2*(q+1)) := by
    have hj := hJac ε heJ
    dsimp only at hj
    simp only [intervalIntegral.integral_same] at hj
    refine ⟨hj.1,hj.2.1,hj.2.2.1.1,hj.2.2.1.2,hj.2.2.2.1,?_⟩
    intro w hw
    obtain ⟨hl0,hl,hu,hid2,hb2,hid3,hb3⟩ := hj.2.2.2.2 w hw
    refine ⟨((inv_le_inv₀ hC hJ).mpr hJC).trans (hl0.trans hl),hu.trans hJC,?_,?_⟩
    · calc
        _ ≤ 4*ε*κJ^2*A^2*|Elem.uEps ε|^(q+1) := hb2
        _ ≤ 4*1*κJ^2*A^2*|Elem.uEps ε|^(q+1) := by gcongr
        _ = (4*κJ^2*A^2)*|Elem.uEps ε|^(q+1) := by ring
        _ ≤ C*|Elem.uEps ε|^(q+1) := by gcongr
    · calc
        _ ≤ 22*ε*κJ^3*A^4*|Elem.uEps ε|^(2*(q+1)) := hb3
        _ ≤ 22*1*κJ^3*A^4*|Elem.uEps ε|^(2*(q+1)) := by gcongr
        _ = (22*κJ^3*A^4)*|Elem.uEps ε|^(2*(q+1)) := by ring
        _ ≤ C*|Elem.uEps ε|^(2*(q+1)) := by gcongr
  have hJac := hJacobian
  obtain ⟨hφ,hω,hr,hRows⟩ := hCone ε heL
  refine ⟨hab,hJac,⟨hφ,hω,hr,?_⟩,?_⟩
  swap
  · have hPositiveChart :
        bnTildeV n a V₀ Ω r ε = fun v => ∫ t in (0 : ℝ)..v,
          (2*|uEps ε|^q/Gt36.bondiGamma D Ω r (uEps ε,t))^(ε*(2-ε)) := by
      funext v
      simp only [bnTildeV,bnTildeJacobian,Gt36.bondiGamma,hDE] <;> rfl
    have hc := hChart κ Ω r φ hGlobal hSlope ε heF
    dsimp only at hc
    rw [hPositiveChart] at hc
    exact hc
  let b := uEps ε
  let F := fun v => ∫ t in (0 : ℝ)..v,
    (2*|b|^q/Gt36.bondiGamma D Ω r (b,t))^(ε*(2-ε))
  let W := F V₀
  let V := Function.invFunOn F (Icc (0 : ℝ) V₀)
  let S := Icc (0 : ℝ) W
  let shift := -ε*q*(2-ε)*Real.log |b|
  let φL := fun w => (1-ε)*φ (b,V w)
  let ωL := fun w => shift+Real.log (Ω (b,V w))
  let rL := fun w => r (b,V w)
  have hW : 0 < W := (mul_pos (show 0 < κJ⁻¹ by dsimp [κJ,A]; positivity) hV).trans_le hJac.2.2.1
  have hUb : 0 < |b| := abs_pos.mpr (uEps_neg hε.1).ne
  have hq0 : 0 ≤ q := sq_nonneg _
  have hq1 : q ≤ 1 := (Elem.b0Par_c_sq_mem n hn).1.2.le
  have hExp : Real.exp shift = (2 : ℝ)^(q*(2-ε)) := by
    calc
      Real.exp shift = |b|^(-ε*q*(2-ε)) := by
        rw [Real.rpow_def_of_pos hUb]
        congr 1
        dsimp [shift]
        ring
      _ = _ := by
        dsimp [b]
        rw [Elem.bn01_abs_rpow]
        congr 1
        field_simp [hε.1.ne']
  have hExpLo : 1 ≤ Real.exp shift := by
    rw [hExp]
    exact Real.one_le_rpow (by norm_num) (mul_nonneg hq0 (by linarith))
  have hExpHi : Real.exp shift ≤ 4 := by
    rw [hExp,show (4 : ℝ) = (2 : ℝ)^(2 : ℝ) by norm_num]
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    nlinarith [mul_nonneg hq0 hε.1.le]
  have geom (w : ℝ) (hw : w ∈ S) : (b,V w) ∈ regionExt a V₀ := by
    have hv := hJac.2.2.2.2.1 hw
    exact ⟨hab.le,uEps_neg hε.1,hv.1,hv.2⟩
  have rZero (w : ℝ) (hw : w ∈ S) : |rL w| ≤ B*|b| := by
    obtain ⟨_,_,_,_,_,_,_,_,_,hRadius,_⟩ := hExterior (b,V w) (geom w hw)
    have h := hRadius 0 (by omega)
    simp only [Function.iterate_zero,id_eq,Nat.cast_zero,zero_mul,zero_add,Real.rpow_one] at h
    exact h.trans (mul_le_mul_of_nonneg_right (by dsimp [B]; linarith) (abs_nonneg _))
  have ray (w : ℝ) (hw : w ∈ S) :
      iteratedDerivWithin 2 rL S w = derivWithin ωL S w*derivWithin rL S w-
        rL w*(derivWithin φL S w)^2 := (hRows w hw).2.2.2.2.2.1
  have hFourth := coneRadiusFourth_weighted (uniqueDiffOn_Icc hW) hr hω hφ ray hB.le hUb
    (β := q+1) (B := B) (fun w hw => by
      obtain ⟨hs,hl,hr',_⟩ := hRows w hw
      have hCoef : CL ≤ B := by dsimp [B]; linarith
      exact ⟨rZero w hw,
        fun j hj => (hr' j hj).trans (mul_le_mul_of_nonneg_right hCoef (by positivity)),
        fun j hj => (hl j hj).trans (mul_le_mul_of_nonneg_right hCoef (by positivity)),
        fun j hj => (hs j hj).trans (mul_le_mul_of_nonneg_right hCoef (by positivity))⟩)
  intro w hw
  obtain ⟨hP,hO,hR,hL,hU,hRay,hPsi,hIncO,hIncR⟩ := hRows w hw
  obtain ⟨hPhiLo,hPhiHi,_,_,_,_,hRadiusLead,_,_,_,_,_,hLapseLo,hLapseHi,_⟩ :=
    hExterior (b,V w) (geom w hw)
  have hLapsePos : 0 < Ω (b,V w) :=
    (mul_pos (inv_pos.mpr hC₀) (Real.rpow_pos_of_pos hUb q)).trans_le hLapseLo
  have hOexp : Real.exp (ωL w) = Real.exp shift * Ω (b,V w) := by
    dsimp only [ωL]
    rw [Real.exp_add, Real.exp_log hLapsePos]
  have hPabs : |φL w| = (1-ε)*|φ (b,V w)| := by
    dsimp only [φL]
    rw [abs_mul,abs_of_nonneg (by linarith)]
  refine ⟨hP,hO,hR,hL,hU,hRay,hPsi,hIncO,hIncR,?_,?_,?_,?_,hRadiusLead,?_,?_⟩
  · rw [hPabs]
    change (2*C₀)⁻¹*|Real.log (-b)| ≤ (1-ε)*|φ (b,V w)|
    calc
      _ = (1/2)*(C₀⁻¹*|Real.log (-b)|) := by field_simp
      _ ≤ (1/2)*|φ (b,V w)| := mul_le_mul_of_nonneg_left hPhiLo (by norm_num)
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
  · rw [hPabs]
    calc
      _ ≤ 1*|φ (b,V w)| := mul_le_mul_of_nonneg_right (by linarith [hε.1]) (abs_nonneg _)
      _ ≤ _ := by simpa only [one_mul] using hPhiHi
  · rw [hOexp]
    exact hLapseLo.trans (by simpa only [one_mul] using
      mul_le_mul_of_nonneg_right hExpLo hLapsePos.le)
  · rw [hOexp]
    calc
      _ ≤ 4*Ω (b,V w) := mul_le_mul_of_nonneg_right hExpHi hLapsePos.le
      _ ≤ 4*(C₀*|b|^q) := mul_le_mul_of_nonneg_left hLapseHi (by norm_num)
      _ = _ := by ring
  · exact (rZero w hw).trans (mul_le_mul_of_nonneg_right hBCR (abs_nonneg b))
  · exact (hFourth w hw).trans (mul_le_mul_of_nonneg_right hFourthCR
      (Real.rpow_nonneg (abs_nonneg b) (4*(q+1)+1)))

end CriticalCollapse.P66ExtA
