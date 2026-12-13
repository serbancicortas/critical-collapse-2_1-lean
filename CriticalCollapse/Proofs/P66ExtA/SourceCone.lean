module

public import CriticalCollapse.Proofs.P66ExtA.BackgroundPureRows
public import CriticalCollapse.Proofs.P66ExtA.PureSourceTransfer

@[expose] public section
namespace CriticalCollapse.P66ExtA
open Set B0 Elem B0x287 B0ChainB B0ChainA DoubleNull
set_option autoImplicit false

/-- Graph nodes P:exterior-region-epsilon-proposition#cone-data-hypotheses
and #tilde-v-extension-bounds (TeX L2779–2793): unconditional outgoing
source data on the actual background constructed by the landed B0-BG
export. The exact source integral and its inverse are constructed on
[0,V0]. Constants precede the cone; the epsilon threshold follows it.
Every B0-BG source clause is retained on the same background witnesses.
There is no named predecessor hypothesis or input estimate. Closed-edge
derivatives remain within the displayed source intervals. -/
theorem exteriorRegionEpsilonProposition_sourceCone
    (n : ℕ) (hn : 4 ≤ n) (Λ : ℝ) (hΛ : Λ < 0) :
    ∃ UE VE κ C₀ C_I CE : ℝ, 0 < UE ∧ 0 < VE ∧ 0 < κ ∧
      0 < C₀ ∧ 0 < C_I ∧ 1 ≤ CE ∧
    let q := b0c n^2
    let A := max (max CE (4/κ)) 1
    let κJ := 128*A^2
    let K := 38*κJ^3*A^4
    ∃ C > 0, ∀ a V₀ : ℝ, a < 0 → |a| ≤ UE → 0 < V₀ → V₀ ≤ VE →
    ∃ Ω r φ : ℝ × ℝ → ℝ,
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
            C₀ * |p.1| ^ ((j : ℝ) * (b0c n ^ (2 : ℕ) + 1) - 1))))) ∧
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
    (    let β := q+1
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
          CL*w*|b|^(((i : ℝ)+2)*β+1)) ) := by
  obtain ⟨UE,VE,κ,C₀,C_I,CE,hUE,hVE,hκ,hC₀,hCI,hCE,hBG⟩ := backgroundPureRows_source n hn Λ hΛ
  let q := b0c n^2
  let A := max (max CE (4/κ)) 1
  let κJ := 128*A^2
  let K := 38*κJ^3*A^4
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
  refine ⟨UE,VE,κ,C₀,C_I,CE,hUE,hVE,hκ,hC₀,hCI,hCE,C,hC,?_⟩
  intro a V₀ ha haU hV hVE
  obtain ⟨Ω,r,φ,hGlobal,hs,hSlope,hRows⟩ := hBG a V₀ ha haU hV hVE
  let D := Ico a (0 : ℝ) ×ˢ Icc 0 V₀
  have hMap (ε : ℝ) (_hε : ε ∈ Ioo (0 : ℝ) 1) (hab : a < Elem.uEps ε) :
      MapsTo (fun v => (Elem.uEps ε,v)) (Icc (0 : ℝ) V₀) D :=
    fun v hv => ⟨⟨hab.le,Elem.uEps_neg _hε.1⟩,hv⟩
  obtain ⟨δJ,hδJ,hJac⟩ := p66Jac_of_pure_background_rows
    hCE hκ hq hq1 hα ha hV (by norm_num : (0 : ℝ) < 1)
    (lo := fun _ => 0) hs hSlope (fun _ _ => le_rfl) hMap hRows
  obtain ⟨δL,hδL,hCone⟩ := coneData_of_pure_background_rows
    (by linarith : 0 < CE) hκ hq hq1 hα ha hV (by norm_num : (0 : ℝ) < 1)
    (lo := fun _ => 0) hs Subset.rfl hSlope (fun _ _ => le_rfl) hMap hRows
  obtain ⟨δU,hδU,hCut⟩ := cutoff_uniform_threshold (abs_pos.mpr ha.ne)
    (by norm_num : (0 : ℝ) < 1)
  let δ := min 1 (min δJ (min δL δU))
  have hδ : 0 < δ := lt_min (by norm_num) (lt_min hδJ (lt_min hδL hδU.1))
  refine ⟨Ω,r,φ,hGlobal,δ,⟨hδ,min_le_left _ _⟩,?_⟩
  intro ε hε
  have he1 : ε < 1 := hε.2.trans_le (min_le_left _ _)
  have heJ : ε ∈ Ioo 0 δJ := ⟨hε.1,hε.2.trans_le
    ((min_le_right _ _).trans (min_le_left _ _))⟩
  have heL : ε ∈ Ioo 0 δL := ⟨hε.1,hε.2.trans_le
    ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))⟩
  have heU : ε ∈ Ioo 0 δU := ⟨hε.1,hε.2.trans_le
    ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))⟩
  have hab : a < Elem.uEps ε := by
    have hh := (hCut ε heU).2.2
    rw [abs_of_neg ha,abs_of_neg (Elem.uEps_neg hε.1)] at hh
    linarith
  dsimp only
  refine ⟨hab,?_,hCone ε heL⟩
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

end CriticalCollapse.P66ExtA
