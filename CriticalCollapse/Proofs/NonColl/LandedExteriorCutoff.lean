module

public import CriticalCollapse.Proofs.BnChainA.LandedJacobian
public import CriticalCollapse.Proofs.BnChainB.RadialInterval
public import CriticalCollapse.Proofs.Bnc181.RpLoc
public import CriticalCollapse.Proofs.CovRootB.Kappa
public import Mathlib.Analysis.Calculus.Deriv.MeanValue

@[expose] public section
namespace CriticalCollapse.NonColl

open Set Filter Topology B0 B0x287 B0ChainB BnChainA DoubleNull Elem

/-- Graph nodes BN-10 and D6-CUTOFFS (BRANCH-NEGATIVE L.307–322,
COVERING L.254–277). The radius expansion and lapse upper bound give
the covering lower bound for the extended outgoing coordinate. The
constant is fixed by the background estimates before the cone and
perturbation are chosen. -/
theorem bn10_coveringJacobianLower {n : ℕ} {uIn V₀ κ C ε V : ℝ}
    {Ω r : ℝ × ℝ → ℝ}
    (hκ : 0 < κ) (hC : 0 < C) (hε : 0 < ε) (hε₁ : ε ≤ 1)
    (hΩ : 0 < Ω (uEps ε,V))
    (hΩupper : Ω (uEps ε,V) ≤ C * |uEps ε| ^ (b0c n ^ 2))
    (hrLower : κ / 4 * |uEps ε| ^ (b0c n ^ 2 + 2) ≤
      partialV (regionExt uIn V₀) r (uEps ε,V)) :
    min 1 (κ / (2 * C)) * (4 : ℝ) ^ (-(b0c n ^ 2 + 2)) ≤
      bnTildeJacobian n uIn V₀ Ω r ε V := by
  let x := |uEps ε| ^ (b0c n ^ 2)
  let y := |uEps ε| ^ (b0c n ^ 2 + 2)
  let R := partialV (regionExt uIn V₀) r (uEps ε,V)
  let A := 2 * x * R / (Ω (uEps ε,V) * y)
  have hU : 0 < |uEps ε| := abs_pos.mpr (uEps_neg hε).ne
  have hx : 0 < x := Real.rpow_pos_of_pos hU _
  have hy : 0 < y := Real.rpow_pos_of_pos hU _
  have hR : 0 < R := (mul_pos (by positivity : 0 < κ / 4) hy).trans_le hrLower
  have hA : 0 < A := div_pos (mul_pos (mul_pos (by norm_num) hx) hR) (mul_pos hΩ hy)
  have hAlo : κ / (2 * C) ≤ A := by
    apply (le_div_iff₀ (mul_pos hΩ hy)).mpr
    calc
      κ / (2 * C) * (Ω (uEps ε,V) * y) ≤ κ / (2 * C) * (C * x * y) := by
        gcongr
      _ = 2 * x * (κ / 4 * y) := by field_simp; ring
      _ ≤ 2 * x * R := by gcongr
  have hσ : 0 ≤ ε * (2 - ε) := mul_nonneg hε.le (by linarith)
  have hσ₁ : ε * (2 - ε) ≤ 1 := by nlinarith [sq_nonneg (ε - 1)]
  have hcoef := (min_le_min_left 1 hAlo).trans
    (CovRootB.covKappa_unitPower hA hσ hσ₁).1
  have hscale : (4 : ℝ) ^ (-(b0c n ^ 2 + 2)) ≤
      (2 : ℝ) ^ (-(b0c n ^ 2 + 2) * (2 - ε)) := by
    rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) by norm_num,
      ← Real.rpow_mul (by norm_num)]
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    nlinarith [mul_nonneg (show 0 ≤ b0c n ^ 2 + 2 by positivity) hε.le]
  have hBase : 2 * x / (Ω (uEps ε,V) / R) = A * y := by
    rw [div_div_eq_mul_div]
    dsimp [A]
    field_simp
  unfold bnTildeJacobian
  change _ ≤ (2 * x / (Ω (uEps ε,V) / R)) ^ (ε * (2 - ε))
  rw [hBase, Real.mul_rpow hA.le hy.le]
  rw [show y ^ (ε * (2 - ε)) = (2 : ℝ) ^ (-(b0c n ^ 2 + 2) * (2 - ε)) from by
    dsimp only [y]
    rw [← Real.rpow_mul hU.le, bn10i_cutoff_power hε]]
  exact mul_le_mul hcoef hscale (by positivity) (by positivity)

/-- Graph nodes BN-10 and D6-CUTOFFS (BRANCH-NEGATIVE L.306–322,
COVERING L.254–277). Retain the complete landed background and exterior
chart statements. On those same fields, (V_6 = V_0) gives the prescribed
positive comparison cutoff independently of epsilon. Its half-width
containment follows from the explicit covering lower Jacobian bound.
The background radius gaps follow from the slice derivative on the
full closed exterior interval. -/
theorem bn10_landedExteriorCutoff (n : ℕ) (hn : 4 ≤ n) (Λ : ℝ) (hΛ : Λ < 0) :
    ∃ U Vstar κ C C_I : ℝ,
      0 < U ∧ 0 < Vstar ∧ 0 < κ ∧ 0 < C ∧ 0 < C_I ∧
      ∀ uIn V0 : ℝ, |uIn| ≤ U → uIn < 0 → 0 < V0 → V0 ≤ Vstar →
      ∃ Ω2 r φ : ℝ × ℝ → ℝ,
    (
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
            C * |p.1| ^ ((j : ℝ) * (b0c n ^ (2 : ℕ) + 1) - 1))))) ∧
    ((∃ εStar > 0, ∃ κ₁ > 0, ∃ κ₂ > 0,
      ∀ ε ∈ Ioo 0 εStar, ∀ V ∈ Icc 0 V0,
        HasDerivWithinAt (bnTildeV n uIn V0 Ω2 r ε)
          (bnTildeJacobian n uIn V0 Ω2 r ε V) (Icc 0 V0) V ∧
        κ₁ ≤ derivWithin (bnTildeV n uIn V0 Ω2 r ε) (Icc 0 V0) V ∧
        derivWithin (bnTildeV n uIn V0 Ω2 r ε) (Icc 0 V0) V ≤ κ₂) ∧
    TendstoUniformlyOn
      (fun ε V => derivWithin (bnTildeV n uIn V0 Ω2 r ε) (Icc 0 V0) V)
      (fun _ => (4:ℝ)^(-(b0c n^2+2))) (𝓝[>] 0) (Icc 0 V0) ∧
    Tendsto (fun ε => bnTildeV n uIn V0 Ω2 r ε V0)
      (𝓝[>] 0) (𝓝 ((4:ℝ)^(-(b0c n^2+2))*V0))) ∧
    let κ₁ := min 1 (κ / (2 * C)) * (4 : ℝ) ^ (-(b0c n ^ 2 + 2))
    let Vsharp := min (κ₁ * V0 / 2) V0
    let Vflat := Vsharp / 2
    0 < Vflat ∧ Vflat < Vsharp ∧ Vsharp < V0 ∧
    (∀ u ∈ Ico uIn 0,
      0 < r (u,Vflat) ∧
      (∀ V ∈ Icc Vflat V0,
        κ / 4 * |u| ^ (b0c n ^ 2 + 2) * (V - Vflat) ≤ r (u,V) - r (u,Vflat))) ∧
    ∃ εCap > 0, εCap ≤ 1 ∧
      ∀ ε ∈ Ioo (0 : ℝ) εCap,
        2 * Vsharp ≤ bnTildeV n uIn V0 Ω2 r ε V0 ∧
        ∀ V ∈ Icc 0 V0,
          κ₁ ≤ derivWithin (bnTildeV n uIn V0 Ω2 r ε) (Icc 0 V0) V := by
  obtain ⟨U,Vstar,κ,C,C_I,hU,hVstar,hκ,hC,hCI,provide⟩ := bn10i_source n hn Λ hΛ
  refine ⟨U,Vstar,κ,C,C_I,hU,hVstar,hκ,hC,hCI,?_⟩
  intro uIn V0 huBound huIn hV0 hV0Bound
  obtain ⟨Ω2,r,φ,hBG,hChart⟩ := provide uIn V0 huBound huIn hV0 hV0Bound
  refine ⟨Ω2,r,φ,hBG,hChart,?_⟩
  obtain ⟨hSol,-,hExt,hRpos,-,-,-,-,hRows⟩ := hBG
  let κ₁ := min 1 (κ / (2 * C)) * (4 : ℝ) ^ (-(b0c n ^ 2 + 2))
  let Vsharp := min (κ₁ * V0 / 2) V0
  have hk₁ : 0 < κ₁ := by dsimp [κ₁]; positivity
  have hk₁le : κ₁ ≤ 1 := by
    have hp : (4 : ℝ) ^ (-(b0c n ^ 2 + 2)) ≤ 1 := by
      simpa only [Real.rpow_zero] using Real.rpow_le_rpow_of_exponent_le
        (by norm_num : (1 : ℝ) ≤ 4) (by nlinarith [sq_nonneg (b0c n)] :
          -(b0c n ^ 2 + 2) ≤ (0 : ℝ))
    simpa only [one_mul] using mul_le_mul (min_le_left 1 (κ / (2 * C))) hp
      (by positivity) (by norm_num : (0 : ℝ) ≤ 1)
  have hsharp : 0 < Vsharp := lt_min (by positivity) hV0
  have hsharpV : Vsharp < V0 := by
    exact (min_le_left _ _).trans_lt (by nlinarith [mul_le_mul_of_nonneg_right hk₁le hV0.le])
  have hEsub : regionExt uIn V0 ⊆ b0P n uIn V0 := fun _ hp =>
    ⟨hp.1,hp.2.1,(b0Vchart_neg (n := n) hp.2.1).le.trans hp.2.2.1,hp.2.2.2⟩
  refine ⟨by positivity,by linarith, hsharpV, ?_, ?_⟩
  · intro u hu
    have hVflat : Vsharp / 2 ∈ Icc (0 : ℝ) V0 := ⟨by positivity,by linarith⟩
    have h := hRpos.2 (u,Vsharp / 2) ⟨hu.1,hu.2,hVflat.1,hVflat.2⟩
    refine ⟨h.2.2.trans_le (h.2.1.trans h.1),?_⟩
    have hMap : MapsTo (fun V : ℝ => (u,V)) (Icc 0 V0) (regionExt uIn V0) :=
      fun V hV => ⟨hu.1,hu.2,hV.1,hV.2⟩
    have hRadius : ContDiffOn ℝ 4 r (regionExt uIn V0) := hSol.1.2.2.2.1.mono hEsub
    have hLine : ContDiffOn ℝ 1 (fun V : ℝ => (u,V)) (Icc 0 V0) := by fun_prop
    have hSlice := (hRadius.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 4)).comp hLine hMap
    have hExpansion (V : ℝ) (hV : V ∈ Icc 0 V0) :
        κ / 4 * |u| ^ (b0c n ^ 2 + 2) ≤
          derivWithin (fun w => r (u,w)) (Icc 0 V0) V := by
      have hd := Bnc181.hasDerivWithinAt_slice_v
        (hRadius.differentiableOn (by norm_num) _ (hMap hV)) hMap
      rw [hd.derivWithin (uniqueDiffOn_Icc hV0 V hV)]
      exact (hExt _ (hMap hV)).1
    intro V hV
    exact BnChainB.bn10_background_gap hV0 hSlice hExpansion
      hVflat ⟨hVflat.1.trans hV.1,hV.2⟩ hV.1
  have hconeEvent : ∀ᶠ ε : ℝ in 𝓝[>] 0, uEps ε ∈ Ico uIn 0 := by
    have h := (bn01_tendsto_zero.mono_right nhdsWithin_le_nhds).eventually
      (eventually_gt_nhds huIn)
    filter_upwards [h,self_mem_nhdsWithin] with ε he hε
    exact ⟨he.le,uEps_neg hε⟩
  obtain ⟨ε₀,hε₀,hcone⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hconeEvent
  obtain ⟨εJ,hεJ,_,_,_,_,hDerivative⟩ := hChart.1
  let εCap := min 1 (min ε₀ εJ)
  refine ⟨εCap,lt_min one_pos (lt_min hε₀ hεJ),min_le_left _ _,?_⟩
  intro ε hε
  have hε₁ : ε ≤ 1 := hε.2.le.trans (min_le_left _ _)
  have hε₀' : ε ∈ Ioo 0 ε₀ := ⟨hε.1,
    hε.2.trans_le ((min_le_right _ _).trans (min_le_left _ _))⟩
  have hεJ' : ε ∈ Ioo 0 εJ := ⟨hε.1,
    hε.2.trans_le ((min_le_right _ _).trans (min_le_right _ _))⟩
  let T := bnTildeV n uIn V0 Ω2 r ε
  have hD : DifferentiableOn ℝ T (Icc 0 V0) := fun V hV =>
    (hDerivative ε hεJ' V hV).1.differentiableWithinAt
  have hLower (V : ℝ) (hV : V ∈ Icc 0 V0) : κ₁ ≤ derivWithin T (Icc 0 V0) V := by
    have hu := hcone hε₀'
    have hp : (uEps ε,V) ∈ regionExt uIn V0 := ⟨hu.1,hu.2,hV.1,hV.2⟩
    rw [(hDerivative ε hεJ' V hV).1.derivWithin (uniqueDiffOn_Icc hV0 V hV)]
    rcases hRows _ hp with ⟨-,-,-,-,-,-,-,-,-,-,-,-,-,hΩupper,-⟩
    exact bn10_coveringJacobianLower hκ hC hε.1 hε₁
      (hSol.1.2.2.2.2.2.1 _ (hEsub hp)) hΩupper (hExt _ hp).1
  refine ⟨?_, hLower⟩
  have hInterior : ∀ V ∈ interior (Icc (0 : ℝ) V0), κ₁ ≤ deriv T V := by
    intro V hV
    rw [← derivWithin_of_mem_nhds (mem_interior_iff_mem_nhds.mp hV)]
    exact hLower V (interior_subset hV)
  have hWidth := (convex_Icc 0 V0).mul_sub_le_image_sub_of_le_deriv
    hD.continuousOn (hD.mono interior_subset) hInterior
    0 ⟨le_rfl,hV0.le⟩ V0 ⟨hV0.le,le_rfl⟩ hV0.le
  have hZero : T 0 = 0 := by simp [T,bnTildeV]
  rw [sub_zero,hZero,sub_zero] at hWidth
  linarith [min_le_left (κ₁ * V0 / 2) V0]

end CriticalCollapse.NonColl
