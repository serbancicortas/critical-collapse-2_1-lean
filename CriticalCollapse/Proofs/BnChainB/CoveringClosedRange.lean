module

public import CriticalCollapse.Proofs.BnChainA.JacobianChart
public import CriticalCollapse.Proofs.CovRootB.IntegralCoordinate
public import CriticalCollapse.Proofs.BnChainA.ChartDiffeomorphism

@[expose] public section
namespace CriticalCollapse.BnChainB
open Set Filter Topology B0 B0x287 B0ChainB DoubleNull Elem BnChainA

/-- Graph node BN-10 (BRANCH-NEGATIVE L.306–326, COVERING §4.3).
For fixed background constants choose the cone smallness before choosing
the cone and epsilon. The positive covering Jacobian bounds then hold on
the entire closed-at-the-top epsilon range, including at the endpoint. -/
theorem bn10_covering_closed_range {n : ℕ} (hn : 4 ≤ n)
    (κ C : ℝ) (hκ : 0 < κ) (hC : 0 < C) :
    ∃ U > 0, ∀ {Λ C_I uIn V0 : ℝ}, |uIn| ≤ U → uIn < 0 → 0 < V0 →
    ∀ (Ω2 r φ : ℝ × ℝ → ℝ),
    ∀ (_hB0Bg :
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
            C * |p.1| ^ ((j : ℝ) * (b0c n ^ (2 : ℕ) + 1) - 1))))),
    let k₁ := min 1 (κ/(2*C))*(4 : ℝ)^(-(b0c n^2+2))
    let k₂ := max 1 (2*κ*C)*(2 : ℝ)^(-(b0c n^2+2))
    let Vsharp := min (k₁ * V0 / 2) V0
    ∀ ε ∈ Ioc 0 (min 1 (eps1 uIn)),
      (∀ V ∈ Icc 0 V0,
        k₁ ≤ derivWithin (bnTildeV n uIn V0 Ω2 r ε) (Icc 0 V0) V ∧
        derivWithin (bnTildeV n uIn V0 Ω2 r ε) (Icc 0 V0) V ≤ k₂) ∧
      2 * Vsharp ≤ bnTildeV n uIn V0 Ω2 r ε V0 := by
  let β := 2 - b0alpha n
  have hβ : 0 < β := (b0Par_two_sub_alpha n hn).2.1
  let Urel := (1/C)^(1/β)
  have hUrel : 0 < Urel := Real.rpow_pos_of_pos (one_div_pos.mpr hC) _
  refine ⟨min (1/2) Urel,lt_min (by norm_num) hUrel,?_⟩
  intro Λ C_I uIn V0 huSize huIn hV0 Ω2 r φ hBG
  dsimp only
  have hu1 : -1 < uIn := by
    have h := huSize.trans (min_le_left (1/2) Urel)
    rw [abs_of_neg huIn] at h
    linarith
  have hClose {ε : ℝ} (hε : ε ∈ Ioc 0 (min 1 (eps1 uIn))) :
      uEps ε ∈ Ico uIn 0 :=
    CovRootB.covKappa_closedCone huIn hu1 hε.1 (hε.2.trans (min_le_right _ _))
  have hRows := hBG.2.2.2.2.2.2.2.2
  have hExt := hBG.2.2.1
  have hSol := hBG.1.1
  have hSub : regionExt uIn V0 ⊆ b0P n uIn V0 := fun p hp =>
    ⟨hp.1,hp.2.1,(b0Vchart_neg (n := n) hp.2.1).le.trans hp.2.2.1,hp.2.2.2⟩
  have hΩ := hSol.2.2.1.mono hSub
  have hr := hSol.2.2.2.1.mono hSub
  have hPoint {ε V : ℝ} (hε : ε ∈ Ioc 0 (min 1 (eps1 uIn))) (hV : V ∈ Icc 0 V0) :
      (uEps ε,V) ∈ regionExt uIn V0 := ⟨(hClose hε).1,(hClose hε).2,hV⟩
  have hPositiveΩ {ε : ℝ} (hε : ε ∈ Ioc 0 (min 1 (eps1 uIn))) :
      ∀ V ∈ Icc 0 V0, 0 < Ω2 (uEps ε,V) :=
    fun _ hV => hSol.2.2.2.2.2.1 _ (hSub (hPoint hε hV))
  have hPositiveR {ε : ℝ} (hε : ε ∈ Ioc 0 (min 1 (eps1 uIn))) :
      ∀ V ∈ Icc 0 V0, 0 < partialV (regionExt uIn V0) r (uEps ε,V) :=
    fun _ hV => (hExt _ (hPoint hε hV)).2.trans_le (hExt _ (hPoint hε hV)).1
  have bounds := CovRootB.covKappa_of_inputs (c := b0c n) (V0 := V0) (epsBar := min 1 (eps1 uIn))
    (fun ε V => Ω2 (uEps ε,V))
    (fun ε V => partialV (regionExt uIn V0) r (uEps ε,V))
    (bnTildeV n uIn V0 Ω2 r) hC hκ (min_le_left _ _) ?_ ?_
  · intro ε hε
    have hDiff := (bnc02_tildeV_C4_diffeomorphism (n := n) hV0 hε.1 (hClose hε) hΩ hr
      (hPositiveΩ hε) (hPositiveR hε)).2
    have hWidth := CovRootB.covKappa_widths_of_inputs (bnTildeV n uIn V0 Ω2 r ε)
      hκ hC hV0 hV0 ⟨hDiff.contDiffOn.of_le (by norm_num),by simp [bnTildeV]⟩ (bounds ε hε)
    exact ⟨bounds ε hε,hWidth.2.2.2.2.2.1⟩
  · intro ε hε V hV
    have hp := hPoint hε hV
    rcases hRows _ hp with ⟨-,-,-,-,-,-,-,-,hH7,-,-,-,hOl,hOu,-⟩
    have hAbs : |uEps ε| ≤ |uIn| := by
      rw [abs_of_neg (hClose hε).2,abs_of_neg huIn]
      linarith [(hClose hε).1]
    have hPow := Real.rpow_le_rpow (abs_nonneg (uEps ε))
      (hAbs.trans (huSize.trans (min_le_right (1/2) Urel))) hβ.le
    have hEq : Urel^β = 1/C := by
      simpa only [Urel,one_div] using
        (Real.rpow_inv_rpow (show 0 ≤ (1/C : ℝ) from (one_div_pos.mpr hC).le) hβ.ne')
    have hWeight : C*|uEps ε|^β ≤ 1 := by
      rw [hEq] at hPow
      exact (mul_le_mul_of_nonneg_left hPow hC.le).trans_eq (by field_simp)
    have hBase : 0 ≤ κ/2*|uEps ε|^(b0c n^2+2) := by positivity
    rw [abs_of_nonneg hBase] at hH7
    have hError := mul_le_mul_of_nonneg_right hWeight hBase
    have hUpper : partialV (regionExt uIn V0) r (uEps ε,V) ≤ κ*|uEps ε|^(b0c n^2+2) := by
      change |partialV (regionExt uIn V0) r (uEps ε,V)-κ/2*|uEps ε|^(b0c n^2+2)| ≤
        C*(κ/2*|uEps ε|^(b0c n^2+2)*|uEps ε|^β) at hH7
      nlinarith only [hError,(abs_le.mp hH7).2]
    simpa only [abs_uEps,neg_div] using
      And.intro (And.intro hOl hOu) (And.intro (hExt _ hp).1 hUpper)
  · intro ε hε V hV
    rw [(bn10i_coordinate_derivative hV0 (hClose hε) hΩ hr
      (hPositiveΩ hε) (hPositiveR hε) V hV).2]
    simp only [bnTildeJacobian,div_div_eq_mul_div,abs_uEps,neg_div]

end CriticalCollapse.BnChainB
