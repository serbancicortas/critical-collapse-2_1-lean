module

public import CriticalCollapse.Proofs.Gc229.Root
public import CriticalCollapse.Proofs.Cext206.UniformTwo
public import CriticalCollapse.Proofs.Cext206.ConeTwo
public import CriticalCollapse.Proofs.Gc226.ConeBarThird
public import CriticalCollapse.Proofs.Gc226.GcD

public import CriticalCollapse.Proofs.Near256.Conversion
public import CriticalCollapse.Proofs.Near256.Facts
public import CriticalCollapse.Proofs.Near256.ConeHolder

@[expose] public section

/-!
# CTX-NEAR, level two: the near-triangle estimate

The source is CTX-NEAR (L.726-744). This file assembles the level-two estimate
`top₂(B_near) ≤ C_T^{(2)}(K,C_P1)(1 + 𝒯₂(τ-ε) + top₂(B_far))` using
CTX-GC (`Gc229.ctxGc_gaugeConversion`, clauses (a)-(c)), CTX-MT1/CTX-L1 (through the normalised applications `Cext206.ctxNear_uniform_levelOne`), CTX-MT2
(`Cext206.ctxNear_levelTwo_of_model`), CTX-PERS#step0 (through `Cext206.ctxNear_normalized_inputs`)
and the sup part of the barred cone term (`Gc226.coneBar_third_le_topCn`). The argument absorbs the term
proportional to the normalised level-two bound.

The theorem takes two intermediate steps in the proof of CTX-NEAR as explicit premises:
* `hseg`: the first displayed conclusion of CTX-NEAR (L.728-731): the cone-segment estimate
  `‖d‖_𝒴 + |∂_v³r(u₁,·)| + [∂_v³r(u₁,·)]_β ≤ C(K)(1 + 𝒯₂(τ-ε) + top₂(B_far))`, which the source
  proves by INV′/CTX-INV1 chaining and GLUE on the segment `{u₁}×[u₁,τ]`;
* `hbar`: the Hölder half of the bound `[∂_v̄³r̄(u₁,·)]_β ≤ C(T^cn + Z₂^cn)` of L.744 (the sup
  half is `Gc226.coneBar_third_le_topCn`).
-/

namespace CriticalCollapse.Near256

open Set CentreExt CextO CextO2 CtxGs187 Ctx202 CtxSmall3 CtxSmall Loc4 Loc4b DoubleNull
open ReadyD179 ZClass Znorm186 GtCt14 Loc4Tame157 BdBondi Cext206 Flat
open _root_.CriticalCollapse.Inv
open Near250
open scoped ENNReal

/-- Graph node CTX-NEAR, level 2, conditional on the two intermediate
obligations `hseg` (the cone-segment estimate, L.728-731) and `hbar` (the Hölder half of
`[∂_v̄³r̄(u₁,·)]_β ≤ C(T^cn + Z₂^cn)`, L.744): in the §2.7 setting (development with `Λ < 0`,
`|Λ| = L`, `a ≤ 2R`, initial datum in `𝒴` with norm `≤ M`, (K) on `Δ(0,a)`), for `0 < ε`,
`3ε < τ < a`, `u₁ = τ-3ε`, `B_near = Δ(u₁,τ)`: if `top₂(B_near) < ∞`, the level-one bound
`top₁ ≤ C_P1` holds (on `B_near`; implied by `𝒯₁(τ) ≤ C_P1`), `3ε ≤ c·δ_M1(𝔨_K)`,
`3ε ≤ c·δ_M2(𝔨_K,𝔷₁)` and `C(3ε)^{1-β}·4(1+C_A)C_𝒜 ≤ 1/2`, then
`top₂(B_near) ≤ C_T(1 + 𝒯₂(τ-ε) + top₂(B_far))`. The constants `c, C, 𝔷₁, C_T` depend only on
`(K, M, a, |Λ|, α, C_P1)` ( scope) and are chosen before `Λ`, the development, the fields,
`τ` and `ε`; `𝔷₁` is the uniform level-one cap of L.742-743. -/
theorem ctxNear_levelTwo_of_inputs (K M a L α C_P1 : ℝ)
    (hK : 1 ≤ K) (hM : 0 ≤ M) (ha : 0 < a) (hα : 1/2 < α ∧ α < 1) (hP : 0 ≤ C_P1)
    (hseg : ∃ C₀ : ℝ, 0 < C₀ ∧
      ∀ (Λ R τ ε : ℝ) (d : ℝ → ℝ) (D : Set (ℝ × ℝ)) (Ω r φ : ℝ × ℝ → ℝ),
        Λ < 0 → |Λ| = L → a ≤ 2*R → 0 < ε → 3*ε < τ → τ < a →
        IsDevelopment 2 Λ R d D Ω r φ → YClass.MemY α R d → YClass.yNorm α R d ≤ M →
        centreTriangle 0 a \ {(a,a)} ⊆ D → LowerBounds K (lowerRegion a D) D Ω r φ →
        coneYSize α (3*ε) (modelConeData φ (τ-3*ε)) +
          supNorm1 (Icc (τ-3*ε) τ)
            (iteratedDerivWithin 3 (fun v => r (τ-3*ε,v)) (Icc (τ-3*ε) τ)) +
          holderSemi1 (α-1/2) (Icc (τ-3*ε) τ)
            (iteratedDerivWithin 3 (fun v => r (τ-3*ε,v)) (Icc (τ-3*ε) τ)) ≤
          ENNReal.ofReal C₀ * (1 + truncatedTopTwo α (τ-ε) Ω r φ +
            modelTopTwo α (farBand ε τ) Ω r φ))
    (hbar : ∃ C₁ : ℝ, 0 < C₁ ∧
      ∀ (Λ R : ℝ) (d : ℝ → ℝ) (D : Set (ℝ × ℝ)) (Ω r φ : ℝ × ℝ → ℝ) (u₁ ℓ : ℝ),
        Λ < 0 → |Λ| = L → IsDevelopment 2 Λ R d D Ω r φ →
        LowerBounds K (lowerRegion a D) D Ω r φ →
        0 < ℓ → ℓ ≤ 1 → centreTriangle u₁ (u₁+ℓ) ⊆ lowerRegion a D →
        holderSemi1 (α-1/2) (Icc u₁ (u₁+cnConeLength r u₁ ℓ))
          (iteratedDerivWithin 3 (fun vb => cnField r u₁ ℓ r (u₁,vb))
            (Icc u₁ (u₁+cnConeLength r u₁ ℓ))) ≤
          ENNReal.ofReal C₁ * (1 + ENNReal.ofReal (topCn Ω r φ u₁ ℓ) + zTwoCn α Ω r φ u₁ ℓ)) :
    ∃ c C z₁ C_T : ℝ, 0 < c ∧ 0 < C ∧ 0 ≤ z₁ ∧ 0 < C_T ∧
    ∀ (Λ R τ ε : ℝ) (d : ℝ → ℝ) (D : Set (ℝ × ℝ)) (Ω r φ : ℝ × ℝ → ℝ),
      Λ < 0 → |Λ| = L → a ≤ 2*R → 0 < ε → 3*ε < τ → τ < a →
      IsDevelopment 2 Λ R d D Ω r φ → YClass.MemY α R d → YClass.yNorm α R d ≤ M →
      centreTriangle 0 a \ {(a,a)} ⊆ D → LowerBounds K (lowerRegion a D) D Ω r φ →
      modelTopTwo α (nearTriangle ε τ) Ω r φ < ⊤ →
      modelTopOne α (nearTriangle ε τ) Ω r φ ≤ ENNReal.ofReal C_P1 →
      3*ε ≤ c * deltaM1 α (kappaWitness K |geometryBound K a L| L) →
      3*ε ≤ c * mt2Delta (α-1/2) (cA α) (4+gtCtAb2Ca α+gtCtAb2CM α)
        (kappaWitness K |geometryBound K a L| L) z₁ →
      C * (3*ε)^(1-(α-1/2)) * (4*(1+cA α)*(4+gtCtAb2Ca α+gtCtAb2CM α)) ≤ 1/2 →
      modelTopTwo α (nearTriangle ε τ) Ω r φ ≤
        ENNReal.ofReal C_T * (1 + truncatedTopTwo α (τ-ε) Ω r φ +
          modelTopTwo α (farBand ε τ) Ω r φ) := by
  obtain ⟨C₀, hC₀, hsegf⟩ := hseg
  obtain ⟨C₁, hC₁, hbarf⟩ := hbar
  obtain ⟨c, C, -, hC, hGC⟩ :=
    Gc229.ctxGc_gaugeConversion K a L α (by linarith) ha.le hα.1 hα.2
  obtain ⟨z₁, hz₁, hOne⟩ := ctxNear_uniform_levelOne K M a α L C_P1 hK hM ha.le hP hα
  obtain ⟨hCa, hCM⟩ := Mt2Fix201.ab2_constants_nonneg hα.1
  have hcA : 0 < cA α := by
    have : 0 < 1-α := by linarith [hα.2]
    unfold cA; positivity
  set k := kappaWitness K |geometryBound K a L| L with hk
  have hk1 : 1 ≤ k := le_max_left _ _
  have hk0 : 0 ≤ k := by linarith
  set A₂ := 2*(1+cA α)*(4+gtCtAb2Ca α+gtCtAb2CM α) with hA₂
  have hA₂0 : 0 < A₂ := by positivity
  set B₁ := 2*A₂*C + 15*k^5 + 2 with hB₁
  set B₂ := 2*B₁ + 30*k^5 with hB₂
  set B₃ := C*(1 + B₂ + B₁ + 2*C*(3 + B₂ + C₁*(1+B₂+B₁))) with hB₃
  have hB₁0 : 0 ≤ B₁ := by positivity
  have hB₂0 : 0 ≤ B₂ := by positivity
  have hB₃0 : 0 < B₃ := by positivity
  have hCT : 0 < B₃*(1+C₀) := by positivity
  refine ⟨1/(2*K), C, z₁, B₃*(1+C₀), by positivity, hC, hz₁, hCT, ?_⟩
  intro Λ R τ ε d D Ω r φ hΛ hL haR hε hτ3 hτa hdev hd hdNorm hfill hb hfin hTop hw1 hw2 habs
  set u₁ := τ - 3*ε with hu₁
  set ℓ := 3*ε with hℓdef
  have hsum : u₁ + ℓ = τ := by rw [hu₁]; ring
  have hℓ : 0 < ℓ := by rw [hℓdef]; linarith
  have hK0 : 0 < K := by linarith
  have h2K : 2*K*(1/(2*K)) = 1 := mul_one_div_cancel (by positivity)
  -- width thresholds
  have hwM2 : 2*K*ℓ ≤ mt2Delta (α-1/2) (cA α) (4+gtCtAb2Ca α+gtCtAb2CM α) k z₁ := by
    have h := mul_le_mul_of_nonneg_left hw2 (by positivity : (0:ℝ) ≤ 2*K)
    rw [← mul_assoc (2*K) (1/(2*K)), h2K, one_mul] at h
    exact h
  have hwM1 : 2*K*ℓ ≤ deltaM1 α k := by
    have h := mul_le_mul_of_nonneg_left hw1 (by positivity : (0:ℝ) ≤ 2*K)
    rw [← mul_assoc (2*K) (1/(2*K)), h2K, one_mul] at h
    exact h
  have hM1le1 : deltaM1 α k ≤ 1 := by
    unfold deltaM1
    exact (min_le_left _ _).trans (min_le_left _ _)
  have hwM1' : 2*K*ℓ ≤ min 1 (deltaM1 α k) := le_min (hwM1.trans hM1le1) hwM1
  have hℓ1 : ℓ ≤ 1 := by
    nlinarith [hwM1.trans hM1le1, mul_nonneg (sub_nonneg.2 hK) hℓ.le]
  -- geometry
  have hsub : centreTriangle u₁ (u₁+ℓ) ⊆ lowerRegion a D := by
    intro p hp
    apply truncatedTriangle_subset_lowerRegion hdev hfill hτa
    exact ⟨by linarith [hp.1], hp.2.1, by linarith [hp.2.2]⟩
  have hsubD : centreTriangle u₁ (u₁+ℓ) ⊆ D := fun p hp => (hsub hp).2.2.2
  have hnear : nearTriangle ε τ = centreTriangle u₁ (u₁+ℓ) := by
    rw [hsum]; rfl
  rw [hnear] at hfin hTop ⊢
  have hfin' : CextO.topTwo α (rhoTDomain (centreTriangle u₁ (u₁+ℓ)))
      (pullbackRhoT (fun p => Real.log (Ω p))) (pullbackRhoT r) (pullbackRhoT φ) < ⊤ := hfin
  have hTop' : topOne α (rhoTDomain (centreTriangle u₁ (u₁+ℓ)))
      (pullbackRhoT (fun p => Real.log (Ω p))) (pullbackRhoT r) (pullbackRhoT φ) ≤
      ENNReal.ofReal C_P1 := hTop
  -- level-one cap and MT2 in the centre-normalised gauge
  have hz := hOne Λ R d D Ω r φ u₁ ℓ hΛ hL hdev hb hd hdNorm hℓ hℓ1 hsub hTop' hwM1'
  have hwM2' : 2*K*ℓ ≤ mt2Delta (α-1/2) (cA α) (4+gtCtAb2Ca α+gtCtAb2CM α)
      (kappaWitness K |geometryBound K a (|Λ|)| |Λ|) z₁ := by rw [hL]; exact hwM2
  obtain ⟨hMa, hMb, hZ2fin, hmemY, hbarS⟩ :=
    ctxNear_levelTwo_facts hΛ ha.le hα hdev hb hℓ hℓ1 hsub hfin' hz hwM2'
  rw [hL] at hMb
  -- CTX-GC clauses
  obtain ⟨⟨-, -, -, hΨ3⟩, ⟨-, hb2⟩, ⟨-, hc2⟩, -⟩ :=
    hGC Λ R d D Ω r φ u₁ ℓ hΛ hL hdev hb hℓ hℓ1 hsub
  -- the segment estimate
  have hsegI := hsegf Λ R τ ε d D Ω r φ hΛ hL haR hε hτ3 hτa hdev hd hdNorm hfill hb
  rw [← hℓdef, ← hu₁] at hsegI
  rw [hsum] at hc2 hΨ3 hb2 ⊢
  -- the barred cone terms
  have hbarI := hbarf Λ R d D Ω r φ u₁ ℓ hΛ hL hdev hb hℓ hℓ1 hsub
  obtain ⟨Scn, hScn⟩ : ∃ Scn : ℝ, Scn =
      (fC2Norm u₁ (cnConeLength r u₁ ℓ) (fun t => cnField r u₁ ℓ φ (t,t)) +
        etaJ u₁ (cnConeLength r u₁ ℓ) α 2 (fun t => cnField r u₁ ℓ φ (t,t))) +
        (zTwoCn α Ω r φ u₁ ℓ).toReal := ⟨_, rfl⟩
  have hF0 := fC2Norm_nonneg u₁ (cnConeLength r u₁ ℓ) (fun t => cnField r u₁ ℓ φ (t,t))
  have hη0 : 0 ≤ etaJ u₁ (cnConeLength r u₁ ℓ) α 2 (fun t => cnField r u₁ ℓ φ (t,t)) :=
    ENNReal.toReal_nonneg
  have hScn0 : 0 ≤ Scn := by
    rw [hScn]; exact add_nonneg (add_nonneg hF0 hη0) ENNReal.toReal_nonneg
  have hzScn : (zTwoCn α Ω r φ u₁ ℓ).toReal ≤ Scn := by
    rw [hScn]; exact le_add_of_nonneg_left (add_nonneg hF0 hη0)
  have hMa' : Scn ≤ A₂ * YClass.yNorm α (cnConeLength r u₁ ℓ) (cnConeData r φ u₁ ℓ) + 1 := by
    rw [hScn, hA₂]; exact hMa
  have hMb' : topCn Ω r φ u₁ ℓ ≤ 2*Scn + 30*k^5 := by
    rw [hScn, hk]; exact hMb
  have hθ : A₂*C*ℓ^(1-(α-1/2))*2 ≤ 1/2 := by
    rw [hA₂]
    nlinarith only [habs]
  have hc' : ENNReal.ofReal (YClass.yNorm α (cnConeLength r u₁ ℓ) (cnConeData r φ u₁ ℓ)) ≤
      ENNReal.ofReal C * (1 + coneYSize α ℓ (modelConeData φ u₁) +
        supNorm1 (Icc u₁ τ) (iteratedDerivWithin 3 (fun v => r (u₁,v)) (Icc u₁ τ))) +
      ENNReal.ofReal C * ENNReal.ofReal (ℓ^(1-(α-1/2))*topCn Ω r φ u₁ ℓ) := by
    rw [← coneYSize_eq hmemY]; exact hc2
  have hW1 : (1:ℝ≥0∞) ≤ 1 + truncatedTopTwo α (τ-ε) Ω r φ + modelTopTwo α (farBand ε τ) Ω r φ :=
    le_self_add.trans le_self_add
  exact ctxNear_levelTwo_conversion hC hC₀ hC₁ hA₂0 hk0 (Real.rpow_nonneg hℓ.le _)
    (Loc4Tame157.topTripleNorm_nonneg _ _ _) hScn0
    hZ2fin hzScn hW1 hsegI hc' hMa' hMb' hθ hbarS hbarI hΨ3 hb2

end CriticalCollapse.Near256
