module

public import CriticalCollapse.Proofs.Pers251.ZTwoTransfer
public import CriticalCollapse.Proofs.CextO2K.K2UniformFix
public import CriticalCollapse.Proofs.ReadyD179.Consts

@[expose] public section

/-!
# GT-CT-PERS-L#J-open: the choices of the restart

Source: L.780 (choice of `η₀`: "the image of `η₀` is `≤ η̄(K₂)`.
Here `K₂` bounds the C² size of the centre trace on `Δ(u₁,τ)` ... `K₂ ≤ C(K)(1+𝒯₂(τ))`") and
L.787-792 (the extension lives on `Δ(u₁,τ+ε)` with `ε ≤ ε₀′`). Two choices are made precise:
the model length `ℓ′` whose centre-normalised image is a prescribed length (intermediate value
theorem along the gauge of the larger triangle), and the bound on the CTX-VC constant
`K₂′ = kappa2` of the actual centre trace by the uniform constant of GT-CT-PERS-L#K2-uniform.
-/

namespace CriticalCollapse.Pers251

open Set CtxGs187 Ctx202 CentreExt CextO CextO2 BdBondi DoubleNull
open scoped ENNReal

/-- GT-CT-PERS-L#J-open: for a centre triangle
`Δ(u₁,u₁+L) ⊆ D` and a prescribed centre-normalised length `0 < t ≤ δ_L`, there is a model length
`ℓ′ ∈ (0,L]` whose centre-normalised cone length is exactly `t` (intermediate value theorem for the
gauge of the larger triangle, which restricts to the gauge of `Δ(u₁,u₁+ℓ′)`). -/
theorem gtCtPersL_jOpen_nestedLength_exists {Λ R u₁ L t : ℝ} {d : ℝ → ℝ}
    {D : Set (ℝ × ℝ)} {Ω r φ : ℝ × ℝ → ℝ}
    (hdev : IsDevelopment 2 Λ R d D Ω r φ)
    (hL : 0 < L) (hQD : centreTriangle u₁ (u₁+L) ⊆ D)
    (ht : 0 < t) (htL : t ≤ cnConeLength r u₁ L) :
    ∃ ℓ' : ℝ, 0 < ℓ' ∧ ℓ' ≤ L ∧ cnConeLength r u₁ ℓ' = t := by
  have hcb : u₁ < u₁+L := by linarith
  have hQ : UniqueDiffOn ℝ (centreTriangle u₁ (u₁+L)) := uniqueDiffOn_centreTriangle hcb
  have hs := hdev.2.2.2.2.2.1
  have hsQ := Model2.isDoubleNullSolution_mono hs hQD hQ
  have hcQ := C3Gauge.loc4Gauge_regularCentre_restrict hs
    (regularCentre_of_development hdev) hQD hQ
  obtain ⟨hdif, hfix, -, -⟩ := C3Gauge.loc4Gauge_diffeomorphism hcb hsQ hcQ
  change IsIncrDiffeoOn 3 (coneGauge r u₁ L)
    (Function.invFunOn (coneGauge r u₁ L) (Icc u₁ (u₁+L))) (Icc u₁ (u₁+L))
    (coneGauge r u₁ L '' Icc u₁ (u₁+L)) at hdif
  change coneGauge r u₁ L u₁ = u₁ at hfix
  have hcont : ContinuousOn (coneGauge r u₁ L) (Icc u₁ (u₁+L)) := hdif.contDiffOn.continuousOn
  have hmem : u₁ + t ∈ Icc (coneGauge r u₁ L u₁) (coneGauge r u₁ L (u₁+L)) := by
    rw [hfix]
    refine ⟨by linarith, ?_⟩
    unfold cnConeLength at htL
    linarith
  obtain ⟨x, hx, hxt⟩ := intermediate_value_Icc hcb.le hcont hmem
  have hxu : u₁ < x := by
    rcases eq_or_lt_of_le hx.1 with h | h
    · exfalso
      rw [← h, hfix] at hxt
      linarith
    · exact h
  refine ⟨x - u₁, by linarith, by linarith [hx.2], ?_⟩
  have hn := gtCtPersL_jOpen_cnConeLength_nested hdev (by linarith : 0 < x - u₁)
    (by linarith [hx.2] : x - u₁ ≤ L) hQD
  rw [show u₁ + (x - u₁) = x by ring, hxt] at hn
  linarith

/-- The set of values of the C² gauge norm of a C² function on a compact interval is bounded. -/
theorem gtCtPersL_jOpen_gaugeSet_bddAbove {c δ : ℝ} {F : ℝ → ℝ} (hδ : 0 < δ)
    (hF : ContDiffOn ℝ 2 F (Icc c (c+δ))) :
    BddAbove {b | ∃ j ≤ 2, ∃ t ∈ Icc c (c+δ), b = |iteratedDerivWithin j F (Icc c (c+δ)) t|} := by
  have hI : UniqueDiffOn ℝ (Icc c (c+δ)) := uniqueDiffOn_Icc (by linarith)
  have bound : ∀ j : ℕ, j ≤ 2 → ∃ B : ℝ, ∀ t ∈ Icc c (c+δ),
      |iteratedDerivWithin j F (Icc c (c+δ)) t| ≤ B := by
    intro j hj
    have hc : ContinuousOn (iteratedDerivWithin j F (Icc c (c+δ))) (Icc c (c+δ)) :=
      hF.continuousOn_iteratedDerivWithin (by exact_mod_cast hj) hI
    obtain ⟨B, hB⟩ := isCompact_Icc.bddAbove_image hc.abs
    exact ⟨B, fun t ht => hB ⟨t, ht, rfl⟩⟩
  obtain ⟨B0, h0⟩ := bound 0 (by norm_num)
  obtain ⟨B1, h1⟩ := bound 1 (by norm_num)
  obtain ⟨B2, h2⟩ := bound 2 (by norm_num)
  refine ⟨max B0 (max B1 B2), ?_⟩
  rintro b ⟨j, hj, t, ht, rfl⟩
  interval_cases j
  · exact (h0 t ht).trans (le_max_left _ _)
  · exact (h1 t ht).trans ((le_max_left _ _).trans (le_max_right _ _))
  · exact (h2 t ht).trans ((le_max_right _ _).trans (le_max_right _ _))

/-- : the FL-A `C²` norm of CTX-VC (`fC2Norm`, the maximum
over `j ≤ 2` of `sup |F^{(j)}|`) is bounded by the gauge `C²` norm of GT-CT-PERS-L#K2-uniform on
the same interval `[c, c+δ]`. -/
theorem gtCtPersL_jOpen_fC2Norm_le_gaugeC2Norm {c δ : ℝ} {F : ℝ → ℝ} (hδ : 0 < δ)
    (hF : ContDiffOn ℝ 2 F (Icc c (c+δ))) :
    GtCt14.fC2Norm c δ F ≤ gaugeC2Norm (Icc c (c+δ)) F := by
  have hbdd := gtCtPersL_jOpen_gaugeSet_bddAbove hδ hF
  have hnn : 0 ≤ gaugeC2Norm (Icc c (c+δ)) F := by
    unfold gaugeC2Norm
    exact le_csSup_of_le hbdd ⟨0, by norm_num, c, ⟨le_rfl, by linarith⟩, rfl⟩ (abs_nonneg _)
  unfold GtCt14.fC2Norm
  apply ENNReal.toReal_le_of_le_ofReal hnn
  unfold Flat.flatIntervalCmNorm Flat.flatIntervalOrderSemi
  refine iSup_le fun j => iSup_le fun x => iSup_le fun hx => ?_
  apply ENNReal.ofReal_le_ofReal
  unfold gaugeC2Norm
  exact le_csSup hbdd ⟨j.1, Nat.lt_succ_iff.mp j.2, x, hx, rfl⟩

/-- GT-CT-PERS-L#J-open (with GT-CT-PERS-L#K2-uniform): for
`τ = c+ℓ ∈ J` and every restart vertex `c ∈ [0,τ)`, the CTX-VC constant `K₂′ = kappa2` of the
actual centre trace of `Δ(c,τ)` in the local centre-normalised gauge is bounded by
`max(1, C(K)(1+𝒯₂(τ)))`, a constant independent of the vertex `c` (hence of `η₀ = τ - c`). -/
theorem gtCtPersL_jOpen_kappa2_le (K M a L : ℝ) (ha : 0 < a) :
    ∀ (Λ R α : ℝ) (d : ℝ → ℝ) (D : Set (ℝ × ℝ)) (Ω r φ : ℝ × ℝ → ℝ),
      Λ < 0 → 1/2 < α → α < 1 → |Λ| = L →
      IsDevelopment 2 Λ R d D Ω r φ → YClass.MemY α R d → YClass.yNorm α R d ≤ M →
      centreTriangle 0 a \ {(a,a)} ⊆ D →
      LowerBounds K (lowerRegion a D) D Ω r φ →
      ∀ c ℓ : ℝ, 0 ≤ c → 0 < ℓ → c + ℓ ∈ Ioo 0 a →
      truncatedTopTwo α (c+ℓ) Ω r φ < ⊤ →
      ReadyD179.kappa2 c (cnConeLength r c ℓ) (cnCentreTrace r φ c ℓ) ≤
        max 1 (centreTraceConstant K M a L * (1 + (truncatedTopTwo α (c+ℓ) Ω r φ).toReal)) := by
  intro Λ R α d D Ω r φ hΛ hα0 hα1 hL hdev hd hNorm hfill hb c ℓ hc hℓ hτ hfin
  have hk := (CextO2K.gtCtPersL_k2Uniform K M a L ha).2 Λ R α d D Ω r φ hΛ hα0 hα1 hL hdev hd
    hNorm hfill hb (c+ℓ) hτ hfin c hc (by linarith)
  -- identify the K2-uniform carriers with the centre-normalised ones
  have hTD := truncatedTriangle_subset_lowerRegion hdev hfill hτ.2
  have hsub : centreTriangle c (c+ℓ) ⊆ lowerRegion a D :=
    fun p hp => hTD ⟨hc.trans hp.1, hp.2.1, hp.2.2⟩
  have hQD : centreTriangle c (c+ℓ) ⊆ D := fun p hp => (hsub hp).2.2.2
  have hcb : c < c+ℓ := by linarith
  have hQ : UniqueDiffOn ℝ (centreTriangle c (c+ℓ)) := uniqueDiffOn_centreTriangle hcb
  have hs := hdev.2.2.2.2.2.1
  have hsQ := Model2.isDoubleNullSolution_mono hs hQD hQ
  have hcQ := C3Gauge.loc4Gauge_regularCentre_restrict hs
    (regularCentre_of_development hdev) hQD hQ
  obtain ⟨hdif, hfix, -, -⟩ := C3Gauge.loc4Gauge_diffeomorphism hcb hsQ hcQ
  change IsIncrDiffeoOn 3 (coneGauge r c ℓ)
    (Function.invFunOn (coneGauge r c ℓ) (Icc c (c+ℓ))) (Icc c (c+ℓ))
    (coneGauge r c ℓ '' Icc c (c+ℓ)) at hdif
  change coneGauge r c ℓ c = c at hfix
  have him : coneGauge r c ℓ '' Icc c (c+ℓ) = Icc c (c + cnConeLength r c ℓ) := by
    have h := hdif.contDiffOn.continuousOn.image_Icc_of_monotoneOn hcb.le
      hdif.strictMonoOn.monotoneOn
    rw [h, hfix]
    unfold cnConeLength
    congr 1
    ring
  change ContDiffOn ℝ 2 (cnCentreTrace r φ c ℓ) (coneGauge r c ℓ '' Icc c (c+ℓ)) ∧
    gaugeC2Norm (coneGauge r c ℓ '' Icc c (c+ℓ)) (cnCentreTrace r φ c ℓ) ≤
      centreTraceConstant K M a L * (1 + (truncatedTopTwo α (c+ℓ) Ω r φ).toReal) at hk
  rw [him] at hk
  obtain ⟨-, hlen, -, -⟩ := ctxGc_normalizedClass hΛ hdev hℓ hsub
  have hlen' : 0 < cnConeLength r c ℓ := (ctxGc_normalizedClass hΛ hdev hℓ hsub).1
  unfold ReadyD179.kappa2
  apply max_le_max le_rfl
  exact (gtCtPersL_jOpen_fC2Norm_le_gaugeC2Norm hlen' hk.1).trans hk.2

end CriticalCollapse.Pers251
