module

public import CriticalCollapse.Proofs.Pers251.Restriction

@[expose] public section
namespace CriticalCollapse.Pers259
open Set CtxGs187 Ctx202 CentreExt CextO CextO2 BdBondi Pers251
open scoped ENNReal

/-- Graph node GT-CT-PERS-L#J-open: for `τ ∈ J`, assuming the CTX-VC threshold
`η̄` is positive at the uniform constant `K* + 1` and does not increase with its argument, there is
`η₀ ∈ (0,τ]` whose centre-normalised image `δ` satisfies `δ ≤ η̄(K₂′)` for the actual
`K₂′ = kappa2 + 1` of the centre trace of `Δ(τ-η₀, τ)` (the `hsmall` hypothesis of
`Core239.ctxVc` with `t₀ := τ-η₀`, `η := δ`). -/
theorem gtCtPersL_jOpen_eta_choice_small (K M a L : ℝ) (ha : 0 < a)
    {Λ R α : ℝ} {d : ℝ → ℝ} {D : Set (ℝ × ℝ)} {Ω r φ : ℝ × ℝ → ℝ}
    (hΛ : Λ < 0) (hα0 : 1/2 < α) (hα1 : α < 1) (hL : |Λ| = L)
    (hdev : IsDevelopment 2 Λ R d D Ω r φ)
    (hd : YClass.MemY α R d) (hNorm : YClass.yNorm α R d ≤ M)
    (hfill : centreTriangle 0 a \ {(a,a)} ⊆ D)
    (hb : LowerBounds K (lowerRegion a D) D Ω r φ)
    {τ : ℝ} (hτ : τ ∈ Ioo 0 a) (hfin : truncatedTopTwo α τ Ω r φ < ⊤)
    (hpos : 0 < Core239.vcEtaBar Λ α
      (max 1 (centreTraceConstant K M a L * (1 + (truncatedTopTwo α τ Ω r φ).toReal)) + 1))
    (hanti : ∀ K₁ K₂ : ℝ, 1 ≤ K₁ → K₁ ≤ K₂ →
      Core239.vcEtaBar Λ α K₂ ≤ Core239.vcEtaBar Λ α K₁) :
    ∃ η₀ : ℝ, 0 < η₀ ∧ η₀ ≤ τ ∧ η₀ ≤ 1/2 ∧
      cnConeLength r (τ-η₀) η₀ ≤ Core239.vcEtaBar Λ α
        (ReadyD179.kappa2 (τ-η₀) (cnConeLength r (τ-η₀) η₀) (cnCentreTrace r φ (τ-η₀) η₀) + 1) := by
  have hK : 0 < K := gtCtPersL_jOpen_K_pos ha hdev hfill hb
  set Kstar := max 1 (centreTraceConstant K M a L * (1 + (truncatedTopTwo α τ Ω r φ).toReal))
    with hKstar
  set ηbar := Core239.vcEtaBar Λ α (Kstar + 1) with hηbar
  obtain ⟨η₀, hη₀, hητ, hηhalf, hη₀le⟩ : ∃ η₀ : ℝ, 0 < η₀ ∧ η₀ ≤ τ ∧ η₀ ≤ 1/2 ∧ 2 * K * η₀ ≤ ηbar := by
    let η := min τ (min (1/2) (ηbar/(2*K)))
    have hηbar : 0 < ηbar/(2*K) := div_pos hpos (by positivity)
    have hle : η ≤ ηbar/(2*K) := (min_le_right _ _).trans (min_le_right _ _)
    refine ⟨η,lt_min hτ.1 (lt_min (by norm_num) hηbar),min_le_left _ _,
      (min_le_right _ _).trans (min_le_left _ _),?_⟩
    calc 2*K*η ≤ 2*K*(ηbar/(2*K)) := mul_le_mul_of_nonneg_left hle (by positivity)
      _ = ηbar := by field_simp
  refine ⟨η₀, hη₀, hητ, hηhalf, ?_⟩
  set c := τ - η₀ with hc_def
  have hc : 0 ≤ c := by linarith
  have hce : c + η₀ = τ := by rw [hc_def]; ring
  have hTD := truncatedTriangle_subset_lowerRegion hdev hfill hτ.2
  have hsub : centreTriangle c (c+η₀) ⊆ lowerRegion a D :=
    fun p hp => hTD ⟨hc.trans hp.1, hp.2.1, by rw [← hce]; exact hp.2.2⟩
  obtain ⟨-, hδle⟩ := gtCtPersL_jOpen_cnConeLength_bounds hdev hb hη₀ hsub
  have hk := gtCtPersL_jOpen_kappa2_le K M a L ha Λ R α d D Ω r φ hΛ hα0 hα1 hL hdev hd hNorm
    hfill hb c η₀ hc hη₀ (by rw [hce]; exact hτ) (by rw [hce]; exact hfin)
  rw [hce] at hk
  have h1 : 1 ≤ ReadyD179.kappa2 c (cnConeLength r c η₀) (cnCentreTrace r φ c η₀) :=
    le_max_left _ _
  calc cnConeLength r c η₀ ≤ 2 * K * η₀ := hδle
    _ ≤ ηbar := hη₀le
    _ ≤ Core239.vcEtaBar Λ α
        (ReadyD179.kappa2 c (cnConeLength r c η₀) (cnCentreTrace r φ c η₀) + 1) :=
      hanti _ _ (by linarith) (by linarith)

end CriticalCollapse.Pers259
