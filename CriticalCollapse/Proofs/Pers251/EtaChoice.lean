module

public import CriticalCollapse.Proofs.Pers251.Choice
public import CriticalCollapse.Proofs.Core239.VcConstants

@[expose] public section

/-!
# GT-CT-PERS-L#J-open: the choice of `η₀`

Source: L.780: "Choose `η₀ ∈ (0,τ]` so small that, in the local
centre-normalised gauge with vertex `u₁ := τ − η₀`, the image of `η₀` is `≤ η̄(K₂)`. ... `K₂` is
uniform as `η₀ → 0` ... So `η̄(K₂)` does not shrink with `η₀`, and the choice of `η₀` is
consistent." With `δ ≤ 2Kη₀` (`cnConeLength_bounds`) and `K₂′ = kappa2 ≤ K*` uniformly
(`kappa2_le`), the choice `η₀ := min(τ, η̄(K*+1)/(2K))` works as soon as the threshold
`vcEtaBar` is positive and does not increase with its `K` argument (the CTX-VC source specifies
"eta_bar depends on K_2 only"). Those two properties of `Core239.vcEtaBar` are taken as explicit
premises here; they are the exact remaining content of "`η̄(K₂)` does not shrink with `η₀`".
-/

namespace CriticalCollapse.Pers251

open Set CtxGs187 Ctx202 CentreExt CextO CextO2 BdBondi
open scoped ENNReal

/-- (K) on the nonempty region forces `K > 0` (`0 < Ω² ≤ K` at the vertex `(0,0)`). -/
theorem gtCtPersL_jOpen_K_pos {Λ R a K : ℝ} {d : ℝ → ℝ}
    {D : Set (ℝ × ℝ)} {Ω r φ : ℝ × ℝ → ℝ}
    (ha : 0 < a) (hdev : IsDevelopment 2 Λ R d D Ω r φ)
    (hfill : centreTriangle 0 a \ {(a,a)} ⊆ D)
    (hb : LowerBounds K (lowerRegion a D) D Ω r φ) : 0 < K := by
  have h00 : ((0:ℝ),(0:ℝ)) ∈ D := hfill ⟨⟨le_rfl, le_rfl, ha.le⟩, fun h => by
    have h' := Set.mem_singleton_iff.mp h
    rw [Prod.mk.injEq] at h'
    linarith [h'.1]⟩
  have hreg : ((0:ℝ),(0:ℝ)) ∈ lowerRegion a D := ⟨le_rfl, le_rfl, ha.le, h00⟩
  have hΩ : 0 < Ω (0,0) := hdev.2.2.2.2.2.1.2.2.2.2.2.1 (0,0) h00
  exact lt_of_lt_of_le hΩ (hb.lapseUpper _ hreg)

/-- GT-CT-PERS-L#J-open: for `τ ∈ J`, assuming the CTX-VC threshold
`η̄` is positive at the uniform constant `K* + 1` and does not increase with its argument, there is
`η₀ ∈ (0,τ]` whose centre-normalised image `δ` satisfies `δ ≤ η̄(K₂′)` for the actual
`K₂′ = kappa2 + 1` of the centre trace of `Δ(τ-η₀, τ)` (the `hsmall` hypothesis of
`Core239.ctxVc` with `t₀ := τ-η₀`, `η := δ`). -/
theorem gtCtPersL_jOpen_eta_choice (K M a L : ℝ) (ha : 0 < a)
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
    ∃ η₀ : ℝ, 0 < η₀ ∧ η₀ ≤ τ ∧
      cnConeLength r (τ-η₀) η₀ ≤ Core239.vcEtaBar Λ α
        (ReadyD179.kappa2 (τ-η₀) (cnConeLength r (τ-η₀) η₀) (cnCentreTrace r φ (τ-η₀) η₀) + 1) := by
  have hK : 0 < K := gtCtPersL_jOpen_K_pos ha hdev hfill hb
  set Kstar := max 1 (centreTraceConstant K M a L * (1 + (truncatedTopTwo α τ Ω r φ).toReal))
    with hKstar
  set ηbar := Core239.vcEtaBar Λ α (Kstar + 1) with hηbar
  obtain ⟨η₀, hη₀, hητ, hη₀le⟩ : ∃ η₀ : ℝ, 0 < η₀ ∧ η₀ ≤ τ ∧ 2 * K * η₀ ≤ ηbar := by
    refine ⟨min τ (ηbar / (2 * K)), lt_min hτ.1 (div_pos hpos (by positivity)),
      min_le_left _ _, ?_⟩
    calc 2 * K * min τ (ηbar / (2 * K)) ≤ 2 * K * (ηbar / (2 * K)) := by
          gcongr
          exact min_le_right _ _
      _ = ηbar := by field_simp
  refine ⟨η₀, hη₀, hητ, ?_⟩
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

end CriticalCollapse.Pers251
