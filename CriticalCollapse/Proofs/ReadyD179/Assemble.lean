module

public import CriticalCollapse.Proofs.ReadyD179.Ops

/-!
# C3X-H2 assembly: the three operator pieces of `Φ(X)`

Source: §2.4 step 4 (L.310-316).  Given the smoothed sources, these
bound the top-order seminorms `⟨·⟩` of `∂³D[H_r]`, `∂²D[H_ω]`, `∂²S[N]`.  The source
product-rule estimates for `∂_t²H_r`, `∂_tH_ω`, `N_t` (steps 1-3) are NOT proved here.
-/

@[expose] public section
namespace CriticalCollapse.ReadyD179
open Set ZClass DsS3 Abel Loc4 Loc4b SideS SideS2 SideS3

/-- The source seminorm `⟨·⟩` is congruence-invariant on `Δ` (sidewaysTriangle = sideTriangle). -/
theorem sidewaysTriangle_eq (t₀ δ : ℝ) : sidewaysTriangle t₀ δ = sideTriangle t₀ δ := rfl

/-- `avgI a = 𝒜_a` of C3X-Z3 (natural exponent). -/
theorem avgI_eq_rhoAvg (a : ℕ) (g : ℝ × ℝ → ℝ) :
    avgI a g = rhoAvg (a : ℝ) g := by
  funext p
  simp [avgI, rhoAvg, scaleRho, Real.rpow_natCast]

/-- C3X-H2 step 4, `r dThree`, C3X-DS):
for `H ∈ C²(Δ_J)` with `⟨∂_t²H⟩ < ∞`, the four canonical third derivatives of `D[H]` satisfy
`⟨∂_t³D[H]⟩, ⟨∂_ρ∂_t²D[H]⟩ ≤ B`, `⟨∂_ρ²∂_tD[H]⟩ ≤ ⟨∂_tH⟩ + B`,
`⟨∂_ρ³D[H]⟩ ≤ ⟨∂_ρH⟩ + B` with `B = 9δ⟨H_tt⟩ + 7δ^{1-β}‖H_tt‖₀`. -/
theorem rThird_zSemi {t₀ δ α : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hα : 1/2 < α) (hα1 : α < 1) {H : ℝ × ℝ → ℝ}
    (hH : ContDiffOn ℝ 2 H (sideTriangle t₀ δ))
    (hfin : zSemi α (sideTriangle t₀ δ)
      (partialV (sideTriangle t₀ δ) (partialV (sideTriangle t₀ δ) H)) < ⊤) :
    let Δ := sideTriangle t₀ δ
    let HTT := partialV Δ (partialV Δ H)
    let B := ENNReal.ofReal (9*δ) * zSemi α Δ HTT +
      ENNReal.ofReal (7*δ^(1-(α-1/2))) * supNorm Δ HTT
    zSemi α Δ (partialV Δ (partialV Δ (partialV Δ (sideD H)))) ≤ B ∧
    zSemi α Δ (partialU Δ (partialV Δ (partialV Δ (sideD H)))) ≤ B ∧
    zSemi α Δ (partialU Δ (partialU Δ (partialV Δ (sideD H)))) ≤ zSemi α Δ (partialV Δ H) + B ∧
    zSemi α Δ (partialU Δ (partialU Δ (partialU Δ (sideD H)))) ≤ zSemi α Δ (partialU Δ H) + B := by
  intro Δ HTT B
  have hu := uniqueDiffOn_sideTriangle (t₀ := t₀) hδ
  have hHT : ContDiffOn ℝ 1 (partialV Δ H) Δ := contDiffOn_dirD hu hH
  have hc : ContinuousOn HTT Δ := (contDiffOn_dirD hu hHT : ContDiffOn ℝ 0 HTT Δ).continuousOn
  obtain ⟨e1, e2, e3, e4⟩ := C3xK.c3xRep_dThree hδ hH
  have hDV := (c3xDS hδ hδ1 hα hα1 false false hc hfin).2.1
  have hDU := (c3xDS hδ hδ1 hα hα1 false true hc hfin).2.1
  simp only [firstPartial, sideOperator, Bool.false_eq_true, ite_false, ite_true] at hDV hDU
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [C3Ab3Full.zSemi_congr e1]; exact hDV
  · rw [C3Ab3Full.zSemi_congr e2]; exact hDU
  · rw [C3Ab3Full.zSemi_congr e3]
    exact (zSemi_add_le α Δ _ _).trans (add_le_add le_rfl hDV)
  · rw [C3Ab3Full.zSemi_congr e4]
    exact (zSemi_add_le α Δ _ _).trans (add_le_add le_rfl hDU)

/-- C3X-H2 step 4, `ω c3xRep_dTwo`, C3X-DS): for `H ∈ C¹(Δ_J)` with
`⟨∂_tH⟩ < ∞`, `⟨∂_t²D[H]⟩, ⟨∂_ρ∂_tD[H]⟩ ≤ B`, `⟨∂_ρ²D[H]⟩ ≤ ⟨H⟩ + B` with
`B = 9δ⟨H_t⟩ + 7δ^{1-β}‖H_t‖₀`. -/
theorem wSecond_zSemi {t₀ δ α : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hα : 1/2 < α) (hα1 : α < 1) {H : ℝ × ℝ → ℝ}
    (hH : ContDiffOn ℝ 1 H (sideTriangle t₀ δ))
    (hfin : zSemi α (sideTriangle t₀ δ) (partialV (sideTriangle t₀ δ) H) < ⊤) :
    let Δ := sideTriangle t₀ δ
    let HT := partialV Δ H
    let B := ENNReal.ofReal (9*δ) * zSemi α Δ HT +
      ENNReal.ofReal (7*δ^(1-(α-1/2))) * supNorm Δ HT
    zSemi α Δ (partialV Δ (partialV Δ (sideD H))) ≤ B ∧
    zSemi α Δ (partialU Δ (partialV Δ (sideD H))) ≤ B ∧
    zSemi α Δ (partialU Δ (partialU Δ (sideD H))) ≤ zSemi α Δ H + B := by
  intro Δ HT B
  have hu := uniqueDiffOn_sideTriangle (t₀ := t₀) hδ
  have hc : ContinuousOn HT Δ := (contDiffOn_dirD hu hH : ContDiffOn ℝ 0 HT Δ).continuousOn
  obtain ⟨e1, e2, e3⟩ := C3xK.c3xRep_dTwo hδ hH
  have hDV := (c3xDS hδ hδ1 hα hα1 false false hc hfin).2.1
  have hDU := (c3xDS hδ hδ1 hα hα1 false true hc hfin).2.1
  simp only [firstPartial, sideOperator, Bool.false_eq_true, ite_false, ite_true] at hDV hDU
  refine ⟨?_, ?_, ?_⟩
  · rw [C3Ab3Full.zSemi_congr e1]; exact hDV
  · rw [C3Ab3Full.zSemi_congr e2]; exact hDU
  · rw [C3Ab3Full.zSemi_congr e3]
    exact (zSemi_add_le α Δ _ _).trans (add_le_add le_rfl hDV)

/-- C3X-H2 step 4, `φ c3xRep_sTwo`, C3X-DS, C3X-Z3 factor 4):
for `g ∈ C¹(Δ_J)` with `⟨g⟩, ⟨∂_tg⟩ < ∞`: `⟨∂_t²S[g]⟩, ⟨∂_ρ∂_tS[g]⟩ ≤ B` and
`⟨∂_ρ²S[g]⟩ ≤ 4(⟨g⟩ + B)`, `B = 9δ⟨g_t⟩ + 7δ^{1-β}‖g_t‖₀`. -/
theorem phiSecond_zSemi {t₀ δ α : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hα : 1/2 < α) (hα1 : α < 1) {g : ℝ × ℝ → ℝ}
    (hg : ContDiffOn ℝ 1 g (sideTriangle t₀ δ))
    (hgfin : zSemi α (sideTriangle t₀ δ) g < ⊤)
    (hfin : zSemi α (sideTriangle t₀ δ) (partialV (sideTriangle t₀ δ) g) < ⊤) :
    let Δ := sideTriangle t₀ δ
    let GT := partialV Δ g
    let B := ENNReal.ofReal (9*δ) * zSemi α Δ GT +
      ENNReal.ofReal (7*δ^(1-(α-1/2))) * supNorm Δ GT
    zSemi α Δ (partialV Δ (partialV Δ (sideS g))) ≤ B ∧
    zSemi α Δ (partialU Δ (partialV Δ (sideS g))) ≤ B ∧
    zSemi α Δ (partialU Δ (partialU Δ (sideS g))) ≤ 4 * (zSemi α Δ g + B) := by
  intro Δ GT B
  have hu := uniqueDiffOn_sideTriangle (t₀ := t₀) hδ
  have hc : ContinuousOn GT Δ := (contDiffOn_dirD hu hg : ContDiffOn ℝ 0 GT Δ).continuousOn
  obtain ⟨e1, e2, e3⟩ := C3xK.c3xRep_sTwo hδ hg
  have hDV := (c3xDS hδ hδ1 hα hα1 true false hc hfin).2.1
  have hDU := (c3xDS hδ hδ1 hα hα1 true true hc hfin).2.1
  simp only [firstPartial, sideOperator, Bool.false_eq_true, ite_false, ite_true] at hDV hDU
  refine ⟨?_, ?_, ?_⟩
  · rw [C3Ab3Full.zSemi_congr e1]; exact hDV
  · rw [C3Ab3Full.zSemi_congr e2]; exact hDU
  · rw [C3Ab3Full.zSemi_congr e3]
    set h : ℝ × ℝ → ℝ := fun p => g p + partialV Δ (sideS GT) p with hh
    have hBfin : B < ⊤ := by
      refine ENNReal.add_lt_top.2 ⟨ENNReal.mul_lt_top ENNReal.ofReal_lt_top hfin, ?_⟩
      refine ENNReal.mul_lt_top ENNReal.ofReal_lt_top ?_
      have := (c3xDS hδ hδ1 hα hα1 true false hc hfin)
      exact lt_of_le_of_lt (supNorm_le_ofReal (C := sideC0Norm t₀ δ GT)
        (fun q hq => abs_le_sideC0Norm hc hq)) ENNReal.ofReal_lt_top
    have hcg : ContinuousOn g Δ := hg.continuousOn
    have hcS : ContinuousOn (partialV Δ (sideS GT)) Δ :=
      c3xDS_firstPartial_continuous hδ true false hc
    have hch : ContinuousOn h Δ := hcg.add hcS
    have hhfin : zSemi α Δ h < ⊤ :=
      lt_of_le_of_lt ((zSemi_add_le α Δ _ _).trans (add_le_add le_rfl hDV))
        (ENNReal.add_lt_top.2 ⟨hgfin, hBfin⟩)
    have hZ := (c3xZ3_rhoAvg t₀ δ α 1 hα (by norm_num) h hch hhfin).2.2.2.2
    have hZ' : zSemi α Δ (fun p => h p - avgI 1 h p) ≤ 4 * zSemi α Δ h := by
      rw [sidewaysTriangle_eq] at hZ
      rw [avgI_eq_rhoAvg]; simpa using hZ
    calc zSemi α Δ (fun p => h p - avgI 1 h p) ≤ 4 * zSemi α Δ h := hZ'
      _ ≤ 4 * (zSemi α Δ g + B) := by
        gcongr
        exact (zSemi_add_le α Δ _ _).trans (add_le_add le_rfl hDV)

end CriticalCollapse.ReadyD179
