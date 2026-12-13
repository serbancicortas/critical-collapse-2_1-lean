module

public import CriticalCollapse.Proofs.ReadyD179.Assemble

/-!
# C3X-H3 assembly, operator level

Source: L.367-372 (step 5 "Assemble with C3X-REP, C3X-DS and Z3"):
orders four (`D[H_r]`) and three (`D[H_ω]`, `S[N]`), using C3X-REP, C3X-DS, C3X-Z3 and
subadditivity.  The order-three `D` statement is `rThird_zSemi` (Assemble.lean).
-/

@[expose] public section
namespace CriticalCollapse.ReadyD179
open Set ZClass DsS3 Abel Loc4 Loc4b SideS SideS2 SideS3

/-- C3X-H3 step 5, `r H ∈ C³(Δ_J)` with `⟨∂_t³H⟩ < ∞`,
the five canonical fourth derivatives of `D[H]` satisfy, with
`B = 9δ⟨H_ttt⟩ + 7δ^{1-β}‖H_ttt‖₀`: `⟨∂_t⁴D⟩, ⟨∂_ρ∂_t³D⟩ ≤ B`, `⟨∂_ρ²∂_t²D⟩ ≤ ⟨H_tt⟩ + B`,
`⟨∂_ρ³∂_tD⟩ ≤ ⟨∂_ρ∂_tH⟩ + B`, `⟨∂_ρ⁴D⟩ ≤ ⟨∂_ρ²H⟩ + ⟨H_tt⟩ + B`. -/
theorem rFourth_zSemi {t₀ δ α : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hα : 1/2 < α) (hα1 : α < 1) {H : ℝ × ℝ → ℝ}
    (hH : ContDiffOn ℝ 3 H (sideTriangle t₀ δ))
    (hfin : zSemi α (sideTriangle t₀ δ)
      (partialV (sideTriangle t₀ δ) (partialV (sideTriangle t₀ δ)
        (partialV (sideTriangle t₀ δ) H))) < ⊤) :
    let Δ := sideTriangle t₀ δ
    let HTT := partialV Δ (partialV Δ H)
    let HTTT := partialV Δ HTT
    let B := ENNReal.ofReal (9*δ) * zSemi α Δ HTTT +
      ENNReal.ofReal (7*δ^(1-(α-1/2))) * supNorm Δ HTTT
    zSemi α Δ (partialV Δ (partialV Δ (partialV Δ (partialV Δ (sideD H))))) ≤ B ∧
    zSemi α Δ (partialU Δ (partialV Δ (partialV Δ (partialV Δ (sideD H))))) ≤ B ∧
    zSemi α Δ (partialU Δ (partialU Δ (partialV Δ (partialV Δ (sideD H))))) ≤
      zSemi α Δ HTT + B ∧
    zSemi α Δ (partialU Δ (partialU Δ (partialU Δ (partialV Δ (sideD H))))) ≤
      zSemi α Δ (partialU Δ (partialV Δ H)) + B ∧
    zSemi α Δ (partialU Δ (partialU Δ (partialU Δ (partialU Δ (sideD H))))) ≤
      zSemi α Δ (partialU Δ (partialU Δ H)) + zSemi α Δ HTT + B := by
  intro Δ HTT HTTT B
  have hu := uniqueDiffOn_sideTriangle (t₀ := t₀) hδ
  have hHT : ContDiffOn ℝ 2 (partialV Δ H) Δ := contDiffOn_dirD hu hH
  have hHTT : ContDiffOn ℝ 1 HTT Δ := contDiffOn_dirD hu hHT
  have hc : ContinuousOn HTTT Δ := (contDiffOn_dirD hu hHTT : ContDiffOn ℝ 0 HTTT Δ).continuousOn
  obtain ⟨e1, e2, e3, e4, e5⟩ := C3xK.c3xRep_dFour hδ hH
  have hDV := (c3xDS hδ hδ1 hα hα1 false false hc hfin).2.1
  have hDU := (c3xDS hδ hδ1 hα hα1 false true hc hfin).2.1
  simp only [firstPartial, sideOperator, Bool.false_eq_true, ite_false, ite_true] at hDV hDU
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [C3Ab3Full.zSemi_congr e1]; exact hDV
  · rw [C3Ab3Full.zSemi_congr e2]; exact hDU
  · rw [C3Ab3Full.zSemi_congr e3]
    exact (zSemi_add_le α Δ _ _).trans (add_le_add le_rfl hDV)
  · rw [C3Ab3Full.zSemi_congr e4]
    exact (zSemi_add_le α Δ _ _).trans (add_le_add le_rfl hDU)
  · rw [C3Ab3Full.zSemi_congr e5]
    refine (zSemi_add_le α Δ (fun p => partialU Δ (partialU Δ H) p + HTT p)
      (fun p => partialV Δ (sideD HTTT) p)).trans ?_
    calc _ ≤ (zSemi α Δ (partialU Δ (partialU Δ H)) + zSemi α Δ HTT) +
          zSemi α Δ (partialV Δ (sideD HTTT)) :=
          add_le_add (zSemi_add_le α Δ _ _) le_rfl
      _ ≤ _ := add_le_add le_rfl hDV

/-- C3X-H3 step 5, `φ g ∈ C²(Δ_J)` with
`⟨g_tt⟩ < ∞` (and `⟨g_t⟩, ⟨g_ρ⟩ < ∞`), `B = 9δ⟨g_tt⟩ + 7δ^{1-β}‖g_tt‖₀`:
`⟨∂_t³S[g]⟩, ⟨∂_ρ∂_t²S[g]⟩ ≤ B`, `⟨∂_ρ²∂_tS[g]⟩ ≤ 4(⟨g_t⟩ + B)`, `⟨∂_ρ³S[g]⟩ ≤ 4(⟨g_ρ⟩ + B)`. -/
theorem phiThird_zSemi {t₀ δ α : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hα : 1/2 < α) (hα1 : α < 1) {g : ℝ × ℝ → ℝ}
    (hg : ContDiffOn ℝ 2 g (sideTriangle t₀ δ))
    (hgt : zSemi α (sideTriangle t₀ δ) (partialV (sideTriangle t₀ δ) g) < ⊤)
    (hgr : zSemi α (sideTriangle t₀ δ) (partialU (sideTriangle t₀ δ) g) < ⊤)
    (hfin : zSemi α (sideTriangle t₀ δ)
      (partialV (sideTriangle t₀ δ) (partialV (sideTriangle t₀ δ) g)) < ⊤) :
    let Δ := sideTriangle t₀ δ
    let GTT := partialV Δ (partialV Δ g)
    let B := ENNReal.ofReal (9*δ) * zSemi α Δ GTT +
      ENNReal.ofReal (7*δ^(1-(α-1/2))) * supNorm Δ GTT
    zSemi α Δ (partialV Δ (partialV Δ (partialV Δ (sideS g)))) ≤ B ∧
    zSemi α Δ (partialU Δ (partialV Δ (partialV Δ (sideS g)))) ≤ B ∧
    zSemi α Δ (partialU Δ (partialU Δ (partialV Δ (sideS g)))) ≤
      4 * (zSemi α Δ (partialV Δ g) + B) ∧
    zSemi α Δ (partialU Δ (partialU Δ (partialU Δ (sideS g)))) ≤
      4 * (zSemi α Δ (partialU Δ g) + B) := by
  intro Δ GTT B
  have hu := uniqueDiffOn_sideTriangle (t₀ := t₀) hδ
  have hg1 : ContDiffOn ℝ 1 (partialV Δ g) Δ := contDiffOn_dirD hu hg
  have hgU1 : ContDiffOn ℝ 1 (partialU Δ g) Δ := contDiffOn_dirD (e := (1, 0)) hu hg
  have hc : ContinuousOn GTT Δ := (contDiffOn_dirD hu hg1 : ContDiffOn ℝ 0 GTT Δ).continuousOn
  obtain ⟨e1, e2, e3, e4⟩ := C3xK.c3xRep_sThree hδ hg
  have hDV := (c3xDS hδ hδ1 hα hα1 true false hc hfin).2.1
  have hDU := (c3xDS hδ hδ1 hα hα1 true true hc hfin).2.1
  simp only [firstPartial, sideOperator, Bool.false_eq_true, ite_false, ite_true] at hDV hDU
  have hBfin : B < ⊤ := by
    refine ENNReal.add_lt_top.2 ⟨ENNReal.mul_lt_top ENNReal.ofReal_lt_top hfin,
      ENNReal.mul_lt_top ENNReal.ofReal_lt_top ?_⟩
    exact lt_of_le_of_lt (supNorm_le_ofReal (C := sideC0Norm t₀ δ GTT)
      (fun q hq => abs_le_sideC0Norm hc hq)) ENNReal.ofReal_lt_top
  have hcV : ContinuousOn (partialV Δ (sideS GTT)) Δ :=
    c3xDS_firstPartial_continuous hδ true false hc
  have hcU : ContinuousOn (partialU Δ (sideS GTT)) Δ :=
    c3xDS_firstPartial_continuous hδ true true hc
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [C3Ab3Full.zSemi_congr e1]; exact hDV
  · rw [C3Ab3Full.zSemi_congr e2]; exact hDU
  · rw [C3Ab3Full.zSemi_congr e3]
    set T : ℝ × ℝ → ℝ := fun p => partialV Δ g p + partialV Δ (sideS GTT) p with hT
    have hcT : ContinuousOn T Δ := hg1.continuousOn.add hcV
    have hTle : zSemi α Δ T ≤ zSemi α Δ (partialV Δ g) + B :=
      (zSemi_add_le α Δ _ _).trans (add_le_add le_rfl hDV)
    have hTfin : zSemi α Δ T < ⊤ := lt_of_le_of_lt hTle (ENNReal.add_lt_top.2 ⟨hgt, hBfin⟩)
    have hZ := (c3xZ3_rhoAvg t₀ δ α 1 hα (by norm_num) T hcT hTfin).2.2.2.2
    rw [sidewaysTriangle_eq] at hZ
    have hZ' : zSemi α Δ (fun p => T p - avgI 1 T p) ≤ 4 * zSemi α Δ T := by
      rw [avgI_eq_rhoAvg]; simpa using hZ
    exact hZ'.trans (by gcongr)
  · rw [C3Ab3Full.zSemi_congr e4]
    set T : ℝ × ℝ → ℝ := fun p => partialU Δ g p + partialU Δ (sideS GTT) p with hT
    have hcT : ContinuousOn T Δ := hgU1.continuousOn.add hcU
    have hTle : zSemi α Δ T ≤ zSemi α Δ (partialU Δ g) + B :=
      (zSemi_add_le α Δ _ _).trans (add_le_add le_rfl hDU)
    have hTfin : zSemi α Δ T < ⊤ := lt_of_le_of_lt hTle (ENNReal.add_lt_top.2 ⟨hgr, hBfin⟩)
    have hZ := (c3xZ3_rhoAvg t₀ δ α 2 hα (by norm_num) T hcT hTfin).2.2.2.2
    rw [sidewaysTriangle_eq] at hZ
    have hZ' : zSemi α Δ (fun p => T p - avgI 2 T p) ≤ 4 * zSemi α Δ T := by
      rw [avgI_eq_rhoAvg]; simpa using hZ
    exact hZ'.trans (by gcongr)

end CriticalCollapse.ReadyD179
