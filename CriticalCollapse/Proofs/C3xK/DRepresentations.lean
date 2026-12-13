module

public import CriticalCollapse.Proofs.SmallSet2.Loc4S
public import CriticalCollapse.Proofs.DoubleNull.Calculus
public import CriticalCollapse.Proofs.GGGou2.FormalRelations

@[expose] public section
namespace CriticalCollapse.C3xK
open Set Abel Loc4 Loc4b Loc4D3 SideS2

/-- Graph node C3X-REP (C3-X L.279–285): the second radial
derivative of D is its source plus a first derivative of D of the time source. -/
theorem c3xRep_dRecovery {t₀ δ : ℝ} (hδ : 0 < δ) {H : ℝ × ℝ → ℝ}
    (hH : ContDiffOn ℝ 1 H (sideTriangle t₀ δ)) :
    let Δ := sideTriangle t₀ δ
    EqOn (partialU Δ (partialU Δ (sideD H)))
      (fun p => H p + partialV Δ (sideD (partialV Δ H)) p) Δ := by
  dsimp only
  have hw := (Loc4b.loc4D_regularityAndWave hδ (m := 2) (by norm_num) hH).2
  have he := partialV_congr (loc4D_tCommute_one hδ hH)
  intro p hp
  have h := hw p hp
  rw [he hp] at h
  linarith

/-- Graph node C3X-REP (C3-X L.279–285): the third radial
derivative of D has one source derivative and one first D derivative. -/
theorem c3xRep_dRadialThree {t₀ δ : ℝ} (hδ : 0 < δ) {H : ℝ × ℝ → ℝ}
    (hH : ContDiffOn ℝ 2 H (sideTriangle t₀ δ)) :
    let Δ := sideTriangle t₀ δ
    EqOn (partialU Δ (partialU Δ (partialU Δ (sideD H))))
      (fun p => partialU Δ H p + partialU Δ (sideD (partialV Δ (partialV Δ H))) p) Δ := by
  dsimp only
  let Δ := sideTriangle t₀ δ
  have hu := uniqueDiffOn_sideTriangle (t₀ := t₀) hδ
  have hHV : ContDiffOn ℝ 1 (partialV Δ H) Δ := contDiffOn_dirD hu hH
  have hD : ContDiffOn ℝ 2 (sideD (partialV Δ H)) Δ :=
    (Loc4b.loc4D_regularityAndWave hδ (m := 2) (by norm_num) hHV).1
  have he := partialU_congr (c3xRep_dRecovery hδ (hH.of_le (by norm_num)))
  have hc := partialU_congr (loc4D_tCommute_one hδ hHV)
  intro p hp
  rw [he hp, DoubleNull.partialU_add (f := H) (g := partialV Δ (sideD (partialV Δ H))) (hu p hp)
    (hH.differentiableOn (by norm_num) p hp)
    ((contDiffOn_dirD (e := (0,1)) hu hD).differentiableOn (by norm_num) p hp), hc hp]

/-- Graph node C3X-REP (C3-X L.284–285): all canonical second
derivatives of D, under the k=2 lapse-source hypothesis H∈C¹. -/
theorem c3xRep_dTwo {t₀ δ : ℝ} (hδ : 0 < δ) {H : ℝ × ℝ → ℝ}
    (hH : ContDiffOn ℝ 1 H (sideTriangle t₀ δ)) :
    let Δ := sideTriangle t₀ δ
    let HT := partialV Δ H
    EqOn (partialV Δ (partialV Δ (sideD H))) (partialV Δ (sideD HT)) Δ ∧
    EqOn (partialU Δ (partialV Δ (sideD H))) (partialU Δ (sideD HT)) Δ ∧
    EqOn (partialU Δ (partialU Δ (sideD H)))
      (fun p => H p + partialV Δ (sideD HT) p) Δ :=
  ⟨partialV_congr (loc4D_tCommute_one hδ hH),
    partialU_congr (loc4D_tCommute_one hδ hH), c3xRep_dRecovery hδ hH⟩

/-- Graph node C3X-REP (C3-X L.280,284): all canonical third
derivatives of D, each with at most one first source derivative. This covers
H_omega at k=3 and H_r at k=2. -/
theorem c3xRep_dThree {t₀ δ : ℝ} (hδ : 0 < δ) {H : ℝ × ℝ → ℝ}
    (hH : ContDiffOn ℝ 2 H (sideTriangle t₀ δ)) :
    let Δ := sideTriangle t₀ δ
    let HTT := partialV Δ (partialV Δ H)
    EqOn (partialV Δ (partialV Δ (partialV Δ (sideD H))))
      (partialV Δ (sideD HTT)) Δ ∧
    EqOn (partialU Δ (partialV Δ (partialV Δ (sideD H))))
      (partialU Δ (sideD HTT)) Δ ∧
    EqOn (partialU Δ (partialU Δ (partialV Δ (sideD H))))
      (fun p => partialV Δ H p + partialV Δ (sideD HTT) p) Δ ∧
    EqOn (partialU Δ (partialU Δ (partialU Δ (sideD H))))
      (fun p => partialU Δ H p + partialU Δ (sideD HTT) p) Δ := by
  dsimp only
  let Δ := sideTriangle t₀ δ
  have hHV : ContDiffOn ℝ 1 (partialV Δ H) Δ :=
    contDiffOn_dirD (uniqueDiffOn_sideTriangle hδ) hH
  have he := loc4D_tCommute_iterate hδ 2 0 hH
  have he1 := loc4D_tCommute_one hδ (hH.of_le (by norm_num))
  refine ⟨?_, ?_, ?_, c3xRep_dRadialThree hδ hH⟩
  · exact partialV_congr he
  · exact partialU_congr he
  · exact (partialU_congr (partialU_congr he1)).trans (c3xRep_dRecovery hδ hHV)

/-- Graph node C3X-REP (C3-X L.279): the fourth pure radial
derivative of D has exactly two second source derivatives. -/
theorem c3xRep_dRadialFour {t₀ δ : ℝ} (hδ : 0 < δ) {H : ℝ × ℝ → ℝ}
    (hH : ContDiffOn ℝ 3 H (sideTriangle t₀ δ)) :
    let Δ := sideTriangle t₀ δ
    let HTT := partialV Δ (partialV Δ H)
    EqOn (partialU Δ (partialU Δ (partialU Δ (partialU Δ (sideD H)))))
      (fun p => partialU Δ (partialU Δ H) p + HTT p +
        partialV Δ (sideD (partialV Δ HTT)) p) Δ := by
  dsimp only
  let Δ := sideTriangle t₀ δ
  have hu := uniqueDiffOn_sideTriangle (t₀ := t₀) hδ
  have hHTT : ContDiffOn ℝ 1 (partialV Δ (partialV Δ H)) Δ :=
    contDiffOn_dirD hu (contDiffOn_dirD hu hH)
  have hD := (Loc4b.loc4D_regularityAndWave hδ (m := 2) (by norm_num) hHTT).1
  have hH2 : ContDiffOn ℝ 2 H Δ := hH.of_le (by norm_num)
  have he := partialU_congr (c3xRep_dRadialThree hδ (hH.of_le (by norm_num)))
  intro p hp
  rw [he hp, DoubleNull.partialU_add (f := partialU Δ H)
    (g := partialU Δ (sideD (partialV Δ (partialV Δ H)))) (hu p hp)
    ((contDiffOn_dirD (e := (1,0)) hu hH2).differentiableOn (by norm_num) p hp)
    ((contDiffOn_dirD (e := (1,0)) hu hD).differentiableOn (by norm_num) p hp),
    c3xRep_dRecovery hδ hHTT hp]
  ring

/-- Graph node C3X-REP (C3-X L.279): all five canonical fourth
derivatives of D[H_r]. Arbitrary derivative words give the same expressions
by Schwarz; the fourth radial expression contains two source terms. -/
theorem c3xRep_dFour {t₀ δ : ℝ} (hδ : 0 < δ) {H : ℝ × ℝ → ℝ}
    (hH : ContDiffOn ℝ 3 H (sideTriangle t₀ δ)) :
    let Δ := sideTriangle t₀ δ
    let HTT := partialV Δ (partialV Δ H)
    let HTTT := partialV Δ HTT
    EqOn (partialV Δ (partialV Δ (partialV Δ (partialV Δ (sideD H)))))
      (partialV Δ (sideD HTTT)) Δ ∧
    EqOn (partialU Δ (partialV Δ (partialV Δ (partialV Δ (sideD H)))))
      (partialU Δ (sideD HTTT)) Δ ∧
    EqOn (partialU Δ (partialU Δ (partialV Δ (partialV Δ (sideD H)))))
      (fun p => HTT p + partialV Δ (sideD HTTT) p) Δ ∧
    EqOn (partialU Δ (partialU Δ (partialU Δ (partialV Δ (sideD H)))))
      (fun p => partialU Δ (partialV Δ H) p + partialU Δ (sideD HTTT) p) Δ ∧
    EqOn (partialU Δ (partialU Δ (partialU Δ (partialU Δ (sideD H)))))
      (fun p => partialU Δ (partialU Δ H) p + HTT p + partialV Δ (sideD HTTT) p) Δ := by
  dsimp only
  let Δ := sideTriangle t₀ δ
  have hu := uniqueDiffOn_sideTriangle (t₀ := t₀) hδ
  have hHT : ContDiffOn ℝ 2 (partialV Δ H) Δ := contDiffOn_dirD hu hH
  have hHTT : ContDiffOn ℝ 1 (partialV Δ (partialV Δ H)) Δ := contDiffOn_dirD hu hHT
  have he3 := loc4D_tCommute_iterate hδ 3 0 hH
  have he2 := loc4D_tCommute_iterate hδ 2 1 hH
  have he1 := loc4D_tCommute_one hδ (hH.of_le (by norm_num))
  refine ⟨partialV_congr he3, partialU_congr he3, ?_, ?_, c3xRep_dRadialFour hδ hH⟩
  · exact (partialU_congr (partialU_congr he2)).trans (c3xRep_dRecovery hδ hHTT)
  · exact (partialU_congr (partialU_congr (partialU_congr he1))).trans
      (c3xRep_dRadialThree hδ hHT)

/-- Graph node C3X-REP (C3-X L.279–285): arbitrary derivative
words of D reduce to the canonical derivatives in the explicit formulas. -/
theorem c3xRep_dWords {t₀ δ : ℝ} (hδ : 0 < δ) {m : ℕ} (hm : 2 ≤ m)
    {H : ℝ × ℝ → ℝ} (hH : ContDiffOn ℝ (m-1 : ℕ) H (sideTriangle t₀ δ))
    (w : List Bool) (hw : w.length ≤ m) :
    let Δ := sideTriangle t₀ δ
    EqOn (GGGou2.wordPartial Δ w (sideD H))
      ((partialU Δ)^[w.count true] ((partialV Δ)^[w.count false] (sideD H))) Δ :=
  GGGou2.wordPartial_eq_canonical (uniqueDiffOn_sideTriangle hδ)
    (Loc4b.subset_closure_interior_deltaJ t₀ hδ) w
    (Loc4b.loc4D_regularityAndWave hδ hm hH).1 hw

end CriticalCollapse.C3xK
