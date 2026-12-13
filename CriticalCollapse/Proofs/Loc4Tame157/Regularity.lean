module

public import CriticalCollapse.Proofs.Loc4Ball156.Main
public import CriticalCollapse.Proofs.Loc4A.Average
public import CriticalCollapse.Proofs.Loc4D3.Main
public import CriticalCollapse.Proofs.SmallSet2.Loc4S

@[expose] public section

namespace CriticalCollapse.Loc4Tame157

open Set Abel Loc4 Loc4b GtCt14 SmallSet2.Unique Flat

/-- Graph node LOC4-TAME: the centre trace of a C^m
ball element supplies the C^m datum regularity used by LOC4-A. -/
theorem loc4Tame_datumRegularity {Λ t₀ δ M : ℝ} {F : ℝ → ℝ} {X : Triple} {m : ℕ}
    (hX : X ∈ gtCt14Ball Λ t₀ δ F M)
    (hφ : ContDiffOn ℝ m X.2.2 (deltaJ t₀ δ)) :
    ContDiffOn ℝ m F (Icc t₀ (t₀ + δ)) := by
  have hc : ContDiffOn ℝ m (fun t : ℝ => X.2.2 (0, t)) (Icc t₀ (t₀ + δ)) :=
    hφ.comp (contDiff_const.prodMk contDiff_id).contDiffOn (fun t ht =>
      ⟨le_rfl, by dsimp; linarith [ht.1, ht.2], by simpa using ht.1, by simpa using ht.2⟩)
  apply hc.congr
  intro t ht
  exact ((hX.2.1 t ⟨le_rfl, by dsimp; linarith [ht.1, ht.2], by simpa using ht.1, by simpa using ht.2⟩).2.2.2.2.2.2.2.1).symm

/-- Graph node LOC4-TAME, Step 1: all three nonlinear
sources have the required regularity, with derivatives within the triangle. -/
theorem loc4Tame_sourcesRegular {Λ t₀ δ : ℝ} {X : Triple} {m : ℕ}
    (hδ : 0 < δ) (hm : 3 ≤ m)
    (hr : ContDiffOn ℝ (m + 1 : ℕ) X.1 (deltaJ t₀ δ))
    (hω : ContDiffOn ℝ m X.2.1 (deltaJ t₀ δ))
    (hφ : ContDiffOn ℝ m X.2.2 (deltaJ t₀ δ))
    (hRpos : ∀ p ∈ deltaJ t₀ δ, 0 < loc4R t₀ δ X.1 p) :
    ContDiffOn ℝ m (radiusSource Λ X) (deltaJ t₀ δ) ∧
    ContDiffOn ℝ (m - 1 : ℕ) (lapseSource Λ t₀ δ X) (deltaJ t₀ δ) ∧
    ContDiffOn ℝ (m - 1 : ℕ) (scalarSource t₀ δ X) (deltaJ t₀ δ) := by
  have hu := uniqueDiffOn_deltaJ t₀ hδ
  have hφ' : ContDiffOn ℝ (m - 1 + 1 : ℕ) X.2.2 (deltaJ t₀ δ) := by
    simpa only [Nat.sub_add_cancel (by omega : 1 ≤ m)] using hφ
  have hfU : ContDiffOn ℝ (m - 1 : ℕ) (partialU (deltaJ t₀ δ) X.2.2) (deltaJ t₀ δ) :=
    contDiffOn_dirD hu hφ'
  have hfV : ContDiffOn ℝ (m - 1 : ℕ) (partialV (deltaJ t₀ δ) X.2.2) (deltaJ t₀ δ) :=
    contDiffOn_dirD hu hφ'
  have hR := (loc4Prod_R t₀ hδ m hr).1
  have hR' : ContDiffOn ℝ (m - 1 + 1 : ℕ) (loc4R t₀ δ X.1) (deltaJ t₀ δ) := by
    simpa only [Nat.sub_add_cancel (by omega : 1 ≤ m)] using hR
  have hRU : ContDiffOn ℝ (m - 1 : ℕ)
      (partialU (deltaJ t₀ δ) (loc4R t₀ δ X.1)) (deltaJ t₀ δ) := contDiffOn_dirD hu hR'
  have hRV : ContDiffOn ℝ (m - 1 : ℕ)
      (partialV (deltaJ t₀ δ) (loc4R t₀ δ X.1)) (deltaJ t₀ δ) := contDiffOn_dirD hu hR'
  exact ⟨(contDiffOn_const.mul hω.exp).mul (hr.of_le (by exact_mod_cast Nat.le_succ m)),
    ((hfV.pow 2).sub (hfU.pow 2)).add
      (contDiffOn_const.mul (hω.of_le (by exact_mod_cast Nat.sub_le m 1)).exp),
    ((hR.of_le (by exact_mod_cast Nat.sub_le m 1)).inv
      (fun p hp => (hRpos p hp).ne')).mul (((hRU.neg).mul hfU).add (hRV.mul hfV))⟩

/-- Graph node LOC4-TAME, regularity conclusion:
the fixed-point map preserves C^(m+1) × C^m × C^m under the v2 node hypotheses.
No C^m assumption on F is added: it follows from the ball's centre trace. -/
theorem loc4Tame_regular {Λ t₀ δ M : ℝ} {F : ℝ → ℝ} {X : Triple} {m : ℕ}
    (hΛ : Λ < 0) (hF : ContDiffOn ℝ 2 F (Icc t₀ (t₀ + δ)))
    (hM : 4 * (1 + |Λ| + fC2Norm t₀ δ F ^ 2) ≤ M)
    (hδ : δ ≤ min 1 (Real.sqrt (2 * M))⁻¹) (hm : 3 ≤ m)
    (hX : X ∈ gtCt14Ball Λ t₀ δ F M)
    (hr : ContDiffOn ℝ (m + 1 : ℕ) X.1 (deltaJ t₀ δ))
    (hω : ContDiffOn ℝ m X.2.1 (deltaJ t₀ δ))
    (hφ : ContDiffOn ℝ m X.2.2 (deltaJ t₀ δ)) :
    ContDiffOn ℝ (m + 1 : ℕ) (gtCt14Map Λ t₀ δ F X).1 (deltaJ t₀ δ) ∧
    ContDiffOn ℝ m (gtCt14Map Λ t₀ δ F X).2.1 (deltaJ t₀ δ) ∧
    ContDiffOn ℝ m (gtCt14Map Λ t₀ δ F X).2.2 (deltaJ t₀ δ) := by
  by_cases hδ0 : 0 < δ
  · have hb := Loc4Ball156.loc4Ball hΛ hF hM hδ hX
    have hRpos : ∀ p ∈ deltaJ t₀ δ, 0 < loc4R t₀ δ X.1 p := by
      intro p hp
      linarith [(hb.2.2.2.1 p hp).2.2.1]
    obtain ⟨hHr, hHw, hN⟩ := loc4Tame_sourcesRegular (Λ := Λ) hδ0 hm hr hω hφ hRpos
    have hD1 := (Loc4D3.loc4D hδ0 (m := m + 1) (by omega)
      (by simpa only [Nat.add_sub_cancel, sideTriangle, deltaJ] using hHr)).1
    have hD2 := (Loc4D3.loc4D hδ0 (m := m) (by omega) hHw).1
    have hS := SmallSet2.loc4S_regularity hδ0 (by omega : 2 ≤ m) hN
    have hA := (loc4A hδ0 (loc4Tame_datumRegularity hX hφ)).1
    exact ⟨contDiffOn_fst.add hD1, hD2, hA.add hS⟩
  · have hδn : δ ≤ 0 := le_of_not_gt hδ0
    have he : (deltaJ t₀ δ).Subsingleton := by
      intro p hp q hq
      have hp1 := hp.1; have hp2 := hp.2.1; have hp3 := hp.2.2.1; have hp4 := hp.2.2.2
      have hq1 := hq.1; have hq2 := hq.2.1; have hq3 := hq.2.2.1; have hq4 := hq.2.2.2
      apply Prod.ext <;> linarith
    have hE : deltaJ t₀ δ = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      intro p hp
      have ha : ¬ AccPt p (Filter.principal (deltaJ t₀ δ)) := by
        rw [accPt_principal_iff_nhdsWithin]
        have hz : deltaJ t₀ δ \ {p} = ∅ := by
          apply Set.eq_empty_iff_forall_notMem.mpr
          intro q hq
          exact hq.2 (he hq.1 hp)
        simp [hz]
      have hp0 : p.1 = 0 := by linarith [hp.1, hp.2.1]
      have hp' : p = (0, p.2) := Prod.ext hp0 rfl
      have hone := (hX.2.1 p.2 (hp' ▸ hp)).2.1
      have hz : partialU (deltaJ t₀ δ) X.1 p = 0 := by
        simp [partialU, fderivWithin_zero_of_not_accPt ha]
      rw [hp'] at hz
      rw [hz] at hone
      norm_num at hone
    simp [hE]

end CriticalCollapse.Loc4Tame157
