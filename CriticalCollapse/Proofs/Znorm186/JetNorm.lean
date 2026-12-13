module

public import CriticalCollapse.Proofs.Znorm186.WordAlgebra
public import CriticalCollapse.Proofs.GtCt14d.OperatorJets
public import CriticalCollapse.Proofs.Loc4Tame157.Norms

@[expose] public section
namespace CriticalCollapse.Znorm186
open Set ZClass ReadyD179 Loc4 Loc4b Flat Abel GtCt14 Loc4Tame157
open _root_.CriticalCollapse.Inv
open scoped ENNReal

/-- Graph node C3X-H2: a landed classical jet
bound controls each of the flat toolkit's words through the same order. -/
theorem jetDist_flatWord_le {D : Set (ℝ × ℝ)} {n : ℕ} {f : ℝ × ℝ → ℝ} {C : ℝ}
    (h : JetDist n D f (fun _ => 0) C) (w : List Bool) (hw : w.length ≤ n) :
    ∀ p ∈ D, |flatWordDerivative D w f p| ≤ C := by
  induction w generalizing n f with
  | nil => intro p hp; simpa only [flatWordDerivative,sub_zero] using h.zero p hp
  | cons b w ih =>
    cases n with
    | zero => simp at hw
    | succ n =>
      have hsplit := jetDist_zero_succ.mp h
      have ht : JetDist n D (pd D b f) (fun _ => 0) C := by
        cases b
        · exact hsplit.2.2
        · exact hsplit.2.1
      have htail := ih ht (by simpa using hw)
      cases b <;> exact htail

/-- Graph node C3X-H2: a genuine classical jet
bound controls the existing max-over-orders C^n norm. -/
theorem fieldCkNorm_le_of_jetDist {D : Set (ℝ × ℝ)} (hD : UniqueDiffOn ℝ D)
    {n : ℕ} {f : ℝ × ℝ → ℝ} {C : ℝ} (hf : ContDiffOn ℝ n f D) (hC : 0 ≤ C)
    (h : JetDist n D f (fun _ => 0) C) : fieldCkNorm n D f ≤ C := by
  apply Real.sSup_le _ hC
  rintro z ⟨j,hj,d,p,hp,rfl⟩
  rw [C3Ab3Full.fieldPartial_eq_word hD hf j hj d p hp]
  exact jetDist_flatWord_le h (C3Ab3Full.fieldWord d) (by simpa [C3Ab3Full.fieldWord] using hj) p hp

/-- Graph node C3X-H2 (322): every finite word is
included in the exact source maximum of its length. -/
theorem word_zSemi_le_zTop (D : Set (ℝ × ℝ)) (α : ℝ) (w : List Bool) (f : ℝ × ℝ → ℝ) :
    zSemi α D (flatWordDerivative D w f) ≤ zTop w.length α D f := by
  have hh := le_iSup (fun v : Fin w.length → Bool =>
    zSemi α D (flatWordDerivative D (List.ofFn v) f)) w.get
  simpa only [List.ofFn_get,zTop] using hh

/-- Graph node C3X-H2: the existing field Hölder
carriers and their combined seminorm are bounded by the source Z maximum. -/
theorem fieldSemis_le_zTop {D : Set (ℝ × ℝ)} (hD : UniqueDiffOn ℝ D)
    {n : ℕ} {f : ℝ × ℝ → ℝ} {α C : ℝ} (hf : ContDiffOn ℝ n f D)
    (hC : 0 ≤ C) (hz : zTop n α D f ≤ ENNReal.ofReal C) :
    BddAbove (fieldHolderSet n (α-1/2) D f) ∧ BddAbove (fieldWeightedSet n α D f) ∧
      fieldCombinedSemi n (α-1/2) α D f ≤ C := by
  apply C3Ab3Full.fieldSemis_bound hC
  intro d
  have he : EqOn (fun p => fieldPartial n D f p d) (flatWordDerivative D (C3Ab3Full.fieldWord d) f) D :=
    fun p hp => C3Ab3Full.fieldPartial_eq_word hD hf n le_rfl d p hp
  rw [C3Ab3Full.zSemi_congr he]
  have hw := word_zSemi_le_zTop D α (C3Ab3Full.fieldWord d) f
  simp only [C3Ab3Full.fieldWord,List.length_reverse,List.length_ofFn] at hw
  exact hw.trans hz

end CriticalCollapse.Znorm186
