module

public import CriticalCollapse.Proofs.BnChainC.CanonicalPieces
public import CriticalCollapse.Proofs.Cext206.MixedGeometry
public import CriticalCollapse.Proofs.GtCore148.HigherMixed
public import Mathlib.Topology.Baire.Lemmas

@[expose] public section

set_option autoImplicit false

namespace CriticalCollapse.BnChainC

open Set Geom Elem GtCore148

private theorem closure_piece_interiors {D U : Set (ℝ × ℝ)}
    {P : Fin 6 → Set (ℝ × ℝ)} (hClosed : ∀ i, IsClosed (P i))
    (hCover : (⋃ i, P i) = D) (hD : D ⊆ closure (interior D)) (hU : IsOpen U) :
    D ∩ U ⊆ closure ((⋃ i, interior (P i)) ∩ U) := by
  let G := ⋂ i, (frontier (P i))ᶜ
  have hG : Dense G := by
    refine dense_iInter_of_isOpen (fun i => isClosed_frontier.isOpen_compl) ?_
    intro i p
    rw [closure_compl, interior_frontier (hClosed i)]
    simp
  have hSub : (interior D ∩ U) ∩ G ⊆ (⋃ i, interior (P i)) ∩ U := by
    rintro p ⟨⟨hp, hpU⟩, hpG⟩
    have hpUnion : p ∈ ⋃ i, P i := hCover.symm ▸ interior_subset hp
    obtain ⟨i, hpi⟩ := mem_iUnion.mp hpUnion
    have hi : p ∈ interior (P i) :=
      self_sdiff_frontier (P i) ▸ ⟨hpi, mem_iInter.mp hpG i⟩
    exact ⟨mem_iUnion.mpr ⟨i, hi⟩, hpU⟩
  intro p hp
  apply closure_mono hSub
  exact closure_minimal (hG.open_subset_closure_inter (isOpen_interior.inter hU))
    isClosed_closure (hU.closure_inter ⟨hD hp.1, hp.2⟩)

/-- BNCD-THM and BNC-D (BNCD-CLOSE §1.3 and §3.8). Bounds on
the interiors of the six source pieces control the ambient within-domain
jets everywhere off the closed near-centre strip, including the seams.
This uses ambient solution regularity and the registered BN-17 polygon
geometry. Pieces with empty interior require no differentiability premise. -/
theorem bncdThm_transfer_canonical_interior_rows
    {n : ℕ} (hn : 4 ≤ n) {Λ a vStar δ : ℝ}
    {J : Set ℝ} {X : ℝ → ℝ} {Ω r φ : ℝ → ℝ × ℝ → ℝ}
    (hΛ : Λ < 0) (hvStar : vStar < 0) (hJ : J ⊆ Ioo 0 1)
    (ha : ∀ ε ∈ J, a < uEps ε) (hX : ∀ ε ∈ J, uEps ε < X ε) :
    let D := fun ε => kM a (uEps ε) (X ε)
    let P := fun i ε => bncdClosedPiece n Λ a vStar ε (X ε) i
    (∀ ε ∈ J, IsDoubleNullSolution 3 Λ (D ε) (Ω ε) (r ε) (φ ε)) →
    (∀ i, ∃ M > 0, ∀ ε ∈ J, ∀ p ∈ interior (P i ε), δ < p.2-p.1 →
      ∀ f ∈ [r ε,φ ε,(fun q => Real.log (Ω ε q)),Ω ε],
        ∀ k ≤ 1, ∀ j, k+j ≤ 3 →
          |((partialU (P i ε))^[k] ((partialV (P i ε))^[j] f)) p| ≤ M) →
    ∃ M > 0, ∀ ε ∈ J, ∀ p ∈ D ε, δ < p.2-p.1 →
      ∀ f ∈ [r ε,φ ε,(fun q => Real.log (Ω ε q)),Ω ε],
        ∀ k ≤ 1, ∀ j, k+j ≤ 3 →
          |((partialU (D ε))^[k] ((partialV (D ε))^[j] f)) p| ≤ M := by
  classical
  intro D P hSol hRows
  choose M hM hRows using hRows
  let K := 1 + ∑ i : Fin 6, M i
  have hK : 0 < K := by
    have hSum : 0 ≤ ∑ i : Fin 6, M i := Finset.sum_nonneg (fun i _ => (hM i).le)
    dsimp [K]
    linarith
  have hMK (i : Fin 6) : M i ≤ K := by
    have hle := Finset.single_le_sum (fun j _ => (hM j).le) (Finset.mem_univ i)
    dsimp [K]
    linarith
  refine ⟨K,hK,?_⟩
  intro ε hε p hp hgap f hf k hk j hkj
  have hD : D ε ⊆ closure (interior (D ε)) :=
    Cext206.bn17_mem_closure_interior (ha ε hε) (hX ε hε)
  obtain ⟨hClosed,hCover,_⟩ := bncdThm_canonical_pieces (a := a) (X := X ε)
    hn hΛ hvStar (hJ hε)
  let U : Set (ℝ × ℝ) := {q | δ < q.2-q.1}
  have hU : IsOpen U := isOpen_lt continuous_const (continuous_snd.sub continuous_fst)
  let E := (⋃ i, interior (P i ε)) ∩ U
  have hcl : p ∈ closure E := closure_piece_interiors hClosed hCover hD hU ⟨hp,hgap⟩
  have hE : E ⊆ D ε := by
    intro q hq
    obtain ⟨i,hi⟩ := mem_iUnion.mp hq.1
    exact (interior_subset hi).1
  have hf3 : ContDiffOn ℝ 3 f (D ε) := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with hf | hf | hf | hf <;> subst f
    · exact (hSol ε hε).2.2.2.1.of_le (by norm_num)
    · exact (hSol ε hε).2.2.2.2.1
    · exact (hSol ε hε).2.2.1.log
        (fun q hq => ((hSol ε hε).2.2.2.2.2.1 q hq).ne')
    · exact (hSol ε hε).2.2.1
  let w := List.replicate k true ++ List.replicate j false
  have hw : w.length ≤ 3 := by simpa [w] using hkj
  have hDiff := Gt10Ck.contDiffOn_wordPartial (hSol ε hε).2.1 w 0
    (hf3.of_le (by simpa using hw))
  have hCont : ContinuousOn
      ((partialU (D ε))^[k] ((partialV (D ε))^[j] f)) (D ε) := by
    simpa only [w,gt22_word_append,gt22_word_replicate,Loc4b.pd,
      ite_true,Bool.false_eq_true,ite_false] using hDiff.continuousOn
  refine ContinuousWithinAt.closure_le hcl ((hCont p hp).abs.mono hE)
    continuousWithinAt_const ?_
  intro q hq
  obtain ⟨i,hi⟩ := mem_iUnion.mp hq.1
  let V := interior (P i ε)
  have hVD : V ⊆ D ε := fun z hz => (interior_subset hz).1
  have hVP : V ⊆ P i ε := interior_subset
  have hqV : q ∈ V := hi
  have hToD := gt22_iterates_open_restrict (D := D ε) (U := V) isOpen_interior
    (f := f) (g := f) (fun _ _ => rfl) k j
  have hToP := gt22_iterates_open_restrict (D := P i ε) (U := V) isOpen_interior
    (f := f) (g := f) (fun _ _ => rfl) k j
  rw [inter_eq_right.mpr hVD] at hToD
  rw [inter_eq_right.mpr hVP] at hToP
  rw [← hToD hqV, hToP hqV]
  exact (hRows i ε hε q hi hq.2 f hf k hk j hkj).trans (hMK i)

end CriticalCollapse.BnChainC
