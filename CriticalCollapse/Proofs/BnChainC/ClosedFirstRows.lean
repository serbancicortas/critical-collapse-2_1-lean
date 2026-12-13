module

public import CriticalCollapse.Proofs.BnChainC.CanonicalEarlyFirstRows

@[expose] public section
set_option autoImplicit false

namespace CriticalCollapse.BnChainC

open Set B0 BnChainA DoubleNull Elem Geom

/-- Graph node BNCD-THM (BNCD-CLOSE §§1.3 and 3.3).
The normalized retained cut in the nonnegative old coordinate lies
strictly beyond the last centre point in the common chart. -/
theorem bncdThm_common_cut_after_centre {n : ℕ} (hn : 1 ≤ n)
    {εa ε V : ℝ} (ha : 0 < εa) (he : εa ≤ ε) (hV : 0 ≤ V) :
    uEps ε < bnc01CommonCoordinate n (uEps εa/4) V := by
  have hStar : uEps εa/4 < 0 := by linarith [uEps_neg ha]
  have hle : uEps ε ≤ uEps εa/4 :=
    (bn01_strictAntiOn.antitoneOn ha (ha.trans_le he) he).trans (by linarith [uEps_neg ha])
  have hneg : b0VGamma n (uEps ε) < 0 := b0Vchart_neg (uEps_neg (ha.trans_le he))
  rw [← bnc01_common_centre hn hStar hle]
  exact (bnc01_common_smooth hn hStar).2.1 (hneg.trans_le hV)

private theorem partialV_eq_on_piece_interior {D Q : Set (ℝ × ℝ)} (hQD : Q ⊆ D)
    (f : ℝ × ℝ → ℝ) {p : ℝ × ℝ} (hp : p ∈ interior Q) :
    partialV D f p = partialV Q f p := by
  have hD := GtCore148.gt22_iterates_open_restrict (D := D) (U := interior Q)
    isOpen_interior (f := f) (g := f) (fun _ _ => rfl) 0 1
  have hQ := GtCore148.gt22_iterates_open_restrict (D := Q) (U := interior Q)
    isOpen_interior (f := f) (g := f) (fun _ _ => rfl) 0 1
  rw [inter_eq_right.mpr (interior_subset.trans hQD)] at hD
  rw [inter_eq_right.mpr interior_subset] at hQ
  simpa only [Function.iterate_zero, Function.iterate_one, id_eq] using
    (hD hp).symm.trans (hQ hp)

/-- Graph nodes BNCD-THM and BNCD-Z (BNCD-CLOSE §§1.3 and 3.3).
The global H5/H6-qualified clause on the actual six closed pieces
transfers to the ambient derivatives. The constant is preserved,
including on interfaces where an individual piece may degenerate. -/
theorem bncdZ_ambient_of_closed_pieces {n : ℕ} (hn : 4 ≤ n)
    {Λ a vStar : ℝ} {J : Set ℝ} {X : ℝ → ℝ}
    {Ω r φ : ℝ → ℝ × ℝ → ℝ} {H5 H6 : Prop}
    (hΛ : Λ < 0) (hStar : vStar < 0) (hJ : J ⊆ Ioo 0 1)
    (hGeometry : ∀ ε ∈ J, a < uEps ε ∧ uEps ε < X ε) :
    let D := fun ε => kM a (uEps ε) (X ε)
    let S := fun i ε => bncdClosedPiece n Λ a vStar ε (X ε) i
    (∀ ε ∈ J, IsDoubleNullSolution 3 Λ (D ε) (Ω ε) (r ε) (φ ε)) →
    ((∃ M > 0, ∀ i : Fin 6, i.val < 4 → ∀ ε ∈ J, ∀ p ∈ S i ε,
      M⁻¹ ≤ Ω ε p ∧ Ω ε p ≤ M ∧ 0 ≤ r ε p ∧ r ε p ≤ M ∧
      |partialV (S i ε) (r ε) p| + |partialV (S i ε) (φ ε) p| +
        |partialV (S i ε) (fun q => Real.log (Ω ε q)) p| + |φ ε p| ≤ M) ∧
    (H5 → H6 → ∃ M > 0, ∀ ε ∈ J, ∀ i : Fin 6, ∀ p ∈ S i ε,
      M⁻¹ ≤ Ω ε p ∧ Ω ε p ≤ M ∧ 0 ≤ r ε p ∧ r ε p ≤ M ∧
      |partialV (S i ε) (r ε) p| + |partialV (S i ε) (φ ε) p| +
        |partialV (S i ε) (fun q => Real.log (Ω ε q)) p| + |φ ε p| ≤ M)) →
    H5 → H6 → ∃ M > 0, ∀ ε ∈ J, ∀ p ∈ D ε,
      M⁻¹ ≤ Ω ε p ∧ Ω ε p ≤ M ∧ 0 ≤ r ε p ∧ r ε p ≤ M ∧
      |partialV (D ε) (r ε) p| + |partialV (D ε) (φ ε) p| +
        |partialV (D ε) (fun q => Real.log (Ω ε q)) p| + |φ ε p| ≤ M := by
  intro D S hSol hPieces h5 h6
  obtain ⟨M,hM,hRows⟩ := hPieces.2 h5 h6
  refine ⟨M,hM,?_⟩
  intro ε hε p hp
  obtain ⟨hClosed,hCover,_⟩ := bncdThm_canonical_pieces (a := a) (X := X ε) hn hΛ hStar (hJ hε)
  let E := ⋃ i : Fin 6, interior (S i ε)
  let G := ⋂ i : Fin 6, (frontier (S i ε))ᶜ
  have hDense : Dense G := by
    refine dense_iInter_of_isOpen (fun i => isClosed_frontier.isOpen_compl) ?_
    intro i q
    rw [closure_compl,interior_frontier (hClosed i)]
    simp
  have hED : E ⊆ D ε := by
    intro q hq
    obtain ⟨i,hi⟩ := mem_iUnion.mp hq
    exact (interior_subset hi).1
  have hInter : interior (D ε) ∩ G ⊆ E := by
    rintro q ⟨hq,hqG⟩
    have hmem : q ∈ ⋃ i, S i ε := hCover.symm ▸ interior_subset hq
    obtain ⟨i,hi⟩ := mem_iUnion.mp hmem
    exact mem_iUnion.mpr ⟨i,self_sdiff_frontier (S i ε) ▸
      ⟨hi,mem_iInter.mp hqG i⟩⟩
  have hpCl : p ∈ closure E :=
    (closure_minimal ((hDense.open_subset_closure_inter isOpen_interior).trans
      (closure_mono hInter)) isClosed_closure)
      (Cext206.bn17_mem_closure_interior (hGeometry ε hε).1 (hGeometry ε hε).2 hp)
  let jet := fun q => |partialV (D ε) (r ε) q| + |partialV (D ε) (φ ε) q| +
    |partialV (D ε) (fun z => Real.log (Ω ε z)) q| + |φ ε q|
  have hs := hSol ε hε
  have hDiffV {f : ℝ × ℝ → ℝ} (hf : ContDiffOn ℝ 1 f (D ε)) :
      ContinuousOn (partialV (D ε) f) (D ε) :=
    (DoubleNull.contDiffOn_partialV (n := 0) (by simpa using hf) hs.2.1).continuousOn
  have hLog : ContDiffOn ℝ 1 (fun q => Real.log (Ω ε q)) (D ε) :=
    (hs.2.2.1.of_le (by norm_num)).log
      (fun q hq => (hs.2.2.2.2.2.1 q hq).ne')
  have hJet : ContinuousOn jet (D ε) :=
    (((hDiffV (hs.2.2.2.1.of_le (by norm_num))).abs.add
      (hDiffV (hs.2.2.2.2.1.of_le (by norm_num))).abs).add
      (hDiffV hLog).abs).add hs.2.2.2.2.1.continuousOn.abs
  have hInterior : ∀ q ∈ E,
      M⁻¹ ≤ Ω ε q ∧ Ω ε q ≤ M ∧ 0 ≤ r ε q ∧ r ε q ≤ M ∧ jet q ≤ M := by
    intro q hq
    obtain ⟨i,hi⟩ := mem_iUnion.mp hq
    have hSub : S i ε ⊆ D ε := fun _ h => h.1
    dsimp only [jet]
    rw [partialV_eq_on_piece_interior hSub _ hi,partialV_eq_on_piece_interior hSub _ hi,
      partialV_eq_on_piece_interior hSub _ hi]
    exact hRows ε hε i q (interior_subset hi)
  have extend {f g : ℝ × ℝ → ℝ} (hf : ContinuousOn f (D ε)) (hg : ContinuousOn g (D ε))
      (h : ∀ q ∈ E, f q ≤ g q) : f p ≤ g p :=
    ContinuousWithinAt.closure_le hpCl ((hf p hp).mono hED) ((hg p hp).mono hED) h
  have hΩ := hs.2.2.1.continuousOn
  have hr := hs.2.2.2.1.continuousOn
  exact ⟨extend continuousOn_const hΩ (fun q hq => (hInterior q hq).1),
    extend hΩ continuousOn_const (fun q hq => (hInterior q hq).2.1),
    extend continuousOn_const hr (fun q hq => (hInterior q hq).2.2.1),
    extend hr continuousOn_const (fun q hq => (hInterior q hq).2.2.2.1),
    extend hJet continuousOn_const (fun q hq => (hInterior q hq).2.2.2.2)⟩

end CriticalCollapse.BnChainC
