module

public import CriticalCollapse.Proofs.BnChainC.CanonicalInteriorTransfer
public import CriticalCollapse.Proofs.BnChainC.SourceBoundCompletion

@[expose] public section
set_option autoImplicit false

namespace CriticalCollapse.BnChainC

open Set Bnc181 GGGou2 Geom GtCore148 CentreExt Elem

private theorem closure_canonical_piece_interiors {D : Set (ℝ × ℝ)}
    {P : Fin 6 → Set (ℝ × ℝ)} (hClosed : ∀ i, IsClosed (P i))
    (hCover : (⋃ i, P i) = D) (hD : D ⊆ closure (interior D)) :
    D ⊆ closure (⋃ i, interior (P i)) := by
  let G := ⋂ i, (frontier (P i))ᶜ
  have hG : Dense G := by
    refine dense_iInter_of_isOpen (fun i => isClosed_frontier.isOpen_compl) ?_
    intro i p
    rw [closure_compl, interior_frontier (hClosed i)]
    simp
  have hSub : interior D ∩ G ⊆ ⋃ i, interior (P i) := by
    rintro p ⟨hp,hpG⟩
    obtain ⟨i,hpi⟩ := mem_iUnion.mp (hCover.symm ▸ interior_subset hp)
    exact mem_iUnion.mpr ⟨i,self_sdiff_frontier (P i) ▸ ⟨hpi,mem_iInter.mp hpG i⟩⟩
  exact hD.trans (closure_minimal
    ((hG.open_subset_closure_inter isOpen_interior).trans (closure_mono hSub)) isClosed_closure)

/-- Graph node BNCD-THM (BNCD-CLOSE §3.3 and §3.8). Transfer the
zeroth and first-order bounds on the interiors of the six literal pieces
to the entire closed polygon, including the centre and outer edges. -/
theorem bncdThm_transfer_canonical_first_rows
    {n : ℕ} (hn : 4 ≤ n) {Λ a vStar : ℝ}
    {J : Set ℝ} {X : ℝ → ℝ} {Ω r φ : ℝ → ℝ × ℝ → ℝ}
    (hΛ : Λ < 0) (hvStar : vStar < 0) (hJ : J ⊆ Ioo 0 1)
    (ha : ∀ ε ∈ J, a < uEps ε) (hX : ∀ ε ∈ J, uEps ε < X ε) :
    let D := fun ε => kM a (uEps ε) (X ε)
    let P := fun i ε => bncdClosedPiece n Λ a vStar ε (X ε) i
    (∀ ε ∈ J, IsDoubleNullSolution 3 Λ (D ε) (Ω ε) (r ε) (φ ε)) →
    (∀ i, ∃ M > 0, ∀ ε ∈ J, ∀ p ∈ interior (P i ε),
      ∀ f ∈ [r ε,φ ε,(fun q => Real.log (Ω ε q)),Ω ε],
        ∀ k j, k+j ≤ 1 →
          |((partialU (P i ε))^[k] ((partialV (P i ε))^[j] f)) p| ≤ M) →
    ∃ M > 0, ∀ ε ∈ J, ∀ p ∈ D ε,
      ∀ f ∈ [r ε,φ ε,(fun q => Real.log (Ω ε q)),Ω ε],
        ∀ k j, k+j ≤ 1 →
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
  intro ε hε p hp f hf k j hkj
  have hD : D ε ⊆ closure (interior (D ε)) :=
    Cext206.bn17_mem_closure_interior (ha ε hε) (hX ε hε)
  obtain ⟨hClosed,hCover,_⟩ := bncdThm_canonical_pieces (a := a) (X := X ε)
    hn hΛ hvStar (hJ hε)
  let E := ⋃ i, interior (P i ε)
  have hcl : p ∈ closure E := closure_canonical_piece_interiors hClosed hCover hD hp
  have hE : E ⊆ D ε := by
    intro q hq
    obtain ⟨i,hi⟩ := mem_iUnion.mp hq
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
  have hw : w.length ≤ 3 := by simpa [w] using (hkj.trans (by omega : 1 ≤ 3))
  have hDiff := Gt10Ck.contDiffOn_wordPartial (hSol ε hε).2.1 w 0
    (hf3.of_le (by simpa using hw))
  have hCont : ContinuousOn
      ((partialU (D ε))^[k] ((partialV (D ε))^[j] f)) (D ε) := by
    simpa only [w,gt22_word_append,gt22_word_replicate,Loc4b.pd,
      ite_true,Bool.false_eq_true,ite_false] using hDiff.continuousOn
  refine ContinuousWithinAt.closure_le hcl ((hCont p hp).abs.mono hE)
    continuousWithinAt_const ?_
  intro q hq
  obtain ⟨i,hi⟩ := mem_iUnion.mp hq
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
  exact (hRows i ε hε q hi f hf k j hkj).trans (hMK i)

/-- Graph node BN-05f. Apply the full third-order sum assembly on
the BNC-01 polygon using the interior estimates of its six literal pieces.
Ambient regularity transfers the estimates through each seam and outer
endpoint. Using the quarter-width in the interior estimate covers the
closed half-width boundary used by the near-centre patch. The interior
estimates are regional inputs, alongside the displayed source data. -/
theorem bn05f_from_canonical_interior_rows
    {n : ℕ} (hn : 4 ≤ n) {Λ a vStar εStar κ₁ δ δL η₃ K_L C_Q K H : ℝ} {Htilde : ℝ → ℝ}
    {chart inverse : ℝ → ℝ → ℝ} {J : Set ℝ} {X : ℝ → ℝ}
    {Dv initialXi initialV : ℝ → Set (ℝ × ℝ)}
    {Ω r φ Ωv rv φv Ωd rd φd : ℝ → ℝ × ℝ → ℝ}
    (hΛ : Λ < 0) (hvStar : vStar < 0)
    (hJ : IsCompact J) (hRange : J ⊆ Ioo 0 (min 1 εStar))
    (hleft : ∀ ε ∈ J, a < uEps ε) (hright : ∀ ε ∈ J, uEps ε < X ε)
    (hXcont : ContinuousOn X J)
    (hBn05 : ∃ c₀ > 0, ∀ ε ∈ Ioo (0 : ℝ) εStar,
      IsDoubleNullSolution 3 Λ (bnc04Domain a (Elem.uEps ε) (X ε)) (Ω ε) (r ε) (φ ε) ∧
      IsDoubleNullSolution 3 Λ (Dv ε) (Ωv ε) (rv ε) (φv ε) ∧
      (∀ p ∈ {p : ℝ × ℝ | p.1=Elem.uEps ε ∧ p.2 ∈ Icc (Elem.uEps ε) (X ε)}, Ω ε p=Ωd ε p ∧ r ε p=rd ε p ∧ φ ε p=φd ε p) ∧
      (∀ p ∈ bnc04Domain a (Elem.uEps ε) (X ε) ∩ centerLine,
        r ε p=0 ∧ Ω ε p=1 ∧
        partialV (bnc04Domain a (Elem.uEps ε) (X ε)) (r ε) p=1/2 ∧
        hawkingMass Λ (bnc04Domain a (Elem.uEps ε) (X ε)) (Ω ε) (r ε) p=0 ∧
        φ ε p=(1-ε)*(-(b0c n)*Real.log (-p.1))) ∧
      (∀ p ∈ bnc04Domain a (Elem.uEps ε) (X ε),
        0 < partialV (bnc04Domain a (Elem.uEps ε) (X ε)) (r ε) p) ∧
      (∀ p ∈ bnc04Domain a (Elem.uEps ε) (X ε), p ∉ centerLine → 0 < r ε p) ∧
      (∀ p ∈ initialXi ε, c₀ ≤ partialV (bnc04Domain a (Elem.uEps ε) (X ε)) (r ε) p) ∧
      (∀ p ∈ initialV ε, c₀*κ₁ ≤ partialV (Dv ε) (rv ε) p))
    (hwidth : ∀ ε ∈ J, Elem.uEps ε+δ ≤ X ε)
    (hBncdR : ∃ m > 0, ∀ ε ∈ J, ∀ p ∈ bnc04Domain a (Elem.uEps ε) (X ε),
      m ≤ partialV (bnc04Domain a (Elem.uEps ε) (X ε)) (r ε) p ∧
      m*(p.2-p.1) ≤ r ε p ∧ ∀ d > 0, d ≤ p.2-p.1 → m*d ≤ r ε p)
    (hFirstRows : ∀ i, ∃ M > 0, ∀ ε ∈ J,
      ∀ p ∈ interior (bncdClosedPiece n Λ a vStar ε (X ε) i),
      ∀ f ∈ [r ε,φ ε,(fun q => Real.log (Ω ε q)),Ω ε], ∀ k j, k+j ≤ 1 →
        |((partialU (bncdClosedPiece n Λ a vStar ε (X ε) i))^[k]
          ((partialV (bncdClosedPiece n Λ a vStar ε (X ε) i))^[j] f)) p| ≤ M)
    (hPieceRows : ∀ i, ∃ M > 0, ∀ ε ∈ J,
      ∀ p ∈ interior (bncdClosedPiece n Λ a vStar ε (X ε) i), δ/4 < p.2-p.1 →
      ∀ f ∈ [r ε,φ ε,(fun q => Real.log (Ω ε q)),Ω ε],
        ∀ k ≤ 1, ∀ j, k+j ≤ 3 →
          |((partialU (bncdClosedPiece n Λ a vStar ε (X ε) i))^[k]
            ((partialV (bncdClosedPiece n Λ a vStar ε (X ε) i))^[j] f)) p| ≤ M)
    (hBnc09Thm : δ = min δL η₃ ∧ 0 < δ ∧
      ∀ ε ∈ J, ∀ p ∈ bnc04Domain a (uEps ε) (X ε), p.2-p.1 ≤ δ →
      (|wordPartial (bnc04Domain a (uEps ε) (X ε)) [true,true] (φ ε) p| +
       |wordPartial (bnc04Domain a (uEps ε) (X ε)) [true,true,false] (φ ε) p| +
       |wordPartial (bnc04Domain a (uEps ε) (X ε)) [true,true,true] (φ ε) p| ≤ 8*K_L+C_Q) ∧
      (∀ w : List Bool, w.length=3 →
        |wordPartial (bnc04Domain a (uEps ε) (X ε)) w (φ ε) p| +
        |wordPartial (bnc04Domain a (uEps ε) (X ε)) w (fun q => Real.log (Ω ε q)) p| ≤ 8*K_L+C_Q) ∧
      (∀ w : List Bool, w.length=4 →
        |wordPartial (bnc04Domain a (uEps ε) (X ε)) w (r ε) p| ≤ 8*K_L+C_Q))
    (hCharts : ∀ ε ∈ J,
      YClass.ckNorm 4 H (chart ε)+YClass.ckNorm 4 (Htilde ε) (inverse ε) ≤ K) :
    ∃ B > 0,
      (∀ ε ∈ J, ∀ p ∈ bnc04Domain a (Elem.uEps ε) (X ε),
        (∑ i ∈ Finset.range 4, ∑ j ∈ Finset.range (4-i),
          (|((partialU (bnc04Domain a (Elem.uEps ε) (X ε)))^[i]
              ((partialV (bnc04Domain a (Elem.uEps ε) (X ε)))^[j] (Ω ε))) p|+
           |((partialU (bnc04Domain a (Elem.uEps ε) (X ε)))^[i]
              ((partialV (bnc04Domain a (Elem.uEps ε) (X ε)))^[j] (r ε))) p|+
           |((partialU (bnc04Domain a (Elem.uEps ε) (X ε)))^[i]
              ((partialV (bnc04Domain a (Elem.uEps ε) (X ε)))^[j] (φ ε))) p|)) ≤ B ∧
        B⁻¹ ≤ Ω ε p ∧ B⁻¹ ≤ partialV (bnc04Domain a (Elem.uEps ε) (X ε)) (r ε) p) ∧
      ∀ ε ∈ J,
        YClass.ckNorm 4 H (chart ε)+YClass.ckNorm 4 (Htilde ε) (inverse ε) ≤ B := by
  have hJ₁ : J ⊆ Ioo 0 1 := fun ε hε =>
    ⟨(hRange hε).1,(hRange hε).2.trans_le (min_le_left _ _)⟩
  have hStar : J ⊆ Ioo 0 εStar := fun ε hε =>
    ⟨(hRange hε).1,(hRange hε).2.trans_le (min_le_right _ _)⟩
  obtain ⟨_,_,backward⟩ := hBn05
  have hs (ε : ℝ) (hε : ε ∈ J) := (backward ε (hStar hε)).1
  have hcen (ε : ℝ) (hε : ε ∈ J) := (backward ε (hStar hε)).2.2.2.1
  have hTsub (ε : ℝ) (hε : ε ∈ J) :
      centreTriangle a (uEps ε) ⊆ bnc04Domain a (uEps ε) (X ε) := by
    intro p hp
    exact ⟨hp.1,hp.2.1.trans hp.2.2,hp.2.1,hp.2.2.trans (hright ε hε).le⟩
  have hnorm (ε : ℝ) (hε : ε ∈ J) :
      Model2.IsCenterNormalized (centreTriangle a (uEps ε)) (r ε) := by
    constructor
    · ext p
      constructor
      · rintro ⟨hp,hzero⟩
        refine ⟨hp,?_⟩
        by_contra hncen
        have hrpos := (backward ε (hStar hε)).2.2.2.2.2.1 p (hTsub ε hε hp) hncen
        linarith
      · rintro ⟨hp,hdiag⟩
        exact ⟨hp,(hcen ε hε p ⟨hTsub ε hε hp,hdiag⟩).1⟩
    · intro t ht
      rw [Model2.partialV_subset (hTsub ε hε) (uniqueDiffOn_centreTriangle (hleft ε hε))
        ht ((hs ε hε).2.2.2.1.differentiableOn (by norm_num) _ (hTsub ε hε ht))]
      exact (hcen ε hε (t,t) ⟨hTsub ε hε ht,rfl⟩).2.2.1
  have hΩ (ε : ℝ) (hε : ε ∈ J) (t : ℝ) (ht : t ∈ Icc a (uEps ε)) : Ω ε (t,t)=1 :=
    (hcen ε hε (t,t) ⟨⟨ht.1,ht.2,le_rfl,ht.2.trans (hright ε hε).le⟩,rfl⟩).2.1
  obtain ⟨T,hT⟩ := hJ.bddAbove_image hXcont
  let L := max 0 (T-a)
  have hL : 0 ≤ L := le_max_left _ _
  have hspan (ε : ℝ) (hε : ε ∈ J) : X ε-a ≤ L :=
    (sub_le_sub_right (hT (mem_image_of_mem X hε)) a).trans (le_max_right _ _)
  obtain ⟨C,hC,first⟩ := bncdThm_transfer_canonical_first_rows hn hΛ hvStar hJ₁ hleft hright hs hFirstRows
  obtain ⟨M,_,rows⟩ := bncdThm_transfer_canonical_interior_rows
    (δ := δ/4) hn hΛ hvStar hJ₁ hleft hright hs hPieceRows
  obtain ⟨m,hm,radial⟩ := hBncdR
  obtain ⟨_,hδ,near⟩ := hBnc09Thm
  let A := max 0 (8*K_L+C_Q)
  let B := max C M
  let μ := min m (Real.exp (-C))
  have hCB : C ≤ B := le_max_left _ _
  have hMB : M ≤ B := le_max_right _ _
  refine bn05f_from_off_near_rows (A := A) hδ hm (hC.le.trans hCB) (le_max_left _ _) hL hleft hright hspan
    hs hnorm hΩ (fun ε hε p hp => (radial ε hε p hp).2.1) hwidth ?_ ?_ ?_ ?_
    (show 0 < μ from lt_min hm (Real.exp_pos _)) ?_ hCharts
  · intro ε hε p hp
    simpa using (first ε hε p hp (Ω ε) (by simp) 0 0 (by omega)).trans hCB
  · intro ε hε p hp f hf
    have hf' : f ∈ [r ε,φ ε,(fun q => Real.log (Ω ε q)),Ω ε] := by
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hf ⊢
      rcases hf with rfl | rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (Or.inl rfl))
    refine ⟨?_,?_,?_⟩
    · simpa using (first ε hε p hp f hf' 0 0 (by omega)).trans hCB
    · change |partialU (kM a (uEps ε) (X ε)) f p| ≤ B
      simpa only [Function.iterate_one,Function.iterate_zero,id_eq] using
        (first ε hε p hp f hf' 1 0 (by omega)).trans hCB
    · change |partialV (kM a (uEps ε) (X ε)) f p| ≤ B
      simpa only [Function.iterate_one,Function.iterate_zero,id_eq] using
        (first ε hε p hp f hf' 0 1 (by omega)).trans hCB
  · intro ε hε p hp hgap f hf i hi j hij
    have hf' : f ∈ [r ε,φ ε,(fun q => Real.log (Ω ε q)),Ω ε] := by
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hf ⊢
      rcases hf with rfl | rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (Or.inl rfl))
    have hgap' : δ/4 < p.2-p.1 := by linarith
    exact (rows ε hε p hp hgap' f hf' i hi j hij).trans hMB
  · intro ε hε p hp hd
    obtain ⟨hscalar,hjets,_⟩ := near ε hε p hp hd
    refine ⟨le_trans ?_ (le_max_right _ _),?_⟩
    · linarith [abs_nonneg (wordPartial (bnc04Domain a (uEps ε) (X ε)) [true,true,false] (φ ε) p),
        abs_nonneg (wordPartial (bnc04Domain a (uEps ε) (X ε)) [true,true,true] (φ ε) p)]
    · intro w hw
      have hj := hjets w hw
      have hf := abs_nonneg (wordPartial (bnc04Domain a (uEps ε) (X ε)) w (φ ε) p)
      have hω := abs_nonneg (wordPartial (bnc04Domain a (uEps ε) (X ε)) w
        (fun q => Real.log (Ω ε q)) p)
      exact ⟨(show _ ≤ 8*K_L+C_Q by linarith).trans (le_max_right _ _),
        (show _ ≤ 8*K_L+C_Q by linarith).trans (le_max_right _ _)⟩
  · intro ε hε p hp
    have hlog : |Real.log (Ω ε p)| ≤ C := by
      simpa using first ε hε p hp (fun q => Real.log (Ω ε q)) (by simp) 0 0 (by omega)
    have hpos := (hs ε hε).2.2.2.2.2.1 p hp
    have hExp : Real.exp (-C) ≤ Ω ε p := by
      simpa only [Real.exp_log hpos] using Real.exp_le_exp.mpr (abs_le.mp hlog).1
    exact ⟨(min_le_right _ _).trans hExp,(min_le_left _ _).trans (radial ε hε p hp).1⟩

end CriticalCollapse.BnChainC
