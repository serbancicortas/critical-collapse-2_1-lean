module

public import CriticalCollapse.Proofs.BnChainA.MarchingDomains
public import CriticalCollapse.Proofs.BnChainA.MarchingStrip
public import CriticalCollapse.Proofs.C3xCont212.RectangleData

@[expose] public section
namespace CriticalCollapse.BnChainA
open Set Goursat GtCore148

/-- Graph node BNC09-Rp-LOC#marching, first actual strip
. The first strip is built from the source cone
and the reference base, without treating a zero-width rectangle as a
frozen solution domain. Its overlap with the base is identified by
GT-17 and pasted with all C3/C4 jets and all five equations retained. -/
theorem bnc09RpLoc_march_first {Λ c H ρ D : ℝ}
    (hρ : 0 < ρ) (hρH : ρ < H) (hD : 0 ≤ D) :
    let a := aStarGT10 |Λ| (ρ/16) H D
    let e := min a H
    let B := Icc (c-H) c ×ˢ Icc c (c+ρ)
    ∀ (X : ℝ × ℝ → ℝ × ℝ × ℝ) (XL : ℝ → ℝ × ℝ × ℝ),
    IsDoubleNullSolution 3 Λ B
      (fun p => Real.exp (X p).2.1) (fun p => (X p).1) (fun p => (X p).2.2) →
    (∀ p ∈ B, (p.2-p.1)/4 ≤ (X p).1) →
    (∀ v ∈ Icc c (c+ρ), X (c,v)=XL v) →
    ContDiffOn ℝ 3 XL (Icc c (c+H)) →
    ContDiffOn ℝ 4 (fun v => (XL v).1) (Icc c (c+H)) →
    (∀ v ∈ Icc c (c+H), (v-c)/4 ≤ (XL v).1) →
    (∀ v ∈ Icc c (c+H), edgeRay (Icc c (c+H)) XL v=0) →
    (∀ u ∈ Icc (c-e) c,
      ‖derivWithin (fun t => X (t,c+ρ/2)) (Icc (c-e) c) u‖ ≤ D) →
    (∀ v ∈ Icc (c+ρ/2) (c+H), ‖XL v‖ ≤ D ∧
      ‖derivWithin XL (Icc (c+ρ/2) (c+H)) v‖ ≤ D) →
    ∃ Z : ℝ × ℝ → ℝ × ℝ × ℝ,
      IsDoubleNullSolution 3 Λ (bncMarchDomain c H ρ e)
        (fun p => Real.exp (Z p).2.1) (fun p => (Z p).1) (fun p => (Z p).2.2) ∧
      EqOn Z X B ∧ (∀ v ∈ Icc c (c+H), Z (c,v)=XL v) ∧
      (∀ p ∈ bncMarchStrip c H ρ 0 e, ρ/16 ≤ (Z p).1) ∧ 0 < e := by
  classical
  intro a e B X XL hX hr heL cL rL hrL rayL hdB hdL
  have hH : 0 < H := hρ.trans hρH
  have ha : 0 < a := aStarGT10_pos (abs_nonneg _) (by positivity) hH.le hD
  have he : 0 < e := lt_min ha hH
  have heH : e ≤ H := min_le_right _ _
  let W := bncMarchStrip c H ρ 0 e
  let XB := fun u => X (u,c+ρ/2)
  have hmB : MapsTo (fun u => (u,c+ρ/2)) (Icc (c-e) c) B := by
    intro u hu
    exact ⟨⟨by linarith [hu.1],hu.2⟩,⟨by linarith,by linarith⟩⟩
  have cr : ContDiffOn ℝ 4 (fun p => (X p).1) B := hX.2.2.2.1
  have cw : ContDiffOn ℝ 3 (fun p => (X p).2.1) B := by
    have hh := hX.2.2.1.log (fun p _ => (Real.exp_pos (X p).2.1).ne')
    have he : (fun p => Real.log (Real.exp (X p).2.1))=(fun p => (X p).2.1) :=
      funext (fun _ => Real.log_exp _)
    rwa [he] at hh
  have cp : ContDiffOn ℝ 3 (fun p => (X p).2.2) B := hX.2.2.2.2.1
  have cx : ContDiffOn ℝ 3 X B := by
    simpa only [Prod.eta] using (cr.of_le (by norm_num)).prodMk (cw.prodMk cp)
  have cB : ContDiffOn ℝ 3 XB (Icc (c-e) c) := cx.comp (by fun_prop) hmB
  have rB : ContDiffOn ℝ 4 (fun u => (XB u).1) (Icc (c-e) c) := cr.comp (by fun_prop) hmB
  have sub : Icc (c+ρ/2) (c+H) ⊆ Icc c (c+H) := by
    intro v hv
    exact ⟨by linarith [hv.1],hv.2⟩
  have rayB : ∀ u ∈ Icc (c-e) c, edgeRay (Icc (c-e) c) XB u=0 := by
    have hu : c ≠ c-e := by linarith
    have hv : c+ρ/2 ≠ c+ρ := by linarith
    have he := bnc09RpLoc_trace_constraints hu hv
      (Model2.isDoubleNullSolution_mono hX
        (by
          rw [uIcc_of_ge (by linarith : c-e ≤ c),uIcc_of_le (by linarith : c+ρ/2 ≤ c+ρ)]
          intro p hp
          exact ⟨⟨by linarith [hp.1.1],hp.1.2⟩,⟨by linarith [hp.2.1],hp.2.2⟩⟩)
        ((Goursat.uniqueDiffOn_uIcc_of_ne hu).prod (Goursat.uniqueDiffOn_uIcc_of_ne hv)))
    simpa only [uIcc_of_ge (by linarith : c-e ≤ c)] using he.1
  have rayL' : ∀ v ∈ Icc (c+ρ/2) (c+H), edgeRay (Icc (c+ρ/2) (c+H)) XL v=0 := by
    intro v hv
    exact (C3xCont212.gtContR0_edgeRay_restrict sub
      (uniqueDiffOn_Icc (by linarith)) (uniqueDiffOn_Icc (by linarith))
      (cL.of_le (by norm_num)) hv).trans (rayL v (sub hv))
  obtain ⟨Y,hY,hrY,edgeL,edgeB,_⟩ := bnc09RpLoc_new_strip hρ hρH hD le_rfl hH XB XL
    (by simpa only [sub_zero] using heL (c+ρ/2) ⟨by linarith,by linarith⟩)
    (by intro v hv; have hh := hrL v (sub hv); linarith [hv.1])
    (by simpa only [sub_zero,zero_add] using cB) (cL.mono sub)
    (by simpa only [sub_zero,zero_add] using rB) (rL.mono sub)
    (by simpa only [sub_zero,zero_add] using hdB) hdL
    (by simpa only [sub_zero,zero_add] using rayB) rayL'
  simp only [sub_zero,zero_add] at hY hrY edgeL edgeB
  have wEq : W=Icc (c-e) c ×ˢ Icc (c+ρ/2) (c+H) := by
    simp only [W,bncMarchStrip,sub_zero]
  rw [← wEq] at hY hrY
  have inter : B ∩ W = Icc (c-e) c ×ˢ Icc (c+ρ/2) (c+ρ) := by
    ext p
    simp only [B,W,bncMarchStrip,sub_zero,mem_inter_iff,mem_prod,mem_Icc]
    constructor
    · intro hp
      exact ⟨hp.2.1,⟨hp.2.2.1,hp.1.2.2⟩⟩
    · intro hp
      exact ⟨⟨⟨by linarith [hp.1.1],hp.1.2⟩,⟨by linarith [hp.2.1],hp.2.2⟩⟩,
        ⟨hp.1,⟨hp.2.1,by linarith [hp.2.2]⟩⟩⟩
  have eqI : ∀ p ∈ B ∩ W,
      (X p).1=(Y p).1 ∧ (X p).2.1=(Y p).2.1 ∧ (X p).2.2=(Y p).2.2 := by
    have hu : c ≠ c-e := by linarith
    have hv : c+ρ/2 ≠ c+ρ := by linarith
    have eU : uIcc c (c-e)=Icc (c-e) c := uIcc_of_ge (by linarith)
    have eV : uIcc (c+ρ/2) (c+ρ)=Icc (c+ρ/2) (c+ρ) := uIcc_of_le (by linarith)
    have hsub : uIcc c (c-e) ×ˢ uIcc (c+ρ/2) (c+ρ) ⊆ B ∩ W := by
      rw [eU,eV,inter]
    have he := bnc09RpLoc_overlap_agreement (by positivity : 0<ρ/16) hu hv hX hY
      (fun p hp => (hsub hp).1) (fun p hp => (hsub hp).2)
      (by
        intro p hp
        have hi := hsub hp
        have hh := hr p hi.1
        rw [inter] at hi
        linarith [hi.1.2,hi.2.1])
      (fun p hp => hrY p (hsub hp).2)
      (by
        intro v hv
        rw [eV] at hv
        have he := (heL v ⟨by linarith [hv.1],hv.2⟩).trans
          (edgeL v ⟨hv.1,by linarith [hv.2]⟩).symm
        exact ⟨congrArg Prod.fst he,congrArg (fun t => t.2.1) he,congrArg (fun t => t.2.2) he⟩)
      (by
        intro u hu
        rw [eU] at hu
        have he := (edgeB u hu).symm
        exact ⟨congrArg Prod.fst he,congrArg (fun t => t.2.1) he,congrArg (fun t => t.2.2) he⟩)
    intro p hp
    exact he p (by rw [eU,eV,← inter]; exact hp)
  have hI : UniqueDiffOn ℝ (B ∩ W) := by
    rw [inter]
    exact (uniqueDiffOn_Icc (by linarith)).prod (uniqueDiffOn_Icc (by linarith))
  obtain ⟨hZ,_,eq₁,eq₂⟩ := bnc09RpLoc_glue_overlapping_solutions
    (isClosed_Icc.prod isClosed_Icc) (isClosed_Icc.prod isClosed_Icc) hI hX hY eqI
  let Z := fun p =>
    ((@ite ℝ (p ∈ B) (Classical.propDecidable _) (X p).1 (Y p).1),
     (@ite ℝ (p ∈ B) (Classical.propDecidable _) (X p).2.1 (Y p).2.1),
     (@ite ℝ (p ∈ B) (Classical.propDecidable _) (X p).2.2 (Y p).2.2))
  have zb : EqOn Z X B := by
    intro p hp
    simpa only [Z,B] using Prod.ext (eq₁.1 hp) (Prod.ext (eq₁.2.1 hp) (eq₁.2.2 hp))
  have zw : EqOn Z Y W := by
    intro p hp
    simpa only [Z,B] using Prod.ext (eq₂.1 hp) (Prod.ext (eq₂.2.1 hp) (eq₂.2.2 hp))
  have union : B ∪ W = bncMarchDomain c H ρ e := by
    ext p
    simp only [B,W,bncMarchStrip,bncMarchDomain,sub_zero,mem_union,mem_prod,mem_Icc]
    constructor
    · rintro (hb | hw)
      · exact Or.inl hb
      · exact Or.inr ⟨hw.1,⟨by linarith [hw.2.1],hw.2.2⟩⟩
    · rintro (hb | hr)
      · exact Or.inl hb
      · by_cases hv : p.2 ≤ c+ρ
        · exact Or.inl ⟨⟨by linarith [hr.1.1],hr.1.2⟩,⟨hr.2.1,hv⟩⟩
        · exact Or.inr ⟨hr.1,⟨by linarith,hr.2.2⟩⟩
  refine ⟨Z,?_,zb,?_,?_,he⟩
  · rw [← union]
    simpa only [Z,B,W,bncMarchStrip] using hZ
  · intro v hv
    by_cases hvρ : v ≤ c+ρ
    · exact (zb ⟨⟨by linarith,le_rfl⟩,hv.1,hvρ⟩).trans (heL v ⟨hv.1,hvρ⟩)
    · exact (zw ⟨⟨by linarith,by simp⟩,by linarith,hv.2⟩).trans
        (edgeL v ⟨by linarith,hv.2⟩)
  · intro p hp
    rw [congrArg Prod.fst (zw hp)]
    exact hrY p hp

end CriticalCollapse.BnChainA
