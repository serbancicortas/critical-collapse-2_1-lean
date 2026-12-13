module

public import CriticalCollapse.Proofs.BnChainC.Step5Transport
public import CriticalCollapse.Proofs.BnChainC.ScalarPolygon

@[expose] public section

set_option autoImplicit false

namespace CriticalCollapse.BnChainC

open Set Bnc181 GGGou2

/-- Graph node BNC-08#step-5: the
xi-heavy mixed rows in (D) can be used in the actual source order
V^j U, with commutation valid within the closed source domain. -/
theorem bnc08_step5_mixed_order {Λ : ℝ} {D : Set (ℝ × ℝ)}
    {Ω r φ : ℝ × ℝ → ℝ} (hs : IsDoubleNullSolution 3 Λ D Ω r φ)
    (hcl : D ⊆ closure (interior D)) {p : ℝ × ℝ} (hp : p ∈ D)
    {j : ℕ} (hj : j ≤ 2) :
    ((partialV D)^[j] (partialU D φ)) p=partialU D ((partialV D)^[j] φ) p := by
  interval_cases j
  · rfl
  · exact Calc.partialV_partialU_comm hs.2.1 hcl
      (hs.2.2.2.2.1.of_le (by norm_num)) hp
  · have he := wordPartial_eq_canonical hs.2.1 hcl [false,false,true]
      hs.2.2.2.2.1 (by simp) hp
    simpa only [wordPartial,List.count_cons_self,List.count_cons_of_ne (by decide : false ≠ true),
      List.count_cons_of_ne (by decide : true ≠ false),List.count_nil,
      Function.iterate_succ_apply,Function.iterate_zero,id_eq,Function.iterate_one] using he

/-- Graph node BNC-08#step-5: a pure
ingoing derivative word is exactly the iterate of the frozen partial. -/
theorem bnc08_vword (D : Set (ℝ × ℝ)) (j : ℕ) (f : ℝ × ℝ → ℝ) :
    wordPartial D (List.replicate j false) f=(partialV D)^[j] f := by
  induction j with
  | zero => rfl
  | succ j ih => simp only [List.replicate_succ,wordPartial,ih,Function.iterate_succ_apply']

/-- Graph node BNC-08#step-5:
derive the uniform third-log-lapse bound on the actual exterior
portion of every backward polygon by integration from its outgoing
cone. The complete closed rectangle and every ambient derivative
transfer are constructed. Only scalar xi-heavy rows, second lapse
rows and actual Def.6.1 outgoing initial values enter; the repaired
third-lapse bound is never used as an input. -/
theorem bnc08_step5_on_polygon
    {Λ a C A L : ℝ} {J : Set ℝ} {c X v0 : ℝ → ℝ}
    {Ω r φ : ℝ → ℝ × ℝ → ℝ}
    (hC : 0 ≤ C) (hleft : ∀ ε ∈ J, a < c ε)
    (hv0 : ∀ ε ∈ J, c ε < v0 ε) (hwidth : ∀ ε ∈ J, v0 ε < X ε)
    (hspan : ∀ ε ∈ J, c ε-a ≤ L)
    (hs : ∀ ε ∈ J, IsDoubleNullSolution 3 Λ (bnc04Domain a (c ε) (X ε)) (Ω ε) (r ε) (φ ε))
    (hpositive : ∀ ε ∈ J, ∀ p ∈ bnc04Domain a (c ε) (X ε), p.1 < p.2 → 0 < r ε p)
    (hMixed : ∀ ε ∈ J, ∀ p ∈ bnc04Domain a (c ε) (X ε), v0 ε ≤ p.2 → ∀ j ≤ 2,
      |partialU (bnc04Domain a (c ε) (X ε)) (((partialV (bnc04Domain a (c ε) (X ε)))^[j] (φ ε))) p| ≤ C)
    (hV : ∀ ε ∈ J, ∀ p ∈ bnc04Domain a (c ε) (X ε), v0 ε ≤ p.2 →
      ∀ j : ℕ, 1 ≤ j → j ≤ 3 → |((partialV (bnc04Domain a (c ε) (X ε)))^[j] (φ ε)) p| ≤ C)
    (hΩ : ∀ ε ∈ J, ∀ p ∈ bnc04Domain a (c ε) (X ε), v0 ε ≤ p.2 →
      |partialV (bnc04Domain a (c ε) (X ε)) (partialV (bnc04Domain a (c ε) (X ε)) (Ω ε)) p| ≤ C)
    (hdata : ∀ ε ∈ J, ∀ v ∈ Icc (v0 ε) (X ε),
      |((partialV (bnc04Domain a (c ε) (X ε)))^[3] (fun q => Real.log (Ω ε q))) (c ε,v)| ≤ A) :
    ∀ ε ∈ J, ∀ p ∈ bnc04Domain a (c ε) (X ε), v0 ε ≤ p.2 →
      |((partialV (bnc04Domain a (c ε) (X ε)))^[3] (fun q => Real.log (Ω ε q))) p| ≤
        A+(4*C^2+|Λ|/2*C)*L := by
  intro ε hε
  let D := bnc04Domain a (c ε) (X ε)
  let Q := Icc a (c ε) ×ˢ Icc (v0 ε) (X ε)
  have hQD : Q ⊆ D := by
    intro p hp
    exact ⟨hp.1.1,hp.1.2,(hp.1.2.trans (hv0 ε hε).le).trans hp.2.1,hp.2.2⟩
  have hQ : UniqueDiffOn ℝ Q :=
    (uniqueDiffOn_Icc (hleft ε hε)).prod (uniqueDiffOn_Icc (hwidth ε hε))
  have hsQ := Model2.isDoubleNullSolution_mono (hs ε hε) hQD hQ
  have hcl := Cext206.bn17_mem_closure_interior (hleft ε hε)
    ((hv0 ε hε).trans (hwidth ε hε))
  have ep (w : List Bool) (hw : w.length ≤ 3) (p : ℝ × ℝ) (hp : p ∈ Q) :
      wordPartial Q w (φ ε) p=wordPartial D w (φ ε) p :=
    GtCore148.gt22_words_subset hQD hQ (hs ε hε).2.1 w
      ((hs ε hε).2.2.2.2.1.of_le (by exact_mod_cast hw)) hp
  have cm : ∀ p ∈ Q, ∀ j ≤ 2, |((partialV Q)^[j] (partialU Q (φ ε))) p| ≤ C := by
    intro p hp j hj
    have hw : (List.replicate j false++[true]).length ≤ 3 := by simp; omega
    have he := ep (List.replicate j false++[true]) hw p hp
    simp only [GtCore148.gt22_word_append,bnc08_vword,wordPartial] at he
    rw [he,bnc08_step5_mixed_order (hs ε hε) hcl (hQD hp) hj]
    exact hMixed ε hε p (hQD hp) hp.2.1 j hj
  have cv : ∀ p ∈ Q, ∀ j : ℕ, 1 ≤ j → j ≤ 3 → |((partialV Q)^[j] (φ ε)) p| ≤ C := by
    intro p hp j hj1 hj3
    have he := ep (List.replicate j false) (by simpa using hj3) p hp
    simp only [bnc08_vword] at he
    rw [he]
    exact hV ε hε p (hQD hp) hp.2.1 j hj1 hj3
  have cΩ : ∀ p ∈ Q, |partialV Q (partialV Q (Ω ε)) p| ≤ C := by
    intro p hp
    have he := GtCore148.gt22_words_subset hQD hQ (hs ε hε).2.1 [false,false]
      ((hs ε hε).2.2.1.of_le (by norm_num)) hp
    change partialV Q (partialV Q (Ω ε)) p=partialV D (partialV D (Ω ε)) p at he
    rw [he]
    exact hΩ ε hε p (hQD hp) hp.2.1
  have cw : ContDiffOn ℝ 3 (fun q => Real.log (Ω ε q)) D :=
    (hs ε hε).2.2.1.log (fun p hp => ((hs ε hε).2.2.2.2.2.1 p hp).ne')
  have ew (p : ℝ × ℝ) (hp : p ∈ Q) :
      ((partialV Q)^[3] (fun q => Real.log (Ω ε q))) p=
        ((partialV D)^[3] (fun q => Real.log (Ω ε q))) p := by
    have he := GtCore148.gt22_words_subset hQD hQ (hs ε hε).2.1 [false,false,false] cw hp
    exact he
  have est := bnc08_step5_rectangle (hleft ε hε) (hwidth ε hε) hC (hspan ε hε) hsQ
    (fun p hp => hpositive ε hε p (hQD hp) ((hp.1.2.trans_lt (hv0 ε hε)).trans_le hp.2.1))
    cm cv cΩ (fun v hv => by rw [ew _ ⟨⟨(hleft ε hε).le,le_rfl⟩,hv⟩]; exact hdata ε hε v hv)
  intro p hp hpv
  have hpQ : p ∈ Q := ⟨⟨hp.1,hp.2.1⟩,⟨hpv,hp.2.2.2⟩⟩
  rw [← ew p hpQ]
  exact est p hpQ

end CriticalCollapse.BnChainC
