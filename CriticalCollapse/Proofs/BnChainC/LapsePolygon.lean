module

public import CriticalCollapse.Proofs.BnChainC.ThirdPolygon

@[expose] public section

set_option autoImplicit false

namespace CriticalCollapse.BnChainC

open Set Bnc181 GGGou2

/-- Graph node BNC-08#step-4: the
actual third lapse derivative is bounded on the entire source
polygon uniformly over the parameter family. The scalar third
derivatives have already been obtained by scalar transport and (D);
the squared-lapse second derivative comes from steps 1–3. All
characteristic rectangles, positive radii, initial values and
within-domain jet transfers are derived inside the proof. -/
theorem bnc08_third_lapse_on_polygon
    {Λ a δ m C A L : ℝ} {J : Set ℝ} {c X : ℝ → ℝ}
    {Ω r φ : ℝ → ℝ × ℝ → ℝ}
    (hδ : 0 < δ) (hm : 0 < m) (hC : 0 ≤ C) (hA : 0 ≤ A)
    (hleft : ∀ ε ∈ J, a < c ε) (hspan : ∀ ε ∈ J, X ε-a ≤ L)
    (hs : ∀ ε ∈ J, IsDoubleNullSolution 3 Λ (bnc04Domain a (c ε) (X ε)) (Ω ε) (r ε) (φ ε))
    (hrad : ∀ ε ∈ J, ∀ p ∈ bnc04Domain a (c ε) (X ε), m*(p.2-p.1) ≤ r ε p)
    (hP : ∀ ε ∈ J, ∀ w : List Bool, w.length ≤ 3 →
      ∀ p ∈ bnc04Domain a (c ε) (X ε), |wordPartial (bnc04Domain a (c ε) (X ε)) w (φ ε) p| ≤ C)
    (hΩ : ∀ ε ∈ J, ∀ p ∈ bnc04Domain a (c ε) (X ε),
      |partialU (bnc04Domain a (c ε) (X ε)) (partialU (bnc04Domain a (c ε) (X ε)) (Ω ε)) p| ≤ C)
    (hnear : ∀ ε ∈ J, ∀ p ∈ bnc04Domain a (c ε) (X ε), p.2-p.1 ≤ δ →
      |wordPartial (bnc04Domain a (c ε) (X ε)) [true,true,true]
        (fun q => Real.log (Ω ε q)) p| ≤ A) :
    let S := max A (A+(4*C^2+|Λ|/2*C)*L)
    0 ≤ S ∧ ∀ ε ∈ J, ∀ p ∈ bnc04Domain a (c ε) (X ε),
      |wordPartial (bnc04Domain a (c ε) (X ε)) [true,true,true]
        (fun q => Real.log (Ω ε q)) p| ≤ S := by
  intro S
  refine ⟨hA.trans (le_max_left _ _),?_⟩
  intro ε hε p hp
  by_cases hnearP : p.2-p.1 ≤ δ
  · exact (hnear ε hε p hp hnearP).trans (le_max_left _ _)
  have hgap : δ < p.2-p.1 := lt_of_not_ge hnearP
  let D := bnc04Domain a (c ε) (X ε)
  let b := min (c ε) (p.1+δ/2)
  let Q := Icc a b ×ˢ Icc (p.1+δ) p.2
  obtain ⟨hab,hu,hQD,hQoff⟩ := bnc08_characteristic_box (hleft ε hε) hδ hp
  have hv : p.1+δ < p.2 := by linarith
  have hQ : UniqueDiffOn ℝ Q := (uniqueDiffOn_Icc hab).prod (uniqueDiffOn_Icc hv)
  have hsQ := Model2.isDoubleNullSolution_mono (hs ε hε) hQD hQ
  have hpQ : p ∈ Q := ⟨hu,by constructor <;> linarith⟩
  have hrQ : ∀ q ∈ Q, 0 < r ε q := by
    intro q hq
    exact (mul_pos hm (sub_pos.mpr (hQoff q hq))).trans_le (hrad ε hε q (hQD hq))
  have ep (w : List Bool) (hw : w.length ≤ 3) (q : ℝ × ℝ) (hq : q ∈ Q) :
      |wordPartial Q w (φ ε) q| ≤ C := by
    rw [GtCore148.gt22_words_subset hQD hQ (hs ε hε).2.1 w
      ((hs ε hε).2.2.2.2.1.of_le (by exact_mod_cast hw)) hq]
    exact hP ε hε w hw q (hQD hq)
  have eΩ (q : ℝ × ℝ) (hq : q ∈ Q) :
      |wordPartial Q [true,true] (Ω ε) q| ≤ C := by
    rw [GtCore148.gt22_words_subset hQD hQ (hs ε hε).2.1 [true,true]
      ((hs ε hε).2.2.1.of_le (by norm_num)) hq]
    exact hΩ ε hε q (hQD hq)
  have cw : ContDiffOn ℝ 3 (fun q => Real.log (Ω ε q)) D :=
    (hs ε hε).2.2.1.log (fun q hq => ((hs ε hε).2.2.2.2.2.1 q hq).ne')
  have ew (q : ℝ × ℝ) (hq : q ∈ Q) :
      wordPartial Q [true,true,true] (fun q => Real.log (Ω ε q)) q=
        wordPartial D [true,true,true] (fun q => Real.log (Ω ε q)) q :=
    GtCore148.gt22_words_subset hQD hQ (hs ε hε).2.1 [true,true,true] cw hq
  have hi : (p.1,p.1+δ) ∈ Q := ⟨hu,le_rfl,by linarith⟩
  have hinit : |wordPartial Q [true,true,true] (fun q => Real.log (Ω ε q)) (p.1,p.1+δ)| ≤ A := by
    rw [ew _ hi]
    exact hnear ε hε _ (hQD hi) (by dsimp; linarith)
  have est := bnc08_third_lapse_rectangle hab hv hu hC hA
    (show p.2-(p.1+δ) ≤ L by linarith [hp.1,hp.2.2.2,hspan ε hε]) hsQ hrQ
    (fun q hq => ⟨ep [true] (by simp) q hq,ep [false] (by simp) q hq,
      ep [true,true] (by simp) q hq,ep [true,false] (by simp) q hq,
      ep [true,true,true] (by simp) q hq,ep [true,true,false] (by simp) q hq,eΩ q hq⟩)
    hinit p.2 ⟨by linarith,le_rfl⟩
  change |wordPartial Q [true,true,true] (fun q => Real.log (Ω ε q)) p| ≤ _ at est
  rw [ew p hpQ] at est
  exact est.trans (le_max_right _ _)

end CriticalCollapse.BnChainC
