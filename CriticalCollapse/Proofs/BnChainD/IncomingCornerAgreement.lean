module

public import CriticalCollapse.Proofs.B03265.CornerRoot
public import CriticalCollapse.Proofs.BnChainC.LeftStripBounds
public import CriticalCollapse.Proofs.GtCore148.HigherWords
public import CriticalCollapse.Proofs.Model2.Restrict

@[expose] public section
set_option autoImplicit false

namespace CriticalCollapse.BnChainD

open Set B03265 Bnc181 GGGou2 GtCt14 CentreExt BnChainC Gcc258 SmallSet2.Unique

/-- Graph node BNC09-06. Agreement of values on the
closed centre triangle gives agreement of all second-order incoming
jets on the quadrant edge. All derivatives are taken within their
respective two-dimensional carriers, including at the common vertex. -/
theorem bnc0906_incoming_jets_of_triangle_agreement
    {c δ η σ : ℝ} (hη : 0 < η) (hηδ : η ≤ δ) (hδσ : δ ≤ σ)
    {A : Set (ℝ × ℝ)} (hA : UniqueDiffOn ℝ A)
    (hTA : centreTriangle (c-δ) c ⊆ A) (hQA : cornerNullRectangle c η η ⊆ A)
    {f g : ℝ × ℝ → ℝ}
    (hf : ContDiffOn ℝ 2 f A) (hg : ContDiffOn ℝ 2 g (centreTriangle (c-σ) (c+σ)))
    (heq : EqOn f g (centreTriangle (c-δ) c)) :
    ∀ u ∈ Icc (c-η) c, ∀ w : List Bool, w.length ≤ 2 →
      wordPartial (cornerNullRectangle c η η) w f (u,c) =
        wordPartial (centreTriangle (c-σ) (c+σ)) w g (u,c) := by
  have hσ : 0 < σ := hη.trans_le (hηδ.trans hδσ)
  have hT := uniqueDiffOn_centreTriangle (show c-δ < c by linarith)
  have hS := uniqueDiffOn_centreTriangle (show c-σ < c+σ by linarith)
  have hQ : UniqueDiffOn ℝ (cornerNullRectangle c η η) :=
    (uniqueDiffOn_Icc (show c-η < c by linarith)).prod
      (uniqueDiffOn_Icc (show c < c+η by linarith))
  have hTS : centreTriangle (c-δ) c ⊆ centreTriangle (c-σ) (c+σ) :=
    fun _ p => ⟨(by linarith : c-σ ≤ c-δ).trans p.1,p.2.1,
      p.2.2.trans (le_add_of_nonneg_right hσ.le)⟩
  intro u hu w hw
  have hpT : (u,c) ∈ centreTriangle (c-δ) c := ⟨by linarith [hu.1],hu.2,le_rfl⟩
  have hpQ : (u,c) ∈ cornerNullRectangle c η η := ⟨hu,le_rfl,by linarith⟩
  have hk : (w.length : WithTop ℕ∞) ≤ 2 := by exact_mod_cast hw
  exact (GtCore148.gt22_words_subset hQA hQ hA w (hf.of_le hk) hpQ).trans
    ((GtCore148.gt22_words_subset hTA hT hA w (hf.of_le hk) hpT).symm.trans
      ((bnc0901B_words_congr heq w hpT).trans
        (GtCore148.gt22_words_subset hTS hT hS w (hg.of_le hk) hpT)))

/-- Graph node BNC09-06. Apply the landed reference
solution to transfer the actual radius, log-lapse and scalar jets from
the common incoming triangle to the BNC09-03 data edge. -/
theorem bnc0906_reference_incoming_jets
    {q Λ a εa εb ε₂ εStar ε δ η : ℝ} {P : ℝ → Prop}
    (hq : 0 ≤ q) (hΛ : Λ < 0) (hab : εa ≤ εb)
    (hJ : Icc εa εb ⊆ Ioo 0 (bncFamilyCutoff (Elem.eps1 a) ε₂ εStar P))
    (ha : a < 0) (ha1 : |a| < 1) (hε : ε ∈ Icc εa εb)
    (hη : 0 < η) (hηδ : η ≤ δ) (hδ : δ ≤ bncCornerEta0 q Λ a εa εb)
    {A : Set (ℝ × ℝ)} {Ω r φ : ℝ × ℝ → ℝ}
    (hs : IsDoubleNullSolution 2 Λ A Ω r φ) :
    let c := Elem.uEps ε
    let σ := bncCornerEta0 q Λ a εa εb
    let R := bncCornerSigma q Λ a εa εb ε
    let S := centreTriangle (c-σ) (c+σ)
    let T := centreTriangle (c-δ) c
    let Q := cornerNullRectangle c η η
    let ω := fun p => Real.log (Ω p)
    T ⊆ A → Q ⊆ A →
    (∀ p ∈ T, r p = toNullField R.1 p ∧ ω p = toNullField R.2.1 p ∧
      φ p = toNullField R.2.2 p) →
    ∀ u ∈ Icc (c-η) c, ∀ w : List Bool, w.length ≤ 2 →
      wordPartial Q w r (u,c) = wordPartial S w (toNullField R.1) (u,c) ∧
      wordPartial Q w ω (u,c) = wordPartial S w (toNullField R.2.1) (u,c) ∧
      wordPartial Q w φ (u,c) = wordPartial S w (toNullField R.2.2) (u,c) := by
  intro c σ R S T Q ω hTA hQA heq u hu w hw
  have href := (bnc0903_reference_spec hq hΛ hab hJ ha ha1 hε).1
  have hωref : ContDiffOn ℝ 2 (toNullField R.2.1) S := by
    have hexp : ContDiffOn ℝ 2 (fun p => Real.exp (toNullField R.2.1 p)) S :=
      href.2.2.1.of_le (by norm_num)
    have hlog := hexp.log (fun p _ => (Real.exp_pos (toNullField R.2.1 p)).ne')
    simpa only [Real.log_exp] using hlog
  exact ⟨bnc0906_incoming_jets_of_triangle_agreement hη hηδ hδ hs.2.1 hTA hQA
      (hs.2.2.2.1.of_le (by norm_num)) (href.2.2.2.1.of_le (by norm_num))
      (fun p hp => (heq p hp).1) u hu w hw,
    bnc0906_incoming_jets_of_triangle_agreement hη hηδ hδ hs.2.1 hTA hQA
      (hs.2.2.1.log (fun p hp => (hs.2.2.2.2.2.1 p hp).ne')) hωref
      (fun p hp => (heq p hp).2.1) u hu w hw,
    bnc0906_incoming_jets_of_triangle_agreement hη hηδ hδ hs.2.1 hTA hQA
      hs.2.2.2.2.1 href.2.2.2.2.1 (fun p hp => (heq p hp).2.2) u hu w hw⟩

end CriticalCollapse.BnChainD
