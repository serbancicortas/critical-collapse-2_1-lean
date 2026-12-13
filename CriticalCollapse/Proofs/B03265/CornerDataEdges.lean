module

public import CriticalCollapse.Proofs.B03265.CornerInitialProfile
public import CriticalCollapse.Proofs.YClass.Basic

@[expose] public section
namespace CriticalCollapse.B03265
open Set GGGou2

/-- Graph node BNC09-03, incoming edge calculus:
within-rectangle vertical jets are the within-interval derivatives of
the actual incoming trace, including both endpoints. -/
theorem bnc0903_incoming_derivatives {c x y : ℝ} (hx : 0 < x) (hy : 0 < y)
    {f : ℝ × ℝ → ℝ}
    (hf : ContDiffOn ℝ 2 f (cornerNullRectangle c x y)) :
    ∀ t ∈ Icc 0 y,
      derivWithin (fun s => f (c,c+s)) (Icc 0 y) t =
        partialV (cornerNullRectangle c x y) f (c,c+t) ∧
      iteratedDerivWithin 2 (fun s => f (c,c+s)) (Icc 0 y) t =
        partialV (cornerNullRectangle c x y)
          (partialV (cornerNullRectangle c x y) f) (c,c+t) := by
  let D := cornerNullRectangle c x y
  have hm : MapsTo (fun s : ℝ => ((c,c+s) : ℝ × ℝ)) (Icc 0 y) D := by
    intro t ht
    exact ⟨⟨by linarith,le_rfl⟩,⟨by linarith [ht.1],by linarith [ht.2]⟩⟩
  have hd {g : ℝ × ℝ → ℝ} (hg : DifferentiableOn ℝ g D) (t : ℝ) (ht : t ∈ Icc 0 y) :
      HasDerivWithinAt (fun s => g (c,c+s)) (partialV D g (c,c+t)) (Icc 0 y) t := by
    have hγ : HasDerivAt (fun s : ℝ => ((c,c+s) : ℝ × ℝ)) ((0:ℝ),(1:ℝ)) t :=
      (hasDerivAt_const t c).prodMk ((hasDerivAt_id' t).const_add c)
    exact (hg _ (hm ht)).hasFDerivWithinAt.comp_hasDerivWithinAt t hγ.hasDerivWithinAt hm
  have hu : UniqueDiffOn ℝ D :=
    (uniqueDiffOn_Icc (by linarith : c-x<c)).prod (uniqueDiffOn_Icc (by linarith : c<c+y))
  have hV : DifferentiableOn ℝ (partialV D f) D :=
    (DoubleNull.contDiffOn_partialV (n := 1) hf hu).differentiableOn (by norm_num)
  have he : EqOn (derivWithin (fun s => f (c,c+s)) (Icc 0 y))
      (fun s => partialV D f (c,c+s)) (Icc 0 y) := by
    intro t ht
    exact (hd (hf.differentiableOn (by norm_num)) t ht).derivWithin (uniqueDiffOn_Icc hy t ht)
  intro t ht
  refine ⟨he ht,?_⟩
  rw [iteratedDerivWithin_succ,iteratedDerivWithin_one]
  exact ((hd hV t ht).congr_of_mem (fun s hs => he hs) ht).derivWithin
    (uniqueDiffOn_Icc hy t ht)

/-- Graph node BNC09-03, incoming data-to-jet conversion: a C³ incoming trace with norm at most K controls its value and
the two tangential jets used by the actual a priori estimate. -/
theorem bnc0903_incoming_bounds {c x y K : ℝ} (hx : 0 < x) (hy : 0 < y)
    {f : ℝ × ℝ → ℝ} (hf : ContDiffOn ℝ 2 f (cornerNullRectangle c x y))
    (htrace : ContDiffOn ℝ 3 (fun s => f (c,c+s)) (Icc 0 y))
    (hK : YClass.ckNorm 3 y (fun s => f (c,c+s)) ≤ K) :
    ∀ t ∈ Icc 0 y, |f (c,c+t)| ≤ K ∧
      |partialV (cornerNullRectangle c x y) f (c,c+t)| ≤ K ∧
      |partialV (cornerNullRectangle c x y)
        (partialV (cornerNullRectangle c x y) f) (c,c+t)| ≤ K := by
  intro t ht
  have he := bnc0903_incoming_derivatives hx hy hf t ht
  refine ⟨?_,?_,?_⟩
  · exact (YClass.abs_le_ckNorm (k := 3) htrace (j := 0) (by norm_num) ht).trans hK
  · rw [← he.1]
    simpa only [iteratedDerivWithin_one] using
      (YClass.abs_le_ckNorm (k := 3) htrace (j := 1) (by norm_num) ht).trans hK
  · rw [← he.2]
    exact (YClass.abs_le_ckNorm (k := 3) htrace (j := 2) (by norm_num) ht).trans hK

/-- Graph node BNC09-03, outgoing data-to-jet conversion: order-two agreement, including transversal words, transfers
the uniform source C² bound to every actual edge jet. -/
theorem bnc0903_outgoing_bounds {D S E : Set (ℝ × ℝ)}
    (hc : IsCompact S) (hu : UniqueDiffOn ℝ S) (hcl : S ⊆ closure (interior S))
    {f g : ℝ × ℝ → ℝ} (hg : ContDiffOn ℝ 2 g S) {K : ℝ}
    (hK : Inv.fieldCkNorm 2 S g ≤ K) (hES : E ⊆ S)
    (he : ∀ w : List Bool, w.length ≤ 2 →
      EqOn (wordPartial D w f) (wordPartial S w g) E) :
    ∀ p ∈ E, ∀ w : List Bool, w.length ≤ 2 → |wordPartial D w f p| ≤ K := by
  intro p hp w hw
  rw [he w hw hp]
  exact (bnc0903_word_le_ckNorm hc hu hcl hg w hw (hES hp)).trans hK

end CriticalCollapse.B03265
