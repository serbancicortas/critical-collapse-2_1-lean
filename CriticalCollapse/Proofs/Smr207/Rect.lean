module

public import CriticalCollapse.Proofs.GGGou2.Full
public import CriticalCollapse.Proofs.SmallSet2.Uniqueness
public import CriticalCollapse.Proofs.Model2.Restrict
public import CriticalCollapse.Proofs.GtCore148.GoursatWave

@[expose] public section

namespace CriticalCollapse.Smr207

open Set Loc4 CentreExt Goursat GGGou2 GGGou SmallSet2.Unique

/-- Fundamental theorem of calculus along a slice of a rectangle edge, in the oriented
interval `uIcc a b`: if `G` has derivative `G'` within `uIcc a b` at each of its points and
`G'` is continuous there, then `G y - G x = ∫_x^y G'`. -/
theorem ftc_uIcc {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {a b x y : ℝ} (hx : x ∈ uIcc a b) (hy : y ∈ uIcc a b) {G G' : ℝ → E}
    (hG : ∀ t ∈ uIcc a b, HasDerivWithinAt G (G' t) (uIcc a b) t)
    (hG' : ContinuousOn G' (uIcc a b)) :
    G y - G x = ∫ t in x..y, G' t := by
  have hsub : uIcc x y ⊆ uIcc a b := uIcc_subset_uIcc hx hy
  symm
  apply intervalIntegral.integral_eq_sub_of_hasDeriv_right
  · exact fun t ht => (hG t (hsub ht)).continuousWithinAt.mono hsub
  · intro t ht
    have ht1 : min a b < t := lt_of_le_of_lt (le_min hx.1 hy.1) ht.1
    have ht2 : t < max a b := lt_of_lt_of_le ht.2 (max_le hx.2 hy.2)
    have hI : uIcc a b ∈ nhds t :=
      Filter.mem_of_superset (Ioo_mem_nhds ht1 ht2) Ioo_subset_Icc_self
    have ht' : t ∈ uIcc x y := Ioo_subset_Icc_self ht
    exact ((hG t (hsub ht')).hasDerivAt hI).hasDerivWithinAt
  · exact (hG'.mono hsub).intervalIntegrable

/-- GG-GOU bridge: a `C²` positive-radius solution of the reduced
wave system on a nondegenerate characteristic rectangle satisfies the integral identities
(H2) of GT-10(i), i.e. is an `IsIntegralWaveSolution`. -/
theorem isIntegral_of_c1Wave {Λ u₀ u₁ v₀ v₁ : ℝ} {X : ℝ × ℝ → ℝ × ℝ × ℝ}
    (hu : u₀ ≠ u₁) (hv : v₀ ≠ v₁)
    (hX2 : ContDiffOn ℝ 2 X (uIcc u₀ u₁ ×ˢ uIcc v₀ v₁))
    (hr : ∀ p ∈ uIcc u₀ u₁ ×ˢ uIcc v₀ v₁, 0 < (X p).1)
    (hw : IsC1WaveSolution Λ u₀ u₁ v₀ v₁ X
      (vectorU (uIcc u₀ u₁ ×ˢ uIcc v₀ v₁) X) (vectorV (uIcc u₀ u₁ ×ˢ uIcc v₀ v₁) X)) :
    IsIntegralWaveSolution Λ u₀ u₁ v₀ v₁ X := by
  let I := uIcc u₀ u₁
  let J := uIcc v₀ v₁
  let Q := I ×ˢ J
  let A := vectorU Q X
  let B := vectorV Q X
  let F : ℝ × ℝ → ℝ × ℝ × ℝ := fun p => waveF Λ (X p) (A p) (B p)
  have hQ : UniqueDiffOn ℝ Q := uniqueDiffOn_convex ((convex_uIcc _ _).prod (convex_uIcc _ _))
    (rectangle_interior_nonempty hu hv)
  have hXd : DifferentiableOn ℝ X Q := hX2.differentiableOn (by norm_num)
  obtain ⟨hXc, hAc, hBc, hdu, hdv, hdvA⟩ := hw
  have hF : ContinuousOn F Q :=
    (continuousOn_waveF Λ).comp (hXc.prodMk (hAc.prodMk hBc)) (fun p hp => (hr p hp).ne')
  have hmix := projected_mixed_derivatives hu hv (show IsC1WaveSolution Λ u₀ u₁ v₀ v₁ X A B from
    ⟨hXc, hAc, hBc, hdu, hdv, hdvA⟩) hr
  refine ⟨hX2.of_le (by norm_num), ?_, ?_⟩
  · intro p hp
    have h := ftc_uIcc (G := fun t => A (p.1, t)) (G' := fun t => F (p.1, t))
      (a := v₀) (b := v₁) (x := v₀) (y := p.2) left_mem_uIcc hp.2
      (fun t ht => hdvA (p.1, t) ⟨hp.1, ht⟩)
      (continuousOn_sliceV hF hp.1 subset_rfl)
    have : A p = A (p.1, v₀) + ∫ t in v₀..p.2, F (p.1, t) := by
      rw [← h]; abel
    exact this
  · intro p hp
    have hcomp : ∀ L : (ℝ × ℝ × ℝ) →L[ℝ] ℝ, ∀ q ∈ Q,
        HasDerivWithinAt (fun s => L (B (s, q.2))) (L (F q)) I q.1 := by
      intro L q hq
      refine ((hmix L).2 q hq).congr (fun s hs => ?_) ?_
      · exact (GtCore148.gt10_project_partials hQ hXd L (show (s, q.2) ∈ Q from ⟨hs, hq.2⟩)).2.symm
      · exact (GtCore148.gt10_project_partials hQ hXd L hq).2.symm
    let Lr : (ℝ × ℝ × ℝ) →L[ℝ] ℝ := ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)
    let Lw : (ℝ × ℝ × ℝ) →L[ℝ] ℝ :=
      (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))
    let Lf : (ℝ × ℝ × ℝ) →L[ℝ] ℝ :=
      (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))
    have hvec : ∀ q ∈ Q, HasDerivWithinAt (fun s => B (s, q.2)) (F q) I q.1 := by
      intro q hq
      exact (hcomp Lr q hq).prodMk ((hcomp Lw q hq).prodMk (hcomp Lf q hq))
    have h := ftc_uIcc (G := fun s => B (s, p.2)) (G' := fun s => F (s, p.2))
      (a := u₀) (b := u₁) (x := u₀) (y := p.1) left_mem_uIcc hp.1
      (fun s hs => hvec (s, p.2) ⟨hs, hp.2⟩)
      (continuousOn_sliceU hF hp.2 subset_rfl)
    have : B p = B (u₀, p.2) + ∫ s in u₀..p.1, F (s, p.2) := by
      rw [← h]; abel
    exact this

end CriticalCollapse.Smr207
