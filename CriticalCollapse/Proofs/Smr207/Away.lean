module

public import CriticalCollapse.Proofs.Smr207.Near
public import CriticalCollapse.Proofs.Geom.Loc4Rect

@[expose] public section

namespace CriticalCollapse.Smr207

open Set Loc4 GtCt14 SmallSet2.Unique Metric Filter Topology CentreExt

/-- Coordinate transfer: a set that is a relative neighbourhood of `ρt⁻¹(q)` in the null
triangle pulls back to a relative neighbourhood of `q` in `Δ_J`. -/
theorem preimage_nhdsWithin {t₀ δ : ℝ} {Q : Set (ℝ × ℝ)} {q : ℝ × ℝ}
    (hQ : Q ∈ 𝓝[centreTriangle t₀ (t₀ + δ)] (rhoTInv q)) :
    rhoTInv ⁻¹' Q ∈ 𝓝[deltaJ t₀ δ] q := by
  have hmaps : MapsTo rhoTInv (deltaJ t₀ δ) (centreTriangle t₀ (t₀ + δ)) := by
    intro x hx
    rw [← gtCt14Uniqueness_nullDomain] at hx
    exact hx
  have hc : Continuous rhoTInv := by unfold rhoTInv; fun_prop
  exact (hc.continuousWithinAt.tendsto_nhdsWithin hmaps) hQ

/-- Coordinate transfer for regularity: if the null-coordinate pullback of `f` is `C^n` on
a set that is a relative neighbourhood of `ρt⁻¹(q)` in the null triangle, then `f` is `C^n`
within `Δ_J` at `q`. -/
theorem contDiffWithinAt_of_null {t₀ δ : ℝ} {n : ℕ} {f : ℝ × ℝ → ℝ} {Q : Set (ℝ × ℝ)}
    {q : ℝ × ℝ} (hq : q ∈ deltaJ t₀ δ)
    (hQ : Q ∈ 𝓝[centreTriangle t₀ (t₀ + δ)] (rhoTInv q))
    (h : ContDiffOn ℝ n (toNullField f) Q) :
    ContDiffWithinAt ℝ n f (deltaJ t₀ δ) q := by
  have hpCT : rhoTInv q ∈ centreTriangle t₀ (t₀ + δ) := by
    rw [← gtCt14Uniqueness_nullDomain] at hq
    exact hq
  have hmem : rhoTInv q ∈ Q := mem_of_mem_nhdsWithin hpCT hQ
  have hc : ContDiff ℝ n rhoTInv := by unfold rhoTInv; fun_prop
  have h1 := (h (rhoTInv q) hmem).comp q hc.contDiffWithinAt
    (show MapsTo rhoTInv (rhoTInv ⁻¹' Q) Q from fun _ hx => hx)
  have hfun : (toNullField f ∘ rhoTInv) = f := by
    funext x
    simp [toNullField, rhoTMap_rhoTInv]
  rw [hfun] at h1
  have hn := preimage_nhdsWithin (t₀ := t₀) (δ := δ) hQ
  exact (contDiffWithinAt_inter' hn).1
    (h1.mono (inter_subset_right : deltaJ t₀ δ ∩ rhoTInv ⁻¹' Q ⊆ rhoTInv ⁻¹' Q))

/-- GG-SMR step 2, propagation away from `Γ`: if the regularity
`RegAt m` holds at every point of `S(s) = Δ_J ∩ {v - u ≤ s}` with `s ≥ 7 s_*/8`, it holds on
`S(s + s_*/8)`. LOC4-RECT supplies the rectangles with `a = b = s_*/4`, GG-GOU the persistence. -/
theorem away_step {m : ℕ} (hm : 2 ≤ m) {Λ t₀ δ sStar s : ℝ} {F : ℝ → ℝ} (hδ : 0 < δ)
    (hss : 0 < sStar) (hsδ : sStar ≤ δ) (hs : 7 * sStar / 8 ≤ s)
    {X : (ℝ × ℝ → ℝ) × (ℝ × ℝ → ℝ) × (ℝ × ℝ → ℝ)} (hX : X ∈ classUJ Λ F t₀ δ)
    (hP : ∀ q ∈ deltaJ t₀ δ, 2 * q.1 ≤ s → RegAt m t₀ δ X q) :
    ∀ q ∈ deltaJ t₀ δ, 2 * q.1 ≤ s + sStar / 8 → RegAt m t₀ δ X q := by
  intro q hq hqs
  by_cases hle : 2 * q.1 ≤ s
  · exact hP q hq hle
  rw [not_le] at hle
  have hCT : Geom.loc4DeltaJ t₀ δ = centreTriangle t₀ (t₀ + δ) := rfl
  have hpCT : rhoTInv q ∈ centreTriangle t₀ (t₀ + δ) := by
    have hq' := hq
    rw [← gtCt14Uniqueness_nullDomain] at hq'
    exact hq'
  have hgap : (rhoTInv q).2 - (rhoTInv q).1 = 2 * q.1 := by simp [rhoTInv]; ring
  set p := rhoTInv q with hpdef
  have hp : p ∈ Geom.loc4DeltaJ t₀ δ := hpCT
  have ha : (0 : ℝ) < sStar / 4 := by linarith
  obtain ⟨⟨hQ1, hQ2⟩, hE, ⟨hball, hnhd⟩, ⟨hrect, hquad⟩, hv⟩ :=
    Geom.loc4Rect_geometry hss hsδ ha le_rfl hp (by linarith)
  set a : ℝ := sStar / 4 with hadef
  set c := Geom.loc4Corner t₀ δ a (sStar / 4) p with hc
  obtain ⟨hv1, -⟩ := hv s hs
  have hedges := hv1 p hp (by linarith) (by linarith)
  have hcornerReg : ∀ e ∈ Geom.loc4CornerEdges t₀ δ a (sStar / 4) p,
      RegAt m t₀ δ X (rhoTMap e) := by
    intro e he
    obtain ⟨he1, he2⟩ := hedges he
    refine hP (rhoTMap e) (gtCt14Uniqueness_nullMaps he1) ?_
    simp only [rhoTMap]
    have : e.2 - e.1 ≤ s := he2
    linarith
  have hQeq : uIcc c.1 (c.1 - a) ×ˢ uIcc c.2 (c.2 + sStar / 4) =
      Geom.loc4Rect t₀ δ a (sStar / 4) p := by
    rw [uIcc_of_ge (by linarith), uIcc_of_le (by linarith)]
    exact hrect.symm
  have hu : c.1 ≠ c.1 - a := by intro h; linarith
  have hvne : c.2 ≠ c.2 + sStar / 4 := by intro h; linarith
  have hQsub : uIcc c.1 (c.1 - a) ×ˢ uIcc c.2 (c.2 + sStar / 4) ⊆
      centreTriangle t₀ (t₀ + δ) := by
    rw [hQeq]
    exact fun x hx => (hQ1 hx).1
  have hoff : ∀ x ∈ uIcc c.1 (c.1 - a) ×ˢ uIcc c.2 (c.2 + sStar / 4), x.1 < x.2 := by
    intro x hx
    rw [hQeq] at hx
    have := (hQ2 hx).2
    simp only [mem_ofPred_eq] at this
    linarith
  have hB : ∀ u ∈ uIcc c.1 (c.1 - a), RegAt m t₀ δ X (rhoTMap (u, c.2)) := by
    intro u hu'
    apply hcornerReg
    right
    rw [uIcc_of_ge (by linarith)] at hu'
    have e1 : c.1 = Geom.loc4U1 t₀ a p + a := rfl
    have e2 : c.2 = Geom.loc4V2 t₀ δ a p - sStar / 4 := rfl
    exact ⟨⟨by linarith [hu'.1], by linarith [hu'.2]⟩, e2⟩
  have hL : ∀ v ∈ uIcc c.2 (c.2 + sStar / 4), RegAt m t₀ δ X (rhoTMap (c.1, v)) := by
    intro v hv'
    apply hcornerReg
    left
    rw [uIcc_of_le (by linarith)] at hv'
    have e1 : c.1 = Geom.loc4U1 t₀ a p + a := rfl
    have e2 : c.2 = Geom.loc4V2 t₀ δ a p - sStar / 4 := rfl
    exact ⟨e1, ⟨by linarith [hv'.1], by linarith [hv'.2]⟩⟩
  obtain ⟨h1, h2, h3⟩ := rect_regularity hδ hX hm hu hvne hQsub hoff hB hL
  rw [hQeq] at h1 h2 h3
  have hnhd' : Geom.loc4Rect t₀ δ a (sStar / 4) p ∈ 𝓝[centreTriangle t₀ (t₀ + δ)] (rhoTInv q) := by
    rw [← hCT]; exact hnhd
  exact ⟨contDiffWithinAt_of_null hq hnhd' h1, contDiffWithinAt_of_null hq hnhd' h2,
    contDiffWithinAt_of_null hq hnhd' h3⟩

end CriticalCollapse.Smr207
