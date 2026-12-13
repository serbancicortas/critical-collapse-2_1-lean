module

public import CriticalCollapse.Proofs.Bnc181.Corner
public import CriticalCollapse.Proofs.BnChainD.TranslatedJets
public import CriticalCollapse.Proofs.BnChainE.ShiftedSolutions
public import CriticalCollapse.Proofs.B03265.CornerRectGeometry

@[expose] public section
set_option autoImplicit false

namespace CriticalCollapse.BnChainD

open Set AxcGeo2 AxcK3Verified Bnc181

/-- Graph node BNC09-06.
An actual retained-polygon solution provides the complete integral system
on the translated quadrant. The two signed radius slopes follow from the
centre normalization and the frozen Hawking mass at the vertex. -/
theorem bnc0906_integral_system_of_retained_solution {Λ a c X η : ℝ}
    {Ω r φ : ℝ × ℝ → ℝ} (hΛ : Λ < 0) (hη : 0 < η)
    (hleft : a+η ≤ c) (hright : c+η ≤ X)
    (hs : IsDoubleNullSolution 2 Λ (bnc04Domain a c X) Ω r φ)
    (hcentre : ∀ p ∈ bnc04Domain a c X ∩ centerLine,
      r p = 0 ∧ Ω p = 1 ∧ partialV (bnc04Domain a c X) r p = 1/2 ∧
        hawkingMass Λ (bnc04Domain a c X) Ω r p = 0)
    (hoff : ∀ p ∈ bnc04Domain a c X, p ∉ centerLine → 0 < r p) :
    IsIFSolution η Λ (r ∘ bnc0906Translate c)
      ((fun p => Real.log (Ω p)) ∘ bnc0906Translate c)
      (φ ∘ bnc0906Translate c) := by
  let D := bnc04Domain a c X
  have hmap : MapsTo (cornerChart c) (quadrant η) D := by
    rintro ⟨x,y⟩ ⟨⟨hx,hxη⟩,⟨hy,hyη⟩⟩
    change a ≤ c-x ∧ c-x ≤ c ∧ c-x ≤ c+y ∧ c+y ≤ X
    exact ⟨by linarith,by linarith,by linarith,by linarith⟩
  have hz : (c,c) ∈ D ∩ centerLine := by
    refine ⟨?_,rfl⟩
    simpa only [cornerChart_zero] using
      hmap (show ((0,0) : ℝ × ℝ) ∈ quadrant η from ⟨⟨le_rfl,hη.le⟩,⟨le_rfl,hη.le⟩⟩)
  obtain ⟨hr,hΩ,hV,hm⟩ := hcentre _ hz
  have hU : partialU D r (c,c) < 0 := by
    dsimp only [D] at hV ⊢
    rw [hawkingMass,hΩ,hr,hV] at hm
    norm_num at hm
    linarith
  have hpos (z : ℝ × ℝ) (hz : z ∈ quadrant η) (hnz : z ≠ (0,0)) :
      0 < r (cornerChart c z) := by
    apply hoff _ (hmap hz)
    intro h
    change c-z.1 = c+z.2 at h
    exact hnz (Prod.ext (by linarith [hz.1.1,hz.2.1])
      (by linarith [hz.1.1,hz.2.1]))
  obtain ⟨Y,er,eω,eφ⟩ := corner_c1Class hΛ hη hs hmap hr
    (by rw [hV]; norm_num) hU hpos
  have hchart : bnc0906Translate c = cornerChart c := by
    funext p
    unfold bnc0906Translate cornerChart
    rfl
  rw [hchart,← er,← eω,← eφ]
  exact (gtAxcIfForm Y).1

/-- Graph node BNC09-06.
The actual moving corner square can also be translated to fixed null
coordinates. This gives the frozen equations on the carrier used by
the second-order upgrade after removing the parameter-dependent seam. -/
theorem bnc0906_fixed_null_corner_solution {k : ℕ} {Λ c η : ℝ}
    {Ω r φ : ℝ × ℝ → ℝ}
    (hs : IsDoubleNullSolution k Λ (B03265.cornerNullRectangle c η η) Ω r φ) :
    IsDoubleNullSolution k Λ (Bnc04b.bncQuadrant 0 η)
      (fun p => Ω (p.1+c,p.2+c)) (fun p => r (p.1+c,p.2+c))
      (fun p => φ (p.1+c,p.2+c)) := by
  apply BnChainE.bndShift_solution (s := c) _ hs
  ext p
  constructor
  · rintro ⟨⟨u,v⟩,h,rfl⟩
    obtain ⟨⟨hu₁,hu₂⟩,⟨hv₁,hv₂⟩⟩ := h
    exact ⟨⟨by linarith,by linarith⟩,⟨by linarith,by linarith⟩⟩
  · rintro ⟨⟨hu₁,hu₂⟩,⟨hv₁,hv₂⟩⟩
    refine ⟨(p.1-c,p.2-c),⟨⟨by linarith,by linarith⟩,⟨by linarith,by linarith⟩⟩,?_⟩
    exact Prod.ext (by dsimp; ring) (by dsimp; ring)

end CriticalCollapse.BnChainD
