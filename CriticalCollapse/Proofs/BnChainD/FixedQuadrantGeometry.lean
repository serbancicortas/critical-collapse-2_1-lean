module

public import CriticalCollapse.Proofs.BnChainD.QuadrantContractionWidth
public import CriticalCollapse.Proofs.BnChainD.TranslatedJets
public import CriticalCollapse.Proofs.BnChainE.ShiftedSolutions
public import CriticalCollapse.Proofs.B03265.CornerRectGeometry

@[expose] public section
set_option autoImplicit false

namespace CriticalCollapse.BnChainD

open Set AxcGeo2 AxcK3Verified Bnc04b Bnc04d BnChainE GtCt14

/-- Graph node BNC09-06. From the common radius
bound and the normalized vertex slopes, choose a width before any
parameter sequence. On every smaller closed quadrant the ordinary
null translation preserves the AXC2b slope certificate, which also
gives the reflected linear radius lower bound. -/
theorem bnc0906_fixed_quadrant_geometry {ι : Type*} {Λ η C : ℝ}
    {r : ι → ℝ × ℝ → ℝ} {c : ι → ℝ}
    (hΛ : Λ < 0) (hη : 0 < η) (hC : 0 ≤ C)
    (hreg : ∀ j, ContDiffOn ℝ 3 (r j) (bncQuadrant (c j) η))
    (hb : ∀ j, JetDist 3 (bncQuadrant (c j) η) (r j) (fun _ => 0) C)
    (hv : ∀ j, r j (c j,c j) = 0 ∧
      partialU (bncQuadrant (c j) η) (r j) (c j,c j) = -(1/2 : ℝ) ∧
      partialV (bncQuadrant (c j) η) (r j) (c j,c j) = 1/2) :
    ∃ d ∈ Ioc 0 η,
      d ≤ AxcEU2.analyticCutoff (1/2) (1/2) (max 1 C) |Λ| (max 1 C)
        (|Λ|/2*Real.exp C*C+C^2+|Λ|/2*Real.exp C) ∧
      (1:ℝ)/4 ≤ 49/100 ∧
      Ready141.gtCtAxc2bFlatFactor*((51/100 : ℝ)/(49/100))^3 ≤ 1/2 ∧
      ∀ ℓ ∈ Ioc 0 d, ∀ j,
        CornerGeometry 0 ℓ (fun p => r j (p.1+c j,p.2+c j)) (49/100) (51/100) ∧
        ∀ z ∈ quadrant ℓ, (1/4 : ℝ)*(z.1+z.2) ≤ r j (bnc0906Translate (c j) z) := by
  obtain ⟨d, hd, hsize, hm, hsmall, hgeom⟩ := bnc0906_common_quadrant_width hΛ hη hC
  refine ⟨d, hd, hsize, hm, hsmall, ?_⟩
  intro ℓ hℓ j
  obtain ⟨hz,hU,hV⟩ := hv j
  have g := hgeom (c j) (r j) (hreg j) (hb j) hz hU hV ℓ hℓ
  let Q := bncQuadrant 0 ℓ
  let R := bncQuadrant (c j) ℓ
  let shift (p : ℝ × ℝ) := (p.1+c j,p.2+c j)
  have hmap : MapsTo shift Q R := by
    rintro p ⟨⟨h₁,h₂⟩,⟨h₃,h₄⟩⟩
    exact ⟨⟨by dsimp [shift]; linarith,by dsimp [shift]; linarith⟩,
      ⟨by dsimp [shift]; linarith,by dsimp [shift]; linarith⟩⟩
  have hQ := (bnc0904_closed_calculus 0 hℓ.1).1
  have hshift : ContDiffOn ℝ 3 shift Q := by
    dsimp only [shift]
    fun_prop
  refine ⟨⟨g.regular.comp hshift hmap, by simpa using hz,
    g.lower_pos, ?_⟩, ?_⟩
  · intro p hp
    have hder := g.regular.differentiableOn (by norm_num)
    have hu := bndShift_partial hQ hder hmap hp (1,0)
    have hv := bndShift_partial hQ hder hmap hp (0,1)
    change partialU Q (r j ∘ shift) p = partialU R (r j) (shift p) at hu
    change partialV Q (r j ∘ shift) p = partialV R (r j) (shift p) at hv
    change _ ≤ -partialU Q (r j ∘ shift) p ∧ -partialU Q (r j ∘ shift) p ≤ _ ∧
      _ ≤ partialV Q (r j ∘ shift) p ∧ partialV Q (r j ∘ shift) p ≤ _
    rw [hu, hv]
    exact g.slopes (shift p) (hmap hp)
  · intro z hz
    have hpt : bnc0906Translate (c j) z ∈ R := by
      obtain ⟨⟨hx,hx'⟩,⟨hy,hy'⟩⟩ := hz
      change (c j-ℓ ≤ c j-z.1 ∧ c j-z.1 ≤ c j) ∧
        (c j ≤ c j+z.2 ∧ c j+z.2 ≤ c j+ℓ)
      exact ⟨⟨by linarith,by linarith⟩,⟨by linarith,by linarith⟩⟩
    have hlo := (bnc0904_radius_comparison g hpt).1
    change (49/100 : ℝ)*(c j+z.2-(c j-z.1)) ≤ r j (bnc0906Translate (c j) z) at hlo
    nlinarith [hz.1.1,hz.2.1]

end CriticalCollapse.BnChainD
