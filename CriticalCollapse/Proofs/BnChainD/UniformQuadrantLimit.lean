module

public import CriticalCollapse.Proofs.BnChainD.FixedQuadrantGeometry
public import CriticalCollapse.Proofs.BnChainD.ActualQuadrantJetAssembly
public import CriticalCollapse.Proofs.BnChainD.CornerJetBounds

@[expose] public section
set_option autoImplicit false

namespace CriticalCollapse.BnChainD

open Set Filter AxcGeo2 AxcK3Verified Bnc04b Bnc04d GGGou2 GtCt14

/-- Graph node BNC09-06, quadrant assembly.
The BNC09-03 rectangle estimates give a common smaller width, before
selecting a sequence. Edge jet limits on the original rectangle suffice
for the C3 radius and C2 scalar and log-lapse limits on each smaller one. -/
theorem bnc0906_uniform_quadrant_from_corner_estimates
    {ι : Type*} {Λ η C : ℝ}
    {c : ι → ℝ} {Ω r φ : ι → ℝ × ℝ → ℝ}
    (hΛ : Λ < 0) (hη : 0 < η) (hC : 0 ≤ C) :
    let D := fun j => bncQuadrant (c j) η
    let τ := fun j => bnc0906Translate (c j)
    let shift := fun j (p : ℝ × ℝ) => (p.1+c j,p.2+c j)
    let ω := fun j p => Real.log (Ω j p)
    let T := quadrant η
    (∀ j, IsDoubleNullSolution 2 Λ (D j) (Ω j) (r j) (φ j)) →
    (∀ j, r j (c j,c j) = 0 ∧
      partialU (D j) (r j) (c j,c j) = -(1/2 : ℝ) ∧
      partialV (D j) (r j) (c j,c j) = 1/2) →
    (∀ j, Inv.fieldCkNorm 2 (D j) (φ j) + Inv.fieldCkNorm 2 (D j) (ω j) +
        Inv.fieldCkNorm 3 (D j) (r j) ≤ C ∧
      (∀ p ∈ D j, (1/4 : ℝ) ≤ -partialU (D j) (r j) p ∧ -partialU (D j) (r j) p ≤ 1 ∧
        (1/4 : ℝ) ≤ partialV (D j) (r j) p ∧ partialV (D j) (r j) p ≤ 1) ∧
      (∀ p ∈ D j, (p.2-p.1)/4 ≤ r j p) ∧
      (∀ p ∈ D j, C⁻¹ ≤ Ω j p ∧ Ω j p ≤ C)) →
    ∃ d ∈ Ioc 0 η, ∀ ℓ ∈ Ioc 0 d, ∀ {i₀ : ι} {i : ℕ → ι},
      (∀ w : List Bool, w.length ≤ 2 →
        ∀ f ∈ [r, ω, φ], TendstoUniformlyOn
          (fun k => wordPartial T w (f (i k) ∘ τ (i k)))
          (wordPartial T w (f i₀ ∘ τ i₀)) atTop (Icc 0 η ×ˢ ({0} : Set ℝ))) →
      (∀ j ≤ 2, ∀ f ∈ [r, ω, φ], TendstoUniformlyOn
          (fun k => wordPartial T (List.replicate j false) (f (i k) ∘ τ (i k)))
          (wordPartial T (List.replicate j false) (f i₀ ∘ τ i₀)) atTop
            (({0} : Set ℝ) ×ˢ Icc 0 η)) →
      UniformJetLimit 3 (bncQuadrant 0 ℓ) (fun k => r (i k) ∘ shift (i k)) (r i₀ ∘ shift i₀) ∧
      UniformJetLimit 2 (bncQuadrant 0 ℓ) (fun k => ω (i k) ∘ shift (i k)) (ω i₀ ∘ shift i₀) ∧
      UniformJetLimit 2 (bncQuadrant 0 ℓ) (fun k => φ (i k) ∘ shift (i k)) (φ i₀ ∘ shift i₀) := by
  intro D τ shift ω T hs hv hbounds
  have regR (j : ι) : ContDiffOn ℝ 3 (r j) (D j) := (hs j).2.2.2.1
  have regW (j : ι) : ContDiffOn ℝ 2 (ω j) (D j) :=
    (hs j).2.2.1.log (fun p hp => ((hs j).2.2.2.2.2.1 p hp).ne')
  have regF (j : ι) : ContDiffOn ℝ 2 (φ j) (D j) := (hs j).2.2.2.2.1
  have boundR (j : ι) : JetDist 3 (D j) (r j) (fun _ => 0) C := by
    have hleft : c j-η < c j := by linarith
    have hright : c j < c j+η := by linarith
    have hclosure : D j ⊆ closure (interior (D j)) :=
      (Ode4.bn08_rectangle_calculus ordConnected_Icc ordConnected_Icc
        ⟨c j-η,⟨le_rfl,hleft.le⟩,c j,⟨hleft.le,le_rfl⟩,hleft.ne⟩
        ⟨c j,⟨le_rfl,hright.le⟩,c j+η,⟨hright.le,le_rfl⟩,hright.ne⟩).2
    have hR : Inv.fieldCkNorm 3 (D j) (r j) ≤ C := by
      linarith [(hbounds j).1, Inv.fieldCkNorm_nonneg 2 (D j) (φ j),
        Inv.fieldCkNorm_nonneg 2 (D j) (ω j)]
    apply GtCore148.gt22_jetDist_of_words
    intro w hw p hp
    exact (B03265.bnc0903_word_le_ckNorm (isCompact_Icc.prod isCompact_Icc)
      (hs j).2.1 hclosure (regR j) w hw hp).trans hR
  have reflectBound (j : ι) :=
    bnc0906_corner_compactness_bounds hη (hs j) (hbounds j).1 (hbounds j).2.2.1
  obtain ⟨d, hd, hsize, hm, hsmall, hgeom⟩ :=
    bnc0906_fixed_quadrant_geometry hΛ hη hC regR boundR hv
  refine ⟨d, hd, ?_⟩
  intro ℓ hℓ i₀ i hL hR
  have hℓη := hℓ.2.trans hd.2
  have hsub : quadrant ℓ ⊆ T := by
    rintro p ⟨⟨hx,hx'⟩,⟨hy,hy'⟩⟩
    exact ⟨⟨hx,hx'.trans hℓη⟩,⟨hy,hy'.trans hℓη⟩⟩
  have hmap (j : ι) : MapsTo (τ j) T (D j) := by
    rintro p ⟨⟨hx,hx'⟩,⟨hy,hy'⟩⟩
    change (c j-η ≤ c j-p.1 ∧ c j-p.1 ≤ c j) ∧ (c j ≤ c j+p.2 ∧ c j+p.2 ≤ c j+η)
    exact ⟨⟨by linarith,by linarith⟩,⟨by linarith,by linarith⟩⟩
  have hT := Bnc181.uniqueDiffOn_quadrant hη
  have hQ := Bnc181.uniqueDiffOn_quadrant hℓ.1
  have reg {f : ι → ℝ × ℝ → ℝ} {q : ℕ}
      (hf : ∀ j, ContDiffOn ℝ q (f j) (D j)) (j : ι) :
      ContDiffOn ℝ q (f j ∘ τ j) T :=
    (hf j).comp (by unfold τ bnc0906Translate; fun_prop) (hmap j)
  have restrictBound {f : ℝ × ℝ → ℝ} {q : ℕ}
      (hf : ContDiffOn ℝ q f T) (hb : JetDist q T f (fun _ => 0) C) :
      JetDist q (quadrant ℓ) f (fun _ => 0) C :=
    GtCore148.gt22_jetDist_on_subdomain Subset.rfl hsub hQ hT q hf
      (fun w hw => GtCore148.gt22_words_of_jetDist w hb hw)
  have restrictEdge {f : ι → ℝ × ℝ → ℝ} {E E' : Set (ℝ × ℝ)} (w : List Bool)
      (hE : E ⊆ E') (hEq : E ⊆ quadrant ℓ)
      (hf : ∀ j, ContDiffOn ℝ w.length (f j) (D j))
      (hlim : TendstoUniformlyOn (fun k => wordPartial T w (f (i k) ∘ τ (i k)))
        (wordPartial T w (f i₀ ∘ τ i₀)) atTop E') :
      TendstoUniformlyOn (fun k => wordPartial (quadrant ℓ) w (f (i k) ∘ τ (i k)))
        (wordPartial (quadrant ℓ) w (f i₀ ∘ τ i₀)) atTop E := by
    refine ((hlim.mono hE).congr (Eventually.of_forall fun k p hp => ?_)).congr_right
      (fun p hp => ?_)
    · exact (GtCore148.gt22_words_subset hsub hQ hT w (reg hf (i k)) (hEq hp)).symm
    · exact (GtCore148.gt22_words_subset hsub hQ hT w (reg hf i₀) (hEq hp)).symm
  have restr {f : ι → ℝ × ℝ → ℝ} {q : ℕ}
      (hf : ∀ j, ContDiffOn ℝ q (f j) (D j)) {w : List Bool} (hw : w.length ≤ q) :
      ∀ j, ContDiffOn ℝ w.length (f j) (D j) :=
    fun j => (hf j).of_le (by exact_mod_cast hw)
  have leftSub : Icc 0 ℓ ×ˢ ({0} : Set ℝ) ⊆ Icc 0 η ×ˢ ({0} : Set ℝ) :=
    fun _ hp => ⟨⟨hp.1.1,hp.1.2.trans hℓη⟩,hp.2⟩
  have leftQ : Icc 0 ℓ ×ˢ ({0} : Set ℝ) ⊆ quadrant ℓ := by
    rintro p ⟨hx,hy⟩
    exact ⟨hx, by simpa [mem_singleton_iff.mp hy] using (show (0 : ℝ) ∈ Icc 0 ℓ from ⟨le_rfl,hℓ.1.le⟩)⟩
  have rightSub : ({0} : Set ℝ) ×ˢ Icc 0 ℓ ⊆ ({0} : Set ℝ) ×ˢ Icc 0 η :=
    fun _ hp => ⟨hp.1,⟨hp.2.1,hp.2.2.trans hℓη⟩⟩
  have rightQ : ({0} : Set ℝ) ×ˢ Icc 0 ℓ ⊆ quadrant ℓ := by
    rintro p ⟨hx,hy⟩
    exact ⟨by simpa [mem_singleton_iff.mp hx] using (show (0 : ℝ) ∈ Icc 0 ℓ from ⟨le_rfl,hℓ.1.le⟩),hy⟩
  exact bnc0906_actual_quadrant_jets_from_reflected_edges hΛ hℓ.1 hC
    (hℓ.2.trans hsize) hm hsmall hs (fun j p hp => hmap j (hsub hp)) hv
    (fun j => (hgeom ℓ hℓ j).2) (fun j => (hgeom ℓ hℓ j).1)
    (fun j => ⟨restrictBound (reg regR j) (reflectBound j).1,
      restrictBound (reg regW j) (reflectBound j).2.1,
      restrictBound (reg regF j) (reflectBound j).2.2.1⟩)
    (fun w hw => ⟨restrictEdge w leftSub leftQ (restr regR (hw.trans (by decide))) (hL w hw r (by simp)),
      restrictEdge w leftSub leftQ (restr regW hw) (hL w hw ω (by simp)),
      restrictEdge w leftSub leftQ (restr regF hw) (hL w hw φ (by simp))⟩)
    (fun j hj => by
      have hlen : (List.replicate j false).length ≤ 2 := by simpa using hj
      exact ⟨restrictEdge _ rightSub rightQ (restr regR (hlen.trans (by decide))) (hR j hj r (by simp)),
        restrictEdge _ rightSub rightQ (restr regW hlen) (hR j hj ω (by simp)),
        restrictEdge _ rightSub rightQ (restr regF hlen) (hR j hj φ (by simp))⟩)

end CriticalCollapse.BnChainD
