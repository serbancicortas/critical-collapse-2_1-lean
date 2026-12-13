module

public import CriticalCollapse.Proofs.B03265.CornerRoot
public import CriticalCollapse.Proofs.BnChainD.TranslatedJets

@[expose] public section
set_option autoImplicit false

namespace CriticalCollapse.BnChainD

open Set GGGou2 GtCt14

/-- Graph node BNC09-06.
The BNC09-03 field norm supplies the finite-jet bound for compactness in
translated coordinates. The reflection signs cancel in the bound, so the
constant is the same for the original rectangle and the fixed quadrant. -/
theorem bnc0906_translated_jetDist_of_fieldCkNorm
    {D S : Set (ℝ × ℝ)} {c C : ℝ} {k : ℕ} {f : ℝ × ℝ → ℝ}
    (hDc : IsCompact D) (hD : UniqueDiffOn ℝ D) (hS : UniqueDiffOn ℝ S)
    (hclosure : D ⊆ closure (interior D))
    (hm : MapsTo (bnc0906Translate c) S D) (hf : ContDiffOn ℝ k f D)
    (hC : Inv.fieldCkNorm k D f ≤ C) :
    JetDist k S (f ∘ bnc0906Translate c) (fun _ => 0) C := by
  apply GtCore148.gt22_jetDist_of_words
  intro w hw p hp
  rw [bnc0906_translated_words hS hD hm w (hf.of_le (by exact_mod_cast hw)) hp,
    abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul]
  exact (B03265.bnc0903_word_le_ckNorm hDc hD hclosure hf w hw (hm hp)).trans hC

/-- Graph node BNC09-06.
The norm and lower-radius clauses of the actual BNC09-03 square give all
three translated jet bounds and the linear lower bound required by the
quadrant compactness argument. -/
theorem bnc0906_corner_compactness_bounds {Λ c η C : ℝ}
    {Ω r φ : ℝ × ℝ → ℝ} (hη : 0 < η) :
    let D := B03265.cornerNullRectangle c η η
    let Q := AxcK3Verified.quadrant η
    let T := bnc0906Translate c
    let ω := fun p => Real.log (Ω p)
    IsDoubleNullSolution 2 Λ D Ω r φ →
    Inv.fieldCkNorm 2 D φ + Inv.fieldCkNorm 2 D ω + Inv.fieldCkNorm 3 D r ≤ C →
    (∀ p ∈ D, (p.2-p.1)/4 ≤ r p) →
    JetDist 3 Q (r ∘ T) (fun _ => 0) C ∧
      JetDist 2 Q (ω ∘ T) (fun _ => 0) C ∧
      JetDist 2 Q (φ ∘ T) (fun _ => 0) C ∧
      ∀ z ∈ Q, (1/4 : ℝ)*(z.1+z.2) ≤ r (T z) := by
  intro D Q T ω hs hnorm hlower
  have hmap : MapsTo T Q D := by
    rintro ⟨x,y⟩ ⟨⟨hx,hxη⟩,⟨hy,hyη⟩⟩
    change (c-η ≤ c-x ∧ c-x ≤ c) ∧ (c ≤ c+y ∧ c+y ≤ c+η)
    exact ⟨⟨by linarith,by linarith⟩,⟨by linarith,by linarith⟩⟩
  have hcompact : IsCompact D := isCompact_Icc.prod isCompact_Icc
  have hu : c-η < c := by linarith
  have hv : c < c+η := by linarith
  have hclosure : D ⊆ closure (interior D) :=
    (Ode4.bn08_rectangle_calculus ordConnected_Icc ordConnected_Icc
      ⟨c-η,⟨le_rfl,hu.le⟩,c,⟨hu.le,le_rfl⟩,hu.ne⟩
      ⟨c,⟨le_rfl,hv.le⟩,c+η,⟨hv.le,le_rfl⟩,hv.ne⟩).2
  obtain ⟨_,hD,hΩ,hr,hφ,hpos,_⟩ := hs
  have hω : ContDiffOn ℝ 2 ω D := hΩ.log (fun p hp => (hpos p hp).ne')
  have hQ := Bnc181.uniqueDiffOn_quadrant hη
  have hφ₀ := Inv.fieldCkNorm_nonneg 2 D φ
  have hω₀ := Inv.fieldCkNorm_nonneg 2 D ω
  have hr₀ := Inv.fieldCkNorm_nonneg 3 D r
  refine ⟨bnc0906_translated_jetDist_of_fieldCkNorm hcompact hD hQ hclosure hmap hr (by linarith),
    bnc0906_translated_jetDist_of_fieldCkNorm hcompact hD hQ hclosure hmap hω (by linarith),
    bnc0906_translated_jetDist_of_fieldCkNorm hcompact hD hQ hclosure hmap hφ (by linarith),?_⟩
  intro z hz
  have h := hlower (T z) (hmap hz)
  change (c+z.2-(c-z.1))/4 ≤ r (T z) at h
  linarith

end CriticalCollapse.BnChainD
