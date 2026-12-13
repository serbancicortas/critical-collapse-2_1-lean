module

public import CriticalCollapse.Proofs.CextO2.LowerGeometry

@[expose] public section

namespace CriticalCollapse.CextO2

open Set CentreExt BdBondi

/-- The far band in the corrected persistence decomposition,
 and L.748; these are model null coordinates. -/
def farBand (ε τ : ℝ) : Set (ℝ × ℝ) :=
  Icc 0 (τ-3*ε) ×ˢ Icc (τ-2*ε) τ

/-- The near centre triangle in the persistence decomposition,
 and L.748. -/
def nearTriangle (ε τ : ℝ) : Set (ℝ × ℝ) :=
  centreTriangle (τ-3*ε) τ

/-- Graph node GT-CT-PERS-L, geometric part:
the old triangle, far band and near triangle cover exactly Delta(0,tau). -/
theorem gtCtPersL_threePieceCover {ε τ : ℝ} (hε : 0 ≤ ε) (hτ : 3*ε ≤ τ) :
    centreTriangle 0 τ = centreTriangle 0 (τ-ε) ∪ farBand ε τ ∪ nearTriangle ε τ := by
  ext p
  constructor
  · intro hp
    by_cases hv : p.2 ≤ τ-ε
    · exact Or.inl (Or.inl ⟨hp.1,hp.2.1,hv⟩)
    · by_cases hu : p.1 ≤ τ-3*ε
      · exact Or.inl (Or.inr ⟨⟨hp.1,hu⟩,⟨by linarith,hp.2.2⟩⟩)
      · exact Or.inr ⟨(lt_of_not_ge hu).le,hp.2.1,hp.2.2⟩
  · rintro ((hp | hp) | hp)
    · exact ⟨hp.1,hp.2.1,by linarith [hp.2.2]⟩
    · exact ⟨hp.1.1,by linarith [hp.1.2,hp.2.1],hp.2.2⟩
    · exact ⟨by linarith [hp.1],hp.2.1,hp.2.2⟩

/-- Graph node CTX-STRIP: the far band stays
at null coordinate distance at least epsilon from the centre. -/
theorem ctxStrip_far_separation {ε τ : ℝ} {p : ℝ × ℝ}
    (hp : p ∈ farBand ε τ) : ε ≤ p.2-p.1 := by
  have hu := hp.1.2
  have hv := hp.2.1
  linarith

/-- Graph node CTX-PERS, domain bookkeeping (674–678):
every truncated closed triangle is contained in the source lower region. -/
theorem truncatedTriangle_subset_lowerRegion {Λ R a τ : ℝ} {d : ℝ → ℝ}
    {D : Set (ℝ × ℝ)} {Ω r φ : ℝ × ℝ → ℝ}
    (_hdev : IsDevelopment 2 Λ R d D Ω r φ)
    (hfill : centreTriangle 0 a \ {(a,a)} ⊆ D) (hτ : τ < a) :
    centreTriangle 0 τ ⊆ lowerRegion a D := by
  intro p hp
  have hpT : p ∈ centreTriangle 0 a := ⟨hp.1,hp.2.1,hp.2.2.trans hτ.le⟩
  have hpne : p ∉ ({(a,a)} : Set (ℝ × ℝ)) := by
    intro he
    have heq : p = (a,a) := he
    have hv := hp.2.2
    rw [heq] at hv
    dsimp at hv
    linarith
  exact ⟨hp.1,hp.2.1,hp.2.2.trans hτ.le,hfill ⟨hpT,hpne⟩⟩

/-- Graph node CTX-STRIP: the far rectangle
lies in the source lower region before the missing vertex. -/
theorem ctxStrip_far_subset_lowerRegion {Λ R a ε τ : ℝ} {d : ℝ → ℝ}
    {D : Set (ℝ × ℝ)} {Ω r φ : ℝ × ℝ → ℝ}
    (hdev : IsDevelopment 2 Λ R d D Ω r φ)
    (hfill : centreTriangle 0 a \ {(a,a)} ⊆ D)
    (hε : 0 ≤ ε) (hτ : τ < a) : farBand ε τ ⊆ lowerRegion a D := by
  apply Subset.trans ?_ (truncatedTriangle_subset_lowerRegion hdev hfill hτ)
  intro p hp
  exact ⟨hp.1.1,by linarith [ctxStrip_far_separation hp],hp.2.2⟩

end CriticalCollapse.CextO2
