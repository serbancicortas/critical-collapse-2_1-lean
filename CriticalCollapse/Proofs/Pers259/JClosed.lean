module

public import CriticalCollapse.Proofs.CextO2.Persistence

@[expose] public section
namespace CriticalCollapse.Pers259
open Set CentreExt CextO CextO2
open scoped ENNReal

/-- Graph node GT-CT-PERS-L#J-closed: given the
uniform estimate on J supplied by the PERS-L iteration, the actual model quantity is
nondecreasing and the supremum of J below a belongs to J with the same estimate.
The uniform estimate is the explicit remaining predecessor input. -/
theorem gtCtPersL_jClosed_of_uniformBound {Λ R a α C : ℝ} {d : ℝ → ℝ}
    {D : Set (ℝ × ℝ)} {Ω r φ : ℝ × ℝ → ℝ}
    (hdev : IsDevelopment 2 Λ R d D Ω r φ)
    (hfill : centreTriangle 0 a \ {(a,a)} ⊆ D)
    (hα : 1/2 < α) (hC : 0 ≤ C)
    (hbound : ∀ τ ∈ Ioo 0 a, truncatedTopTwo α τ Ω r φ < ⊤ →
      truncatedTopTwo α τ Ω r φ ≤ ENNReal.ofReal C) :
    MonotoneOn (fun τ => truncatedTopTwo α τ Ω r φ) (Ioo 0 a) ∧
    (∀ τ ∈ Ioo 0 a, truncatedTopTwo α τ Ω r φ < ⊤ →
      truncatedTopTwo α τ Ω r φ ≤ ENNReal.ofReal C) ∧
    (sSup {τ | τ ∈ Ioo 0 a ∧ truncatedTopTwo α τ Ω r φ < ⊤} ∈ Ioo 0 a →
      truncatedTopTwo α (sSup {τ | τ ∈ Ioo 0 a ∧ truncatedTopTwo α τ Ω r φ < ⊤}) Ω r φ < ⊤ ∧
      truncatedTopTwo α (sSup {τ | τ ∈ Ioo 0 a ∧ truncatedTopTwo α τ Ω r φ < ⊤}) Ω r φ ≤ ENNReal.ofReal C) := by
  have hmono := gtCtPersL_truncatedTopTwo_mono (α := α) hdev hfill
  refine ⟨hmono,hbound,?_⟩
  intro hsup
  let J : Set ℝ := {τ | τ ∈ Ioo 0 a ∧ truncatedTopTwo α τ Ω r φ < ⊤}
  have hne : J.Nonempty := by
    by_contra h
    have he : J = ∅ := Set.not_nonempty_iff_eq_empty.mp h
    have hpos : 0 < sSup J := hsup.1
    rw [he,Real.sSup_empty] at hpos
    exact lt_irrefl _ hpos
  have hpre : ∀ s ∈ Ioo 0 (sSup J), truncatedTopTwo α s Ω r φ ≤ ENNReal.ofReal C := by
    intro s hs
    obtain ⟨t,ht,hst⟩ := exists_lt_of_lt_csSup hne hs.2
    have hsa : s ∈ Ioo 0 a := ⟨hs.1,hs.2.trans hsup.2⟩
    exact (hmono hsa ht.1 hst.le).trans (hbound t ht.1 ht.2)
  have hfin := CextO2.gtCtPersL_jClosed_finite hdev hfill hsup hα hC hpre
  exact ⟨hfin,hbound _ hsup hfin⟩

end CriticalCollapse.Pers259
