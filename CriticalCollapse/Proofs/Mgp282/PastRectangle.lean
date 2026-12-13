module

public import CriticalCollapse.Proofs.Mgp282.TimeLabels

@[expose] public section
namespace CriticalCollapse.Mgp282
open Set Mg155 BondiS210

/-- Graph node MG-PSI-REG#stepE (MASS-GAP L636–641): below an off-centre
point of a source past set lies a closed incoming-generator rectangle.
This includes both the initial cone and either outer label boundary. -/
lemma past_generator_rectangle {k : ℕ} {Λ R : ℝ} {φd : ℝ → ℝ}
    {D P : Set (ℝ × ℝ)} {Ω2 r φ : ℝ × ℝ → ℝ}
    (h : IsDevelopment k Λ R φd D Ω2 r φ) (hP : P ⊆ D)
    (hpast : ∀ p ∈ P, ∀ q ∈ domainOfDependence R, q.1 ≤ p.1 → q.2 ≤ p.2 → q ∈ P)
    {p : ℝ × ℝ} (hp : p ∈ P \ centerLine) {c : ℝ} (hc : p.1 < c) (_hcv : c ≤ p.2) :
    Icc 0 p.1 ×ˢ Icc c p.2 ⊆ P \ centerLine := by
  intro q hq
  have hpT := h.2.1 (hP hp.1)
  have hlt : q.1 < q.2 := lt_of_le_of_lt hq.1.2 (hc.trans_le hq.2.1)
  refine ⟨hpast p hp.1 q ⟨hq.1.1,hlt.le,hq.2.2.trans hpT.2.2⟩ hq.1.2 hq.2.2, ?_⟩
  exact fun he => (ne_of_lt hlt) he

/-- Graph node MG-PSI-REG#stepE (MASS-GAP L636–641): the open
rectangle below a past-set point is contained in the ambient interior,
providing the interior generators used in the boundary limit. -/
lemma past_generator_rectangle_interior {k : ℕ} {Λ R : ℝ} {φd : ℝ → ℝ}
    {D P : Set (ℝ × ℝ)} {Ω2 r φ : ℝ × ℝ → ℝ}
    (h : IsDevelopment k Λ R φd D Ω2 r φ) (hP : P ⊆ D)
    (hpast : ∀ p ∈ P, ∀ q ∈ domainOfDependence R, q.1 ≤ p.1 → q.2 ≤ p.2 → q ∈ P)
    {p : ℝ × ℝ} (hp : p ∈ P \ centerLine) {c : ℝ} (hc : p.1 < c) (hcv : c ≤ p.2) :
    Ioo 0 p.1 ×ˢ Ioo c p.2 ⊆ interior (P \ centerLine) := by
  apply interior_maximal _ (isOpen_Ioo.prod isOpen_Ioo)
  exact (prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self).trans
    (past_generator_rectangle h hP hpast hp hc hcv)

end CriticalCollapse.Mgp282
