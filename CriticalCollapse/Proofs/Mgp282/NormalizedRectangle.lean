module

public import CriticalCollapse.Proofs.Mgp282.PastRectangle
public import CriticalCollapse.Proofs.Mgp282.TimeIntervals
public import CriticalCollapse.Proofs.Mgp282.ChartInterior

@[expose] public section
namespace CriticalCollapse.Mgp282
open Set Mg155 BondiS210

/-- Graph node MG-PSI-REG#stepE (MASS-GAP L636–641): the source
past-set rectangle becomes a closed flow rectangle in normalized time;
its open rectangle lies in the ambient interior of the flow domain. -/
lemma normalized_generator_rectangle {k : ℕ} {Λ R : ℝ} {φd : ℝ → ℝ}
    {D P : Set (ℝ × ℝ)} {Ω2 r φ : ℝ × ℝ → ℝ}
    (hΛ : Λ < 0) (h : IsDevelopment k Λ R φd D Ω2 r φ) (hP : P ⊆ D)
    (hpast : ∀ p ∈ P, ∀ q ∈ domainOfDependence R, q.1 ≤ p.1 → q.2 ≤ p.2 → q ∈ P)
    (hv : ∀ q ∈ P, 0 < partialV D r q) (hSU : UniqueDiffOn ℝ (P \ centerLine))
    {p : ℝ × ℝ} (hp : p ∈ P \ centerLine) {c : ℝ} (hc : p.1 < c) (hcv : c < p.2) :
    let V := timeLabelMap D r '' (P \ centerLine)
    (Icc (uB D r 0) (uB D r p.1) ×ˢ Icc c p.2 ⊆ V) ∧
      (Ioo (uB D r 0) (uB D r p.1) ×ˢ Ioo c p.2 ⊆ interior V) := by
  dsimp only
  have hdiag := diagonal_mem h hP hpast hp.1
  have him := normalizedTime_image_Icc h hP hpast hv hdiag
  obtain ⟨hb,hl,-,-,hT,hTi⟩ := timeLabel_regular hΛ h hP hpast hv
  have hTint := chart_maps_interior hSU (hT.of_le (by norm_num)) (hTi.of_le (by norm_num)) hb.mapsTo hl
  have hrect := past_generator_rectangle h hP hpast hp hc hcv.le
  have hrecti := past_generator_rectangle_interior h hP hpast hp hc hcv.le
  constructor
  · intro q hq
    obtain ⟨t,ht,he⟩ := him.symm ▸ hq.1
    refine ⟨(t,q.2),hrect ⟨ht,hq.2⟩,?_⟩
    exact Prod.ext he rfl
  · intro q hq
    obtain ⟨t,ht,he⟩ := him.symm ▸ (show q.1 ∈ Icc (uB D r 0) (uB D r p.1) from ⟨hq.1.1.le,hq.1.2.le⟩)
    have ht0 : 0 < t := lt_of_le_of_ne ht.1 (fun h0 => by
      have h0' : t = 0 := h0.symm
      rw [h0'] at he
      exact (ne_of_lt hq.1.1) he)
    have htp : t < p.1 := lt_of_le_of_ne ht.2 (fun heq => by
      rw [heq] at he
      exact (ne_of_lt hq.1.2) he.symm)
    have hpI : (t,q.2) ∈ interior (P \ centerLine) := hrecti ⟨⟨ht0,htp⟩,hq.2⟩
    have hmem := hTint hpI
    have heq : timeLabelMap D r (t,q.2) = q := Prod.ext he rfl
    rwa [heq] at hmem

end CriticalCollapse.Mgp282
