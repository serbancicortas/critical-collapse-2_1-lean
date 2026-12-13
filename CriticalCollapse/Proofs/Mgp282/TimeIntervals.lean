module

public import CriticalCollapse.Proofs.Mgp282.TimeLabels

@[expose] public section
namespace CriticalCollapse.Mgp282
open Set Mg155 BondiS210

/-- Graph node MG-PSI-REG#stepE (MASS-GAP L628, L636): normalized time
is strictly increasing and continuous on the whole diagonal past interval. -/
lemma normalizedTime_regular {k : ℕ} {Λ R : ℝ} {φd : ℝ → ℝ}
    {D P : Set (ℝ × ℝ)} {Ω2 r φ : ℝ × ℝ → ℝ}
    (h : IsDevelopment k Λ R φd D Ω2 r φ) (hP : P ⊆ D)
    (hpast : ∀ p ∈ P, ∀ q ∈ domainOfDependence R, q.1 ≤ p.1 → q.2 ≤ p.2 → q ∈ P)
    (hv : ∀ q ∈ P, 0 < partialV D r q) :
    StrictMonoOn (uB D r) {t : ℝ | (t,t) ∈ P} ∧
      ContinuousOn (uB D r) {t : ℝ | (t,t) ∈ P} := by
  let I : Set ℝ := {t : ℝ | (t,t) ∈ P}
  have hI : ∀ s ∈ I, 0 ≤ s ∧ Icc 0 s ⊆ I := by
    intro s hs
    have hsT := h.2.1 (hP hs)
    refine ⟨hsT.1, fun t ht => ?_⟩
    exact hpast (s,s) hs (t,t) ⟨ht.1,le_rfl,ht.2.trans hsT.2.2⟩ ht.2 ht.2
  have hc := BondiGauge160.uB_integrand_contDiffOn h (fun t ht => hP ht : ∀ t ∈ I, (t,t) ∈ D)
  have hpos : ∀ t ∈ I, 0 < 2 * partialV D r (t,t) := fun t ht => by linarith [hv (t,t) ht]
  obtain ⟨-,hm,hs,-⟩ := BondiGauge160.integral_chart (g := uB D r) rfl hI hc hpos
  exact ⟨hm,hs.continuousOn⟩

/-- Graph node MG-PSI-REG#stepE (MASS-GAP L636): normalized time sends
a closed source time interval exactly onto the corresponding closed interval. -/
lemma normalizedTime_image_Icc {k : ℕ} {Λ R : ℝ} {φd : ℝ → ℝ}
    {D P : Set (ℝ × ℝ)} {Ω2 r φ : ℝ × ℝ → ℝ}
    (h : IsDevelopment k Λ R φd D Ω2 r φ) (hP : P ⊆ D)
    (hpast : ∀ p ∈ P, ∀ q ∈ domainOfDependence R, q.1 ≤ p.1 → q.2 ≤ p.2 → q ∈ P)
    (hv : ∀ q ∈ P, 0 < partialV D r q) {b : ℝ} (hb : (b,b) ∈ P) :
    uB D r '' Icc 0 b = Icc (uB D r 0) (uB D r b) := by
  have hsub : Icc 0 b ⊆ {t : ℝ | (t,t) ∈ P} := by
    intro t ht
    have hbT := h.2.1 (hP hb)
    exact hpast (b,b) hb (t,t) ⟨ht.1,le_rfl,ht.2.trans hbT.2.2⟩ ht.2 ht.2
  obtain ⟨hm,hc⟩ := normalizedTime_regular h hP hpast hv
  exact (hc.mono hsub).image_Icc_of_monotoneOn (h.2.1 (hP hb)).1
    (hm.monotoneOn.mono hsub)

end CriticalCollapse.Mgp282
