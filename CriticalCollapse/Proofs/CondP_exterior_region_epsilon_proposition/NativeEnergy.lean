module

public import CriticalCollapse.Proofs.Remainder.BootPrinted
public import CriticalCollapse.Proofs.Remainder.BootSource

@[expose] public section

namespace CriticalCollapse.Cond

open Set Remainder

/-- Convert the common-rectangle pointwise bootstrap to the four exterior
rows at loss `2 * η`, with a constant chosen before the rectangle. -/
theorem exteriorNative_energyRows {q α η M C : ℝ}
    (hη : 0 ≤ η) (hq : 0 < q+1-η) (hα : 0 < 2-α-η) (hM : 0 ≤ M) (hC : 0 ≤ C) :
    ∃ B > 0, ∀ {a t VSharp ε : ℝ}, a ≤ t → t < 0 → -1 ≤ a →
    VSharp ∈ Icc (0:ℝ) 1 → 0 ≤ ε →
    ∀ {Ωb Ω F G R : ℝ × ℝ → ℝ},
    let S := Icc a t ×ˢ Icc 0 VSharp
    (∀ p ∈ S, 0 < Ωb p ∧ 0 < Ω p ∧ Ωb p ≤ C*|p.1|^q ∧ Ω p ≤ C*|p.1|^q) →
    (∀ p ∈ S,
      |F p| ≤ M*ε*|p.1|^(q+1-η) ∧ |G p| ≤ M*ε*|p.1|^(1-α-η) ∧
      |Real.log (Ω p)-Real.log (Ωb p)| ≤ M*ε*|p.1|^(-η) ∧
      |R p| ≤ M*ε*|p.1|^(q+2-η)) →
    ∀ p ∈ S,
      outgoingDifferenceEnergy F p.1 t p.2 ≤ B*ε^2*|p.1|^(2*(q+1-2*η)) ∧
      incomingDifferenceEnergy G p.1 t p.2 ≤ B*ε^2*|p.1|^(2*(2-α-2*η)) ∧
      |Ω p-Ωb p| ≤ B*ε*|p.1|^(q-2*η) ∧ |R p| ≤ B*ε*|p.1|^(q+2-2*η) := by
  obtain ⟨B,hB,_,est⟩ := exterior_boot_printed q α η M C hη hq hα hM hC
  refine ⟨B,hB,?_⟩
  intro a t VSharp ε hat ht ha hW hε Ωb Ω F G R S hL hPoint p hp
  exact (est hat ht ha hW hε hL hPoint p hp).2.2.2.2

/-- Enlarge the common coefficient of the two energies and the two metric
comparison estimates with their weights fixed. -/
theorem exteriorNative_energyMono {q α η B C ε t : ℝ} {Q DB : Set (ℝ × ℝ)}
    {Ω r φ Ωb rb φb : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (hε : 0 ≤ ε) (hBC : B ≤ C) :
    let x := |p.1|
    let dv := fun z => partialV Q φ z - (1-ε)*partialV DB φb z
    let du := fun z => partialU Q φ z - (1-ε)*partialU DB φb z
    outgoingDifferenceEnergy dv p.1 t p.2 ≤ B*ε^2*x^(2*(q+1-2*η)) ∧
    incomingDifferenceEnergy du p.1 t p.2 ≤ B*ε^2*x^(2*(2-α-2*η)) ∧
    |Ω p-Ωb p| ≤ B*ε*x^(q-2*η) ∧
    |partialV Q r p-partialV DB rb p| ≤ B*ε*x^(q+2-2*η) →
    outgoingDifferenceEnergy dv p.1 t p.2 ≤ C*ε^2*x^(2*(q+1-2*η)) ∧
    incomingDifferenceEnergy du p.1 t p.2 ≤ C*ε^2*x^(2*(2-α-2*η)) ∧
    |Ω p-Ωb p| ≤ C*ε*x^(q-2*η) ∧
    |partialV Q r p-partialV DB rb p| ≤ C*ε*x^(q+2-2*η) := by
  intro x dv du h
  have up {z y w : ℝ} (hz : z ≤ B*y*w) (hy : 0 ≤ y) (hw : 0 ≤ w) :=
    hz.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hBC hy) hw)
  exact ⟨up h.1 (sq_nonneg ε) (by positivity),up h.2.1 (sq_nonneg ε) (by positivity),
    up h.2.2.1 hε (by positivity),up h.2.2.2 hε (by positivity)⟩

end CriticalCollapse.Cond
