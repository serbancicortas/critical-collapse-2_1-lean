module

public import CriticalCollapse.Proofs.EpsChainB.RealFirstStripSource
public import CriticalCollapse.Proofs.Prio12.FirstStripFubini

@[expose] public section
namespace CriticalCollapse.Prio12
open Set MeasureTheory

/-- RR-64-B1, L.1535–1539 and L.1601. The two weak energy sublevels
on a covered test past bound the damped bulk and each incoming slice
of its curved past at the base point's weight. -/
theorem rr64b1_weakEnergyInputs {uIn t K β a δ₁ δ₂ : ℝ}
    (ht : t < 0) (hK : 0 < K) (hβ : 0 < β)
    {T : Set (ℝ × ℝ)} {f g : ℝ × ℝ → ℝ} :
    let VC := fun x : ℝ => -(K*|x|^β)
    let uC := fun W : ℝ => -(|W|/K)^(1/β)
    let E := {q : ℝ × ℝ | uIn ≤ q.1 ∧ q.1 ≤ t ∧ VC q.1 ≤ q.2 ∧ q.2 ≤ VC t}
    let Q := fun q : ℝ × ℝ =>
      {z : ℝ × ℝ | z.1 ∈ Icc q.1 (uC q.2) ∧ VC z.1 ≤ z.2 ∧ z.2 ≤ q.2}
    T ⊆ E → (∀ p ∈ T, Q p ⊆ T) →
    (∀ p ∈ T,
      (∫ W in VC p.1..p.2, (g (p.1,W))^2) +
        (∫ q in Q p, |q.1|⁻¹*(g q)^2 ∂(volume.prod volume)) ≤ |p.1|^δ₁ ∧
      (∫ x in p.1..uC p.2, |x|^a*(f (x,p.2))^2) ≤ |p.1|^δ₂) →
    ∀ p ∈ T,
      (∫ q in Q p, |q.1|⁻¹*(g q)^2) ≤ |p.1|^δ₁ ∧
      ∀ W ∈ Icc (VC p.1) p.2, (∫ x in p.1..uC W, |x|^a*(f (x,W))^2) ≤ |p.1|^δ₂ := by
  intro VC uC E Q hTE hPast hEnergy p hp
  have hE := hTE hp
  have hFlux : 0 ≤ ∫ W in VC p.1..p.2, (g (p.1,W))^2 :=
    intervalIntegral.integral_nonneg hE.2.2.1 (fun W _ => sq_nonneg _)
  refine ⟨?_,?_⟩
  · rw [Measure.volume_eq_prod]
    exact (le_add_of_nonneg_left hFlux).trans (hEnergy p hp).1
  · intro W hW
    obtain ⟨x,⟨hx,hxV⟩,_⟩ := EpsChainB.realFirstStrip_matchingPoint ht hK hβ hE
    have hTop : uC p.2 = x :=
      strip2B_realFirstStripMatchingTime hK hβ (hx.2.trans_lt ht) hxV
    have hPt : (p.1,W) ∈ Q p := ⟨⟨le_rfl,hTop ▸ hx.1⟩,hW.1,hW.2⟩
    exact (hEnergy (p.1,W) (hPast p hp hPt)).2

end CriticalCollapse.Prio12
