module

public import CriticalCollapse.Proofs.CentreExt.RhoTCoordinates
public import CriticalCollapse.Proofs.Ode3.BNC0902CenterJets

@[expose] public section

namespace CriticalCollapse
namespace Alg30

/-- Graph node RR-63-DC2-J0: the first-order scalar
regularity relation at a centre point follows directly from the scalar wave equation and the
centre radius gauge. -/
theorem rr63Dc2J0_scalarFirstJet
    {D : Set (ℝ × ℝ)} {r φ : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (hr : r p = 0)
    (hur : partialU D r p = -1 / 2)
    (hvr : partialV D r p = 1 / 2)
    (hwave : 2 * r p * partialU D (partialV D φ) p =
      -(partialU D r p * partialV D φ p) - partialV D r p * partialU D φ p) :
    partialU D φ p = partialV D φ p := by
  rw [hr, hur, hvr] at hwave
  nlinarith

/-- Graph node RR-63-DC2-J0: the radius part of
Lemma J, on a regular centre diagonal. The domain regularity conditions express the within-domain
derivative convention at the boundary; the wave equation is the source equation (L.766). -/
theorem rr63Dc2J0_radiusJet
    {Λ t : ℝ} {D : Set (ℝ × ℝ)} {Ω2 r : ℝ × ℝ → ℝ}
    (hD : UniqueDiffOn ℝ D)
    (hr : ContDiffOn ℝ 2 r D)
    (hdiag : ∀ s : ℝ, ((s, s) : ℝ × ℝ) ∈ D →
      UniqueDiffWithinAt ℝ {s : ℝ | ((s, s) : ℝ × ℝ) ∈ D} s)
    (hpi : ((t, t) : ℝ × ℝ) ∈ closure (interior D))
    (hp : ((t, t) : ℝ × ℝ) ∈ D)
    (hzero : ∀ s : ℝ, ((s, s) : ℝ × ℝ) ∈ D → r (s, s) = 0)
    (hv : ∀ s : ℝ, ((s, s) : ℝ × ℝ) ∈ D → partialV D r (s, s) = 1 / 2)
    (hwave : 2 * partialU D (partialV D r) (t, t) =
      Λ * Ω2 (t, t) * r (t, t)) :
    partialU D r (t, t) = -1 / 2 ∧
      partialU D (partialV D r) (t, t) = 0 ∧
      partialV D (partialV D r) (t, t) = 0 ∧
      partialU D (partialU D r) (t, t) = 0 := by
  have hpdiag : ((t, t) : ℝ × ℝ) ∈ D := hp
  have huTrace : ∀ s : ℝ, ((s, s) : ℝ × ℝ) ∈ D →
      partialU D r (s, s) = -1 / 2 := by
    intro s hs
    have hdif : DifferentiableWithinAt ℝ r D (s, s) :=
      DoubleNull.differentiableWithinAt_of_contDiffOn hr (by norm_num) hs
    have ht := CentreExt.partialU_eq_neg_half_of_centre hdif hzero hs (hdiag s hs) (hv s hs)
    linarith
  have hu : partialU D r (t, t) = -1 / 2 := huTrace t hpdiag
  have huv : partialU D (partialV D r) (t, t) = 0 := by
    rw [hzero t hpdiag] at hwave
    linarith
  have hcomm := DoubleNull.partialU_partialV_comm hr hD hp hpi
  have hvv : partialV D (partialV D r) (t, t) = 0 := by
    have hdiff : DifferentiableWithinAt ℝ (partialV D r) D (t, t) :=
      DoubleNull.differentiableWithinAt_partialV hr hD hp
    have ht := Ode3.partialU_add_partialV_eq_zero_of_const_on_diagonal
      hdiff hv (hdiag t hp) (hD (t, t) hp) hp
    rw [huv] at ht
    linarith
  have huu : partialU D (partialU D r) (t, t) = 0 := by
    have hdiff : DifferentiableWithinAt ℝ (partialU D r) D (t, t) :=
      DoubleNull.differentiableWithinAt_partialU hr hD hp
    have ht := Ode3.partialU_add_partialV_eq_zero_of_const_on_diagonal
      hdiff huTrace (hdiag t hp) (hD (t, t) hp) hp
    rw [← hcomm] at ht
    rw [huv] at ht
    linarith
  exact ⟨hu, huv, hvv, huu⟩

end Alg30
end CriticalCollapse
