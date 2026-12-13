module

public import CriticalCollapse.Proofs.B0ChainA.JetTransport

@[expose] public section

set_option autoImplicit false

namespace CriticalCollapse.B0ChainA

open Set B0 B0.Hyp51

/-- Graph node B0-JET#transport-system:
the first two scalar source coefficients are the explicit Leibniz expansion.
The second coefficient contains the new jets only in N1, linearly. -/
theorem jet_scalarSourceExpansion {Q : Rectangle} {Λ : ℝ}
    {r l φ : ℝ × ℝ → ℝ} (h : Inputs Q Λ r l φ) :
    EqOn (v Q 1 (G Q r φ))
      (fun p => -(N1 Q r φ p * M r p + numerator Q r φ p * M1 Q r p)) Q.domain ∧
    EqOn (v Q 2 (G Q r φ))
      (fun p => -(N2 Q r φ p * M r p + 2 * N1 Q r φ p * M1 Q r p +
        numerator Q r φ p * M2 Q r p)) Q.domain := by
  have hj := v2_scale (-1) (v2_mul (numerator_jet h) (reciprocal_jet h))
  have hj' : V2 Q (G Q r φ)
      (fun p => -(N1 Q r φ p * M r p + numerator Q r φ p * M1 Q r p))
      (fun p => -(N2 Q r φ p * M r p + 2 * N1 Q r φ p * M1 Q r p +
        numerator Q r φ p * M2 Q r p)) := by
    apply hj.congr
    · intro p _; dsimp [G, M]; ring
    · intro p _; ring
    · intro p _; ring
  exact v2_eq Q (G_regular h) hj'

/-- Graph node B0-JET#transport-system:
the first differentiated radius source depends only on order-zero and order-one
radius and lapse data, as required at the second triangular step. -/
theorem jet_radiusSourceExpansion {Q : Rectangle} {Λ : ℝ}
    {r l φ : ℝ × ℝ → ℝ} (h : Inputs Q Λ r l φ) :
    EqOn (v Q 1 (HR Λ l r))
      (fun p => Λ / 2 * (v Q 1 (om l) p * r p + om l p * v Q 1 r p)) Q.domain := by
  have hj := v3_scale (Λ / 2)
    (v3_mul (v3_frozen Q h.ell_regular.exp)
      (v3_frozen Q (h.r_regular.of_le (by norm_num))))
  exact (v3_eq Q (HR_regular h) hj).1

/-- Graph node B0-JET#transport-system:
all ten expanded transport equations on either one-sided rectangle. J is the
source-defined actual derivative jet, so lower mixed derivatives retain their
frozen within-domain meanings. The top derivative uses the Schwarz theorem.
Together with the explicit N/N1/N2 and F1-F5 definitions these are the complete
finite triangular system, with order four occurring only for radius. -/
theorem b0Jet_transport_expanded {Q : Rectangle} {Λ : ℝ}
    {r l φ : ℝ × ℝ → ℝ} (h : Inputs Q Λ r l φ) {p : ℝ × ℝ}
    (hp : p ∈ Q.domain) :
    let J := jet Q Λ r l φ (fun _ => p)
    HasDerivWithinAt (fun u => v Q 1 r (u,p.2))
      (Λ / 2 * J.Om 0 * J.r 0) Q.I p.1 ∧
    HasDerivWithinAt (fun u => v Q 2 r (u,p.2))
      (Λ / 2 * (J.OmV 0 * J.r 0 + J.Om 0 * J.rV 0)) Q.I p.1 ∧
    HasDerivWithinAt (fun u => v Q 3 r (u,p.2)) (J.rhsF4 Λ 0) Q.I p.1 ∧
    HasDerivWithinAt (fun u => v Q 4 r (u,p.2)) (J.rhsF5 Λ 0) Q.I p.1 ∧
    HasDerivWithinAt (fun u => v Q 1 φ (u,p.2)) (-(J.N 0 * J.M 0)) Q.I p.1 ∧
    HasDerivWithinAt (fun u => v Q 2 φ (u,p.2))
      (-(J.N1 0 * J.M 0 + J.N 0 * J.M1 0)) Q.I p.1 ∧
    HasDerivWithinAt (fun u => v Q 3 φ (u,p.2)) (J.rhsF1 0) Q.I p.1 ∧
    HasDerivWithinAt (fun u => v Q 1 l (u,p.2))
      (-J.phiU 0 * J.phiV 0 + Λ / 2 * J.Om 0) Q.I p.1 ∧
    HasDerivWithinAt (fun u => v Q 2 l (u,p.2)) (J.rhsF2 Λ 0) Q.I p.1 ∧
    HasDerivWithinAt (fun u => v Q 3 l (u,p.2)) (J.rhsF3 Λ 0) Q.I p.1 := by
  dsimp only
  obtain ⟨ht,hR,_,_⟩ := b0Jet_transport_onRectangle h
  obtain ⟨hL2,hL3⟩ := lapse_formulas h (fun _ => p) (u := 0) hp
  obtain ⟨hR3,hR4⟩ := radius_formulas h (fun _ => p) (u := 0) hp
  have hP3 := scalar_formula h (fun _ => p) (u := 0) hp
  have hr1 := hR 1 (by omega) (by omega) p hp
  have hr2 := hR 2 (by omega) (by omega) p hp
  have hr3 := hR 3 (by omega) (by omega) p hp
  have hr4 := hR 4 (by omega) (by omega) p hp
  have hp1 := (ht 1 (by omega) (by omega) p hp).1
  have hp2 := (ht 2 (by omega) (by omega) p hp).1
  have hp3 := (ht 3 (by omega) (by omega) p hp).1
  have hl1 := (ht 1 (by omega) (by omega) p hp).2
  have hl2 := (ht 2 (by omega) (by omega) p hp).2
  have hl3 := (ht 3 (by omega) (by omega) p hp).2
  norm_num only [Nat.reduceSub, Function.iterate_zero_apply] at hr1 hr2 hr3 hr4 hp1 hp2 hp3 hl1 hl2 hl3
  change HasDerivWithinAt _ (v Q 1 (HR Λ l r) p) _ _ at hr2
  change HasDerivWithinAt _ (v Q 1 (G Q r φ) p) _ _ at hp2
  change HasDerivWithinAt _ ((jet Q Λ r l φ (fun _ => p)).rUVVV 0) _ _ at hr3
  change HasDerivWithinAt _ ((jet Q Λ r l φ (fun _ => p)).rUVVVV 0) _ _ at hr4
  change HasDerivWithinAt _ ((jet Q Λ r l φ (fun _ => p)).phiUVVV 0) _ _ at hp3
  change HasDerivWithinAt _ ((jet Q Λ r l φ (fun _ => p)).ellUVV 0) _ _ at hl2
  change HasDerivWithinAt _ ((jet Q Λ r l φ (fun _ => p)).ellUVVV 0) _ _ at hl3
  rw [jet_radiusSourceExpansion h hp] at hr2
  rw [(jet_scalarSourceExpansion h).1 hp] at hp2
  rw [hR3] at hr3
  rw [hR4] at hr4
  rw [hP3] at hp3
  rw [hL2] at hl2
  rw [hL3] at hl3
  refine ⟨?_,hr2,hr3,hr4,?_,hp2,hp3,?_,hl2,hl3⟩
  · simpa only [v, Function.iterate_zero_apply, HR, jet, mul_assoc] using hr1
  · exact hp1
  · simpa only [v, Function.iterate_zero_apply, HL, jet, neg_mul] using hl1

/-- Graph node B0-JET#transport-system:
the lower mixed entries and all lapse derivatives of the actual source jet
satisfy the identities used to eliminate mixed factors in the triangular system. -/
theorem jet_sourceData_onRectangle {Q : Rectangle} {Λ : ℝ}
    {r l φ : ℝ × ℝ → ℝ} (h : Inputs Q Λ r l φ)
    (gamma : ℝ → ℝ × ℝ) {u : ℝ} (hp : gamma u ∈ Q.domain) :
    let J := jet Q Λ r l φ gamma
    J.rUV u = Λ / 2 * J.Om u * J.r u ∧
    J.rUVV u = Λ / 2 * (J.OmV u * J.r u + J.Om u * J.rV u) ∧
    J.phiUV u = -(J.N u * J.M u) ∧
    J.phiUVV u = -(J.N1 u * J.M u + J.N u * J.M1 u) ∧
    J.OmV u = J.Om u * J.ellV u ∧
    J.OmVV u = J.Om u * (J.ellVV u + J.ellV u ^ 2) ∧
    J.OmVVV u = J.Om u * (J.ellVVV u +
      3 * J.ellVV u * J.ellV u + J.ellV u ^ 3) := by
  obtain ⟨ho1,ho2,ho3⟩ := omega_formulas h.ell_regular
  refine ⟨?_,?_,?_,?_,ho1 hp,ho2 hp,ho3 hp⟩
  · change v Q 1 (partialU Q.domain r) (gamma u) = _
    rw [lower_mixed Q 1 (h.r_regular.of_le (by norm_num)) hp]
    change partialU Q.domain (partialV Q.domain r) (gamma u) = _
    rw [h.radius_eq hp]
    dsimp [HR,jet]; ring
  · change v Q 2 (partialU Q.domain r) (gamma u) = _
    rw [lower_mixed Q 2 (h.r_regular.of_le (by norm_num)) hp]
    rw [mixed_frozen Q (by omega : 1 ≤ 3) h.r_regular (HR_regular h)
      h.radius_eq 1 (by omega) hp]
    exact jet_radiusSourceExpansion h hp
  · change v Q 1 (partialU Q.domain φ) (gamma u) = _
    rw [lower_mixed Q 1 (h.phi_regular.of_le (by norm_num)) hp]
    change partialU Q.domain (partialV Q.domain φ) (gamma u) = _
    rw [h.scalar_eq hp]
    rfl
  · change v Q 2 (partialU Q.domain φ) (gamma u) = _
    rw [lower_mixed Q 2 h.phi_regular hp]
    rw [mixed_frozen Q (by omega : 1 ≤ 2) h.phi_regular (G_regular h)
      h.scalar_eq 1 (by omega) hp]
    exact (jet_scalarSourceExpansion h).1 hp

end CriticalCollapse.B0ChainA
