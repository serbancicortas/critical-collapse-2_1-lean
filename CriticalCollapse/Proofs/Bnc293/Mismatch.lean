module

public import CriticalCollapse.Proofs.Bnc293.OutgoingJets

@[expose] public section

namespace CriticalCollapse.Bnc293

open Set LocexLean LocexJet2

/-- Graph node BN-06: the fifth outgoing
radius jet of the unchanged cone minus that of the rescaled centre datum
has precisely the claimed nonzero mismatch. -/
theorem bn06_radius_mismatch (s₀ s₁ : JetSystem) {ε q u : ℝ}
    (hI : s₁.I = s₀.I) (hΛ : s₁.Λ = s₀.Λ)
    (hF : EqOn s₁.F (fun t => (1-ε) * s₀.F t) s₀.I)
    (hu : u ∈ s₀.I) (hu0 : u < 0)
    (hdatum : derivWithin s₀.F s₀.I u = q / |u|)
    (hΛ0 : s₀.Λ < 0) (hε0 : 0 < ε) (hε2 : ε < 2) (hq : q ≠ 0) :
    outgoingCentreJet s₀.I s₀.R 5 u - outgoingCentreJet s₁.I s₁.R 5 u =
      (3*|s₀.Λ|/16) * ε*(2-ε)*q^2/u^2 ∧
    outgoingCentreJet s₀.I s₀.R 5 u ≠ outgoingCentreJet s₁.I s₁.R 5 u := by
  have hu₁ : u ∈ s₁.I := hI.symm ▸ hu
  have hd : derivWithin s₁.F s₁.I u = (1-ε)*derivWithin s₀.F s₀.I u := by
    rw [hI, derivWithin_congr hF (hF hu), derivWithin_const_mul_field]
  have he : outgoingCentreJet s₀.I s₀.R 5 u - outgoingCentreJet s₁.I s₁.R 5 u =
      (3*|s₀.Λ|/16) * ε*(2-ε)*q^2/u^2 := by
    rw [bn06_radius_outgoing_five s₀ hu, bn06_radius_outgoing_five s₁ hu₁,
      hΛ, hd, hdatum, abs_of_neg hu0]
    field_simp
    ring
  refine ⟨he,?_⟩
  have hp : 0 < (3*|s₀.Λ|/16) * ε*(2-ε)*q^2/u^2 := by
    have hL : 0 < |s₀.Λ| := abs_pos.mpr hΛ0.ne
    have h2 : 0 < 2-ε := sub_pos.mpr hε2
    have hq2 : 0 < q^2 := sq_pos_of_ne_zero hq
    have hu2 : 0 < u^2 := sq_pos_of_ne_zero hu0.ne
    positivity
  intro h
  rw [h, sub_self] at he
  linarith

/-- Graph node BN-06: the background
logarithmic centre datum has the claimed derivative within its centre interval. -/
theorem bn06_centreDatum_deriv {I : Set ℝ} (hI : UniqueDiffOn ℝ I)
    {q u : ℝ} (hu : u ∈ I) (hu0 : u < 0) :
    derivWithin (fun t : ℝ => -q * Real.log (-t)) I u = q / |u| := by
  have hd := (((hasDerivAt_id u).neg).log (neg_ne_zero.mpr hu0.ne)).const_mul (-q)
  have he : derivWithin (fun t : ℝ => -q * Real.log (-t)) I u = -q * (-1 / -u) := by
    simpa only [Pi.neg_apply, id_eq] using hd.hasDerivWithinAt.derivWithin (hI u hu)
  rw [he]
  simp [abs_of_neg hu0, div_eq_mul_inv]

end CriticalCollapse.Bnc293
