module

public import CriticalCollapse.Proofs.BpChainA.BsSolution

@[expose] public section
namespace CriticalCollapse.BpChainA
open Set Model2

/-- Graph node BP-BG#improve-A1, Ray-v calculus input
: the actual gamma derivative is gamma
 times the theta energy density, in the frozen within-domain convention. -/
theorem gamma_v_identity {Λ : ℝ} {D : Set (ℝ × ℝ)}
    {Ω2 r φ : ℝ × ℝ → ℝ} (hs : IsDoubleNullSolution 3 Λ D Ω2 r φ)
    (hreg : ∀ p ∈ D, 0 < partialV D r p) {p : ℝ × ℝ} (hp : p ∈ D) (hr : 0 ≤ r p) :
    partialV D (renormLapse D Ω2 r) p =
      renormLapse D Ω2 r p * ((renormDvPhi D r φ p) ^ 2 * partialV D r p) := by
  have hr2 : ContDiffOn ℝ 2 r D := hs.2.2.2.1.of_le (by norm_num)
  have hdv : ContDiffOn ℝ 1 (partialV D r) D := DoubleNull.contDiffOn_partialV hr2 hs.2.1
  have hg1 : ContDiffOn ℝ 1 (renormLapse D Ω2 r) D :=
    (hs.2.2.1.of_le (by norm_num)).div hdv (fun p hp => (hreg p hp).ne')
  have hgp : 0 < renormLapse D Ω2 r p := div_pos (hs.2.2.2.2.2.1 _ hp) (hreg p hp)
  have hlog : partialV D (fun q => Real.log (renormLapse D Ω2 r q)) p =
      partialV D (renormLapse D Ω2 r) p / renormLapse D Ω2 r p := by
    have hh := (Real.hasDerivAt_log hgp.ne').comp_hasFDerivWithinAt p
      (hg1.differentiableOn (by norm_num) p hp).hasFDerivWithinAt
    have he := congrArg (fun L : (ℝ × ℝ) →L[ℝ] ℝ => L (0, 1)) (hh.fderivWithin (hs.2.1 p hp))
    simpa [partialV, Function.comp_def, div_eq_mul_inv, mul_comm] using he
  have hh := Ident.w2DvLogGamma (solution_two_of_three hs) hp (hreg p hp).ne' hr
  have he := hlog.symm.trans (hh.1.trans hh.2)
  exact (div_eq_iff hgp.ne').mp he |>.trans (by ring)

/-- Graph node BP-BG#improve-A1, product transport
: the displayed two terms are the actual
outgoing derivative of r gamma. -/
theorem radius_gamma_v_identity {Λ : ℝ} {D : Set (ℝ × ℝ)}
    {Ω2 r φ : ℝ × ℝ → ℝ} (hs : IsDoubleNullSolution 3 Λ D Ω2 r φ)
    (hreg : ∀ p ∈ D, 0 < partialV D r p) {p : ℝ × ℝ} (hp : p ∈ D) (hr : 0 ≤ r p) :
    partialV D (fun q => r q * renormLapse D Ω2 r q) p =
      renormLapse D Ω2 r p * partialV D r p +
        r p * renormLapse D Ω2 r p * ((renormDvPhi D r φ p) ^ 2 * partialV D r p) := by
  have hr2 : ContDiffOn ℝ 2 r D := hs.2.2.2.1.of_le (by norm_num)
  have hdv : ContDiffOn ℝ 1 (partialV D r) D := DoubleNull.contDiffOn_partialV hr2 hs.2.1
  have hg1 : ContDiffOn ℝ 1 (renormLapse D Ω2 r) D :=
    (hs.2.2.1.of_le (by norm_num)).div hdv (fun p hp => (hreg p hp).ne')
  rw [DoubleNull.partialV_mul (hs.2.1 p hp)
    (hs.2.2.2.1.differentiableOn (by norm_num) p hp) (hg1.differentiableOn (by norm_num) p hp),
    gamma_v_identity hs hreg hp hr]
  ring

end CriticalCollapse.BpChainA
