module

public import CriticalCollapse.Proofs.RrChainC.Bondi
public import CriticalCollapse.Proofs.Gt36.BondiFields
public import CriticalCollapse.Model.IsDoubleNullSolution

@[expose] public section
namespace CriticalCollapse.RrChainC
open Set DoubleNull Gt36

/-- Graph node RR-64-B2-SEAM (C23 §6.2): finite radial iterates of a
Cq field have the expected within-domain regularity, whenever the actual
outgoing radius derivative is Cq and nonzero. This is the local calculus
step used after the source seam supplier establishes matching regularity. -/
theorem rr64b2Seam_radialRegularity {D : Set (ℝ × ℝ)} {r f : ℝ × ℝ → ℝ}
    (hD : UniqueDiffOn ℝ D) (q : ℕ)
    (hr : ContDiffOn ℝ q (partialV D r) D) (hf : ContDiffOn ℝ q f D)
    (hrv : ∀ p ∈ D, partialV D r p ≠ 0) :
    ∀ k : ℕ, k ≤ q → ContDiffOn ℝ (q-k : ℕ) ((radialOperator D r)^[k] f) D := by
  intro k
  induction k with
  | zero => intro hk; simpa using hf
  | succ k ih =>
    intro hk
    have hprev := ih (by omega)
    have heq : q-k = q-(k+1)+1 := by omega
    have hprev' : ContDiffOn ℝ ((q-(k+1) : ℕ)+1) ((radialOperator D r)^[k] f) D := by
      convert hprev using 1
      exact_mod_cast heq.symm
    have hdiff := contDiffOn_partialV hprev' hD
    have hrsmall : ContDiffOn ℝ (q-(k+1) : ℕ) (partialV D r) D :=
      hr.of_le (by exact_mod_cast Nat.sub_le q (k+1))
    rw [Function.iterate_succ_apply']
    change ContDiffOn ℝ (q-(k+1) : ℕ)
      (fun p => (partialV D r p)⁻¹*partialV D ((radialOperator D r)^[k] f) p) D
    exact (hrsmall.inv hrv).mul hdiff

/-- Graph node RR-64-B2-SEAM (C23 §6.2): all consumed radial Bondi
outputs are continuous on the actual domain, hence across any included
seam once C3/C4 matching has been established. Gamma and gammabar use the
landed Bondi carriers; n phi pulls back to the frozen partialU phi.
No higher-order lapse regularity or quantitative seam bound is asserted. -/
theorem rr64b2Seam_bondiContinuity {D : Set (ℝ × ℝ)}
    {Omega r phi : ℝ × ℝ → ℝ} {Λ : ℝ}
    (hsol : IsDoubleNullSolution 3 Λ D Omega r phi)
    (hrv : ∀ p ∈ D, partialV D r p ≠ 0) :
    (∀ k : ℕ, k ≤ 3 → ContinuousOn
      ((radialOperator D r)^[k] (bondiGamma D Omega r)) D) ∧
    (∀ k : ℕ, k ≤ 3 → ContinuousOn
      ((radialOperator D r)^[k] (bondiGammabar D r)) D) ∧
    (∀ k : ℕ, k ≤ 3 → ContinuousOn ((radialOperator D r)^[k] phi) D) ∧
    (∀ k : ℕ, k ≤ 2 → ContinuousOn ((radialOperator D r)^[k] (partialU D phi)) D) := by
  have hr : ContDiffOn ℝ 3 (partialV D r) D :=
    contDiffOn_partialV hsol.2.2.2.1 hsol.2.1
  have hru : ContDiffOn ℝ 3 (partialU D r) D :=
    contDiffOn_partialU hsol.2.2.2.1 hsol.2.1
  have hgamma : ContDiffOn ℝ 3 (bondiGamma D Omega r) D := hsol.2.2.1.div hr hrv
  have hgammabar : ContDiffOn ℝ 3 (bondiGammabar D r) D := contDiffOn_const.mul hru
  have hnphi : ContDiffOn ℝ 2 (partialU D phi) D := contDiffOn_partialU hsol.2.2.2.2.1 hsol.2.1
  refine ⟨?_,?_,?_,?_⟩
  · intro k hk
    exact (rr64b2Seam_radialRegularity hsol.2.1 3 hr hgamma hrv k hk).continuousOn
  · intro k hk
    exact (rr64b2Seam_radialRegularity hsol.2.1 3 hr hgammabar hrv k hk).continuousOn
  · intro k hk
    exact (rr64b2Seam_radialRegularity hsol.2.1 3 hr hsol.2.2.2.2.1 hrv k hk).continuousOn
  · intro k hk
    exact (rr64b2Seam_radialRegularity hsol.2.1 2 (hr.of_le (by norm_num)) hnphi hrv k hk).continuousOn

end CriticalCollapse.RrChainC
