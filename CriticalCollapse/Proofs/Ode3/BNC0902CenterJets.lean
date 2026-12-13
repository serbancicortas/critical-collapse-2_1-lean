module

public import CriticalCollapse.Proofs.CentreExt.RhoTCoordinates

@[expose] public section

/-! A centre-trace differentiation step for the regular-centre specialization of BNC09-02. -/

namespace CriticalCollapse
namespace Ode3

open Set

/-- Graph node BNC09-02 (BNC09 L175; centre normalization in Model2 L159-L181): if a field is
constant along the diagonal centre trace, the sum of its two null partials vanishes there. This
is the tangential derivative along Γ, written for a general domain and a within-domain derivative. -/
theorem partialU_add_partialV_eq_zero_of_const_on_diagonal
    {D : Set (ℝ × ℝ)} {F : ℝ × ℝ → ℝ} {t c : ℝ}
    (hF : DifferentiableWithinAt ℝ F D (t, t))
    (htrace : ∀ s : ℝ, ((s, s) : ℝ × ℝ) ∈ D → F (s, s) = c)
    (hdiag : UniqueDiffWithinAt ℝ {s : ℝ | ((s, s) : ℝ × ℝ) ∈ D} t)
    (hD : UniqueDiffWithinAt ℝ D (t, t))
    (hp : ((t, t) : ℝ × ℝ) ∈ D) :
    partialU D F (t, t) + partialV D F (t, t) = 0 := by
  let S : Set ℝ := {s : ℝ | ((s, s) : ℝ × ℝ) ∈ D}
  let L := fderivWithin ℝ F D (t, t)
  have hdiag' : HasDerivWithinAt (fun s : ℝ => ((s, s) : ℝ × ℝ)) ((1 : ℝ), (1 : ℝ)) S t :=
    ((hasDerivAt_id t).prodMk (hasDerivAt_id t)).hasDerivWithinAt
  have hmaps : MapsTo (fun s : ℝ => ((s, s) : ℝ × ℝ)) S D := fun _ hs => hs
  have hcomp : HasDerivWithinAt (fun s => F (s, s)) (L ((1 : ℝ), (1 : ℝ))) S t :=
    hF.hasFDerivWithinAt.comp_hasDerivWithinAt (f := fun s : ℝ => ((s, s) : ℝ × ℝ)) t
      hdiag' hmaps
  have hzero : HasDerivWithinAt (fun s => F (s, s)) 0 S t :=
    (hasDerivWithinAt_const t S c).congr (fun s hs => htrace s hs) (htrace t hp)
  have hL : L ((1 : ℝ), (1 : ℝ)) = 0 := hdiag.eq_deriv _ hcomp hzero
  rw [DoubleNull.partialU_eq_of_hasFDerivWithinAt hF.hasFDerivWithinAt hD,
    DoubleNull.partialV_eq_of_hasFDerivWithinAt hF.hasFDerivWithinAt hD]
  rw [CentreExt.clm_apply_pair] at hL
  simpa [L] using hL

/-- Regular-centre radius jets of order two in the centre-normalized gauge. This derives
`r20=r02=0` from the frozen solution equations and centre data rather than assuming those jets. -/
theorem bnc0902_regular_centre_radius_second_jets
    {k : ℕ} {Λ t : ℝ} {D : Set (ℝ × ℝ)} {Ω2 r φ : ℝ × ℝ → ℝ}
    (hk : 3 ≤ k)
    (hsol : IsDoubleNullSolution k Λ D Ω2 r φ)
    (hnorm : Model2.IsCenterNormalized D r)
    (hdiagAll : ∀ s : ℝ, ((s, s) : ℝ × ℝ) ∈ D →
      UniqueDiffWithinAt ℝ {q : ℝ | ((q, q) : ℝ × ℝ) ∈ D} s)
    (hpi : ((t, t) : ℝ × ℝ) ∈ closure (interior D))
    (hp : ((t, t) : ℝ × ℝ) ∈ D) :
    partialU D (partialU D r) (t, t) = 0 ∧ partialV D (partialV D r) (t, t) = 0 := by
  rcases hsol with ⟨_, hD, hΩ, hR, hφ, hpos, heqs⟩
  have hr3 : ContDiffOn ℝ 3 r D := hR.of_le (by exact_mod_cast (show 3 ≤ k + 1 by omega))
  have hr2 : ContDiffOn ℝ 2 r D := hr3.of_le (by norm_num)
  have hzero : ∀ s : ℝ, ((s, s) : ℝ × ℝ) ∈ D → r (s, s) = 0 := by
    intro s hs
    have hc : ((s, s) : ℝ × ℝ) ∈ D ∩ CriticalCollapse.centerLine := ⟨hs, rfl⟩
    have hz : ((s, s) : ℝ × ℝ) ∈ {q | q ∈ D ∧ r q = 0} := by
      rw [hnorm.1]
      exact hc
    exact hz.2
  have huTrace : ∀ s : ℝ, ((s, s) : ℝ × ℝ) ∈ D → partialU D r (s, s) = -(1 / 2 : ℝ) := by
    intro s hs
    have hu := CentreExt.partialU_eq_neg_half_of_centre
      (DoubleNull.differentiableWithinAt_of_contDiffOn hr3 (by norm_num) hs)
      hzero hs (hdiagAll s hs) (hnorm.2 s hs)
    linarith
  have hvTrace : ∀ s : ℝ, ((s, s) : ℝ × ℝ) ∈ D → partialV D r (s, s) = 1 / 2 := hnorm.2
  have hpartialU2 : ContDiffOn ℝ 2 (partialU D r) D :=
    DoubleNull.contDiffOn_partialU (n := 2) hr3 hD
  have hpartialV2 : ContDiffOn ℝ 2 (partialV D r) D :=
    DoubleNull.contDiffOn_partialV (n := 2) hr3 hD
  have hdiffU : DifferentiableWithinAt ℝ (partialU D r) D (t, t) :=
    DoubleNull.differentiableWithinAt_of_contDiffOn hpartialU2 (by norm_num) hp
  have hdiffV : DifferentiableWithinAt ℝ (partialV D r) D (t, t) :=
    DoubleNull.differentiableWithinAt_of_contDiffOn hpartialV2 (by norm_num) hp
  have htanU := partialU_add_partialV_eq_zero_of_const_on_diagonal hdiffU huTrace
    (hdiagAll t hp) (hD (t, t) hp) hp
  have htanV := partialU_add_partialV_eq_zero_of_const_on_diagonal hdiffV hvTrace
    (hdiagAll t hp) (hD (t, t) hp) hp
  have hruv : partialU D (partialV D r) (t, t) = 0 := by
    have heq := (heqs (t, t) hp).2.1
    rw [hzero t hp] at heq
    linarith
  have hcomm := DoubleNull.partialU_partialV_comm hr2 hD hp hpi
  constructor
  · rw [← hcomm] at htanU
    linarith
  · linarith

end Ode3
end CriticalCollapse
