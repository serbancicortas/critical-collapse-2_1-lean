module

public import CriticalCollapse.Proofs.MiscBGB.StripCorner
public import CriticalCollapse.Proofs.MiscBGB.SourceCharts
public import CriticalCollapse.Proofs.DoubleNull.Reparam

@[expose] public section

namespace CriticalCollapse.MiscBGB
open Set NCData DoubleNull

/-- Paper L2385-L2390: the source epsilon matching curve is increasing
on the negative u-axis, for either sign of its nonzero scalar parameter. -/
theorem epsilon_curve_monotone {c Lambda eps : ℝ}
    (hLambda : Lambda < 0) (hc : cEps c eps ≠ 0) :
    MonotoneOn (vCurveEps c Lambda eps) (Iio 0) := by
  intro u hu w hw huw
  rw [epsilon_curve_monomial hc, epsilon_curve_monomial hc]
  apply neg_le_neg
  have hK : 0 ≤ curveCoeffEps c Lambda eps := by
    unfold curveCoeffEps
    exact mul_nonneg (Real.rpow_nonneg (by norm_num) _) (Real.rpow_nonneg (abs_nonneg _) _)
  apply mul_le_mul_of_nonneg_left _ hK
  apply Real.rpow_le_rpow (abs_nonneg _)
  · rw [abs_of_neg hu, abs_of_neg hw]
    linarith only [huw]
  · positivity

/-- Paper L2494-L2501: the whole seam N belongs to the first strip.
This is a direct source-set membership statement and requires no
independent seam-membership premise. -/
theorem source_firstStrip_seam {c Lambda eps uIn uE : ℝ}
    (hLambda : Lambda < 0) (hc : cEps c eps ≠ 0) (huE : uE < 0)
    {u : ℝ} (hu : u ∈ Icc uIn uE) :
    (u, vCurveEps c Lambda eps uE) ∈
      regionIIEps uIn uE c Lambda eps ∩ {p : ℝ × ℝ | p.2 ≤ vCurveEps c Lambda eps uE} := by
  refine ⟨?_, by change vCurveEps c Lambda eps uE ≤ vCurveEps c Lambda eps uE; exact le_rfl⟩
  exact ⟨hu.1, hu.2, epsilon_curve_monotone hLambda hc (hu.2.trans_lt huE) huE hu.2,
    (vCurveEps_neg c Lambda eps uE hLambda hc huE).le⟩

/-- The first-strip seam remains a member in every source outgoing chart
by the image definition of the chart domain (arXiv v1 L.2624,L2686). -/
theorem source_firstStrip_seam_image {c Lambda eps uIn uE : ℝ}
    (hLambda : Lambda < 0) (hc : cEps c eps ≠ 0) (huE : uE < 0)
    {u : ℝ} (hu : u ∈ Icc uIn uE) (chi : ℝ → ℝ) :
    (u, chi (vCurveEps c Lambda eps uE)) ∈
      (fun p : ℝ × ℝ => (p.1, chi p.2)) ''
        (regionIIEps uIn uE c Lambda eps ∩ {p : ℝ × ℝ | p.2 ≤ vCurveEps c Lambda eps uE}) :=
  ⟨_, source_firstStrip_seam hLambda hc huE hu, rfl⟩

/-- Paper L2565/L2686: an outgoing source diffeomorphism preserves
unique within-domain differentiation on its actual image domain. -/
theorem outgoing_image_uniqueDiff {D : Set (ℝ × ℝ)} {I J : Set ℝ}
    {chi inverse : ℝ → ℝ} (hchi : IsIncrDiffeoOn 3 chi inverse I J)
    (hD : UniqueDiffOn ℝ D) (hI : MapsTo Prod.snd D I) :
    UniqueDiffOn ℝ ((fun p : ℝ × ℝ => (p.1, chi p.2)) '' D) := by
  have hid : IsIncrDiffeoOn 3 id id (univ : Set ℝ) univ := {
    ordConnected := ordConnected_univ
    ordConnected' := ordConnected_univ
    nontrivial := Set.nontrivial_univ
    mapsTo := fun _ _ => mem_univ _
    mapsTo_inv := fun _ _ => mem_univ _
    leftInvOn := fun _ _ => rfl
    rightInvOn := fun _ _ => rfl
    contDiffOn := contDiffOn_id
    contDiffOn_inv := contDiffOn_id
    strictMonoOn := strictMono_id.strictMonoOn _ }
  have hR : IsNullReparam 3 id id chi inverse univ univ I J D
      ((fun p : ℝ × ℝ => (p.1, chi p.2)) '' D) := {
    hf := hid
    hg := hchi
    sub := fun p hp => ⟨mem_univ _, hI hp⟩
    image := rfl }
  exact hR.uniqueDiffOn_image (by norm_num) hD

/-- Paper L2565/L2686: fields pulled back from the same physical
solution have the same seam values and frozen partialU derivatives.
Both image domains, both inverse maps, and their differentiation
properties are derived from the source coordinate carriers. There is
no independent transfer, seam equality or chart-domain identity premise. -/
theorem outgoing_source_seam_transfer {D : Set (ℝ × ℝ)} {I J K : Set ℝ}
    {chi chiInverse psi psiInverse : ℝ → ℝ}
    (hchi : IsIncrDiffeoOn 3 chi chiInverse I J)
    (hpsi : IsIncrDiffeoOn 3 psi psiInverse I K)
    (hD : UniqueDiffOn ℝ D) (hI : MapsTo Prod.snd D I)
    {f : ℝ × ℝ → ℝ} {u t : ℝ} (hp : (u, t) ∈ D)
    (hf : DifferentiableWithinAt ℝ f D (u, t)) :
    f (u, chiInverse (chi t)) = f (u, psiInverse (psi t)) ∧
    partialU ((fun p : ℝ × ℝ => (p.1, chi p.2)) '' D)
      (fun p => f (p.1, chiInverse p.2)) (u, chi t) =
    partialU ((fun p : ℝ × ℝ => (p.1, psi p.2)) '' D)
      (fun p => f (p.1, psiInverse p.2)) (u, psi t) := by
  have ht : t ∈ I := hI hp
  have hEc := outgoing_image_uniqueDiff hchi hD hI
  have hEp := outgoing_image_uniqueDiff hpsi hD hI
  have hpc : (u, chi t) ∈ (fun p : ℝ × ℝ => (p.1, chi p.2)) '' D := ⟨_, hp, rfl⟩
  have hpp : (u, psi t) ∈ (fun p : ℝ × ℝ => (p.1, psi p.2)) '' D := ⟨_, hp, rfl⟩
  have hcI : MapsTo Prod.snd ((fun p : ℝ × ℝ => (p.1, chi p.2)) '' D) J := by
    rintro _ ⟨p, hp, rfl⟩
    exact hchi.mapsTo (hI hp)
  have hpI : MapsTo Prod.snd ((fun p : ℝ × ℝ => (p.1, psi p.2)) '' D) K := by
    rintro _ ⟨p, hp, rfl⟩
    exact hpsi.mapsTo (hI hp)
  have hcmap : MapsTo (fun p : ℝ × ℝ => (p.1, chiInverse p.2))
      ((fun p : ℝ × ℝ => (p.1, chi p.2)) '' D) D := by
    rintro _ ⟨p, hp, rfl⟩
    simpa only [hchi.leftInvOn (hI hp)] using hp
  have hpmap : MapsTo (fun p : ℝ × ℝ => (p.1, psiInverse p.2))
      ((fun p : ℝ × ℝ => (p.1, psi p.2)) '' D) D := by
    rintro _ ⟨p, hp, rfl⟩
    simpa only [hpsi.leftInvOn (hI hp)] using hp
  exact outgoing_seam_transfer (hEc _ hpc) (hEp _ hpp) hcI hpI hcmap hpmap
    (hchi.symm.hasDerivWithinAt (by norm_num) (hchi.mapsTo ht))
    (hpsi.symm.hasDerivWithinAt (by norm_num) (hpsi.mapsTo ht))
    (by rw [hchi.leftInvOn ht, hpsi.leftInvOn ht])
    (by simpa only [hchi.leftInvOn ht] using hf)

end CriticalCollapse.MiscBGB
