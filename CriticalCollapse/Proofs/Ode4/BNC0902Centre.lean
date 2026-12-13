module

public import CriticalCollapse.Proofs.Ode4.BNC0902Third
public import CriticalCollapse.Proofs.Ode3.BNC0902CenterJets

@[expose] public section

namespace CriticalCollapse.Ode4

open Set

/-- Source centre data, retaining only the radius gauge and lapse clauses needed here
(main-2026-12-04.tex L807-L817; BNC09 L175). No smoothness of a separate centre datum is
required: the scalar field remains merely C3. -/
def CenterRegularity (D : Set (ℝ × ℝ)) (Ω2 r : ℝ × ℝ → ℝ) : Prop :=
  ∀ s : ℝ, (s, s) ∈ D →
    r (s, s) = 0 ∧ partialV D r (s, s) = 1 / 2 ∧
    Ω2 (s, s) = 1 ∧ partialU D Ω2 (s, s) = 0 ∧ partialV D Ω2 (s, s) = 0

/-- Graph node BNC09-02 (BNC09 L175; source centre gauge L817, L831): the
Raychaudhuri equations give vanishing pure second radius jets at a centre point with
unit lapse and vanishing first lapse derivatives. -/
theorem bnc0902_radius_second_of_lapse
    {k : ℕ} {Λ : ℝ} {D : Set (ℝ × ℝ)} {Ω2 r φ : ℝ × ℝ → ℝ}
    (hsol : IsDoubleNullSolution k Λ D Ω2 r φ) (hk : 3 ≤ k)
    {c : ℝ × ℝ} (hc : c ∈ D) (hr0 : r c = 0)
    (hΩ : Ω2 c = 1) (hΩu : partialU D Ω2 c = 0) (hΩv : partialV D Ω2 c = 0) :
    partialU D (partialU D r) c = 0 ∧ partialV D (partialV D r) c = 0 := by
  obtain ⟨_, hD, hΩc, hr, _, _, heqs⟩ := hsol
  have hr2 : ContDiffOn ℝ 2 r D := hr.of_le (by exact_mod_cast (show 2 ≤ k + 1 by omega))
  have hΩ1 : ContDiffOn ℝ 1 Ω2 D := hΩc.of_le (by exact_mod_cast (show 1 ≤ k by omega))
  have dΩ := hΩ1.differentiableOn (by norm_num) c hc
  have hinv := (hasFDerivAt_inv (by rw [hΩ]; norm_num : Ω2 c ≠ 0)).comp_hasFDerivWithinAt
    c dΩ.hasFDerivWithinAt
  simp only [Function.comp_def] at hinv
  have huInv : partialU D (fun q => (Ω2 q)⁻¹) c = 0 := by
    rw [DoubleNull.partialU_eq_of_hasFDerivWithinAt hinv (hD c hc)]
    have hu : fderivWithin ℝ Ω2 D c (1, 0) = 0 := hΩu
    simp [ContinuousLinearMap.comp_apply, hu]
  have hvInv : partialV D (fun q => (Ω2 q)⁻¹) c = 0 := by
    rw [DoubleNull.partialV_eq_of_hasFDerivWithinAt hinv (hD c hc)]
    have hv : fderivWithin ℝ Ω2 D c (0, 1) = 0 := hΩv
    simp [ContinuousLinearMap.comp_apply, hv]
  have hRayU := (heqs c hc).2.2.2.1
  have hRayV := (heqs c hc).2.2.2.2
  rw [DoubleNull.partialU_mul (hD c hc) hinv.differentiableWithinAt
    (DoubleNull.differentiableWithinAt_partialU hr2 hD hc), huInv, hΩ, hr0] at hRayU
  rw [DoubleNull.partialV_mul (hD c hc) hinv.differentiableWithinAt
    (DoubleNull.differentiableWithinAt_partialV hr2 hD hc), hvInv, hΩ, hr0] at hRayV
  constructor
  · simpa using hRayU
  · simpa using hRayV

/-- Graph node BNC09-02 (BNC09 L175; centre normalization at arXiv v1 L.866-876):
all pure radius jets needed for the regular-centre corollary follow from source centre
data. Unique differentiability of the diagonal parameter set expresses the classical
one-sided centre trace at its endpoints. -/
theorem bnc0902_regularCentre_radius
    {k : ℕ} {Λ t : ℝ} {D : Set (ℝ × ℝ)} {Ω2 r φ : ℝ × ℝ → ℝ}
    (hsol : IsDoubleNullSolution k Λ D Ω2 r φ) (hk : 3 ≤ k)
    (hcentre : CenterRegularity D Ω2 r)
    (hc : (t, t) ∈ D) (hci : (t, t) ∈ closure (interior D))
    (hdiag : UniqueDiffWithinAt ℝ {s : ℝ | (s, s) ∈ D} t) :
    -partialU D r (t, t) = 1 / 2 ∧
    partialU D (partialU D r) (t, t) = 0 ∧
    partialV D (partialV D r) (t, t) = 0 ∧
    partialU D (partialU D (partialU D r)) (t, t) = Λ / 4 ∧
    partialV D (partialV D (partialV D r)) (t, t) = -(Λ / 4) := by
  have hD := hsol.2.1
  have hr3 : ContDiffOn ℝ 3 r D := hsol.2.2.2.1.of_le
    (by exact_mod_cast (show 3 ≤ k + 1 by omega))
  have dr := hr3.differentiableOn (by norm_num) (t, t) hc
  have hzero : ∀ s : ℝ, (s, s) ∈ D → r (s, s) = 0 := fun s hs => (hcentre s hs).1
  have hruv := Ode3.partialU_add_partialV_eq_zero_of_const_on_diagonal dr hzero
    hdiag (hD (t, t) hc) hc
  rcases hcentre t hc with ⟨hr0, hrv, hΩ, hΩu, hΩv⟩
  have hru : -partialU D r (t, t) = 1 / 2 := by linarith
  have hsecond : ∀ s : ℝ, (s, s) ∈ D →
      partialU D (partialU D r) (s, s) = 0 ∧ partialV D (partialV D r) (s, s) = 0 := by
    intro s hs
    rcases hcentre s hs with ⟨hr0, _, hΩ, hΩu, hΩv⟩
    exact bnc0902_radius_second_of_lapse hsol hk hs hr0 hΩ hΩu hΩv
  have hU2 : ContDiffOn ℝ 1 (partialU D (partialU D r)) D :=
    DoubleNull.contDiffOn_partialU (n := 1) (DoubleNull.contDiffOn_partialU (n := 2) hr3 hD) hD
  have hV2 : ContDiffOn ℝ 1 (partialV D (partialV D r)) D :=
    DoubleNull.contDiffOn_partialV (n := 1) (DoubleNull.contDiffOn_partialV (n := 2) hr3 hD) hD
  have htanU := Ode3.partialU_add_partialV_eq_zero_of_const_on_diagonal
    (hU2.differentiableOn (by norm_num) (t, t) hc) (fun s hs => (hsecond s hs).1)
    hdiag (hD (t, t) hc) hc
  have htanV := Ode3.partialU_add_partialV_eq_zero_of_const_on_diagonal
    (hV2.differentiableOn (by norm_num) (t, t) hc) (fun s hs => (hsecond s hs).2)
    hdiag (hD (t, t) hc) hc
  have hradU := (bnc0902_radius_mixed hsol hk hc hr0 (1, 0)).2
  have hradV := (bnc0902_radius_mixed hsol hk hc hr0 (0, 1)).2
  have hswapU : partialV D (partialU D (partialU D r)) (t, t) =
      partialU D (partialU D (partialV D r)) (t, t) := by
    calc
      _ = partialU D (partialV D (partialU D r)) (t, t) :=
        jetPartial_comm (contDiffOn_jetPartial (n := 2) hr3 hD (1, 0)) hD hc hci (0, 1) (1, 0)
      _ = _ := jetPartial_comm_inner hr3 hD hc hci (1, 0) (0, 1) (1, 0)
  have hswapV : partialV D (partialU D (partialV D r)) (t, t) =
      partialU D (partialV D (partialV D r)) (t, t) :=
    jetPartial_comm (contDiffOn_jetPartial (n := 2) hr3 hD (0, 1)) hD hc hci (0, 1) (1, 0)
  change partialU D (partialU D (partialV D r)) (t, t) =
    Λ * Ω2 (t, t) * partialU D r (t, t) / 2 at hradU
  change partialV D (partialU D (partialV D r)) (t, t) =
    Λ * Ω2 (t, t) * partialV D r (t, t) / 2 at hradV
  rw [hswapU] at htanU
  rw [hswapV, hΩ, hrv] at hradV
  rw [hΩ] at hradU
  refine ⟨hru, (hsecond t hc).1, (hsecond t hc).2, ?_, ?_⟩
  · linear_combination htanU - hradU + (Λ / 2) * hru
  · linear_combination htanV - hradV

/-- Graph node BNC09-02 (BNC09 L175): the regular-centre specialization,
p03=p30 and p21=p12=p30/5, derived from C3 solution regularity and source centre
data, with no assumed radius jet identities. -/
theorem bnc0902_regularCentre
    {k : ℕ} {Λ t : ℝ} {D : Set (ℝ × ℝ)} {Ω2 r φ : ℝ × ℝ → ℝ}
    (hsol : IsDoubleNullSolution k Λ D Ω2 r φ) (hk : 3 ≤ k)
    (hcentre : CenterRegularity D Ω2 r)
    (hc : (t, t) ∈ D) (hci : (t, t) ∈ closure (interior D))
    (hdiag : UniqueDiffWithinAt ℝ {s : ℝ | (s, s) ∈ D} t) :
    partialV D (partialV D (partialV D φ)) (t, t) =
      partialU D (partialU D (partialU D φ)) (t, t) ∧
    partialU D (partialU D (partialV D φ)) (t, t) =
      partialU D (partialU D (partialU D φ)) (t, t) / 5 ∧
    partialU D (partialV D (partialV D φ)) (t, t) =
      partialU D (partialU D (partialU D φ)) (t, t) / 5 := by
  rcases bnc0902_regularCentre_radius hsol hk hcentre hc hci hdiag with
    ⟨hru, hr20, hr02, hr30, hr03⟩
  rcases hcentre t hc with ⟨hr0, hrv, hΩ, _, _⟩
  have hA : (1 / 2 : ℝ) ≠ 0 := by norm_num
  have hJ1 := (Ode.bnc0902_J1_J2 hsol hk hc hci hA hr0 hru hrv).1
  rcases bnc0902_orderThree hsol hk hc hci hA hr0 hru hrv with ⟨h3a, h3b, _, h3⟩
  apply Ode.bnc0902_regular_centre_algebra hA hr20 hr02 (Ω0 := Ω2 (t, t))
    (by rw [hΩ, hr30]; ring) (by rw [hΩ, hr03]; ring) hJ1 h3a h3b h3

/-- The unfrozen regular-centre-point carrier for BNC09 L175. The normalized radius
and lapse traces are the paper's L807-L817; the centre is a nondegenerate interval in
its diagonal parameter, with one-sided endpoints allowed. This excludes an
isolated zero of r from the phrase "regular centre point". -/
structure RegularCentrePoint (D : Set (ℝ × ℝ)) (Ω2 r : ℝ × ℝ → ℝ) (t : ℝ) : Prop where
  data : CenterRegularity D Ω2 r
  segment : ∃ a b : ℝ, a < b ∧ t ∈ Icc a b ∧ ∀ s ∈ Icc a b, (s, s) ∈ D

/-- Graph node BNC09-02 (BNC09 L175): the source regular-centre
corollary with its nondegenerate centre segment explicitly represented. The diagonal
unique-derivative condition in the more general lemma is discharged by the segment. -/
theorem bnc0902_regularCentrePoint
    {k : ℕ} {Λ t : ℝ} {D : Set (ℝ × ℝ)} {Ω2 r φ : ℝ × ℝ → ℝ}
    (hsol : IsDoubleNullSolution k Λ D Ω2 r φ) (hk : 3 ≤ k)
    (hregular : RegularCentrePoint D Ω2 r t)
    (hci : (t, t) ∈ closure (interior D)) :
    partialV D (partialV D (partialV D φ)) (t, t) =
      partialU D (partialU D (partialU D φ)) (t, t) ∧
    partialU D (partialU D (partialV D φ)) (t, t) =
      partialU D (partialU D (partialU D φ)) (t, t) / 5 ∧
    partialU D (partialV D (partialV D φ)) (t, t) =
      partialU D (partialU D (partialU D φ)) (t, t) / 5 := by
  rcases hregular.segment with ⟨a, b, hab, ht, hseg⟩
  have huniq : UniqueDiffOn ℝ (Icc a b) := uniqueDiffOn_convex (convex_Icc a b)
    (by rw [interior_Icc]; exact nonempty_Ioo.mpr hab)
  exact bnc0902_regularCentre hsol hk hregular.data (hseg t ht) hci
    ((huniq t ht).mono hseg)

end CriticalCollapse.Ode4
