module

public import CriticalCollapse.Proofs.Ode3.BNC0902CenterJets
public import CriticalCollapse.Proofs.GT03.Triangle
public import CriticalCollapse.Proofs.GT03.ConstraintPropagation
public import CriticalCollapse.Proofs.DoubleNull.GT02

@[expose] public section

namespace CriticalCollapse.BPIds2

open Set Filter Topology

/-- GT-04, (one-sided s0 reading): every
centre point is an endpoint of a nondegenerate diagonal segment contained in D. -/
def HasCentreSegments (D : Set (ℝ × ℝ)) : Prop :=
  ∀ t : ℝ, (t, t) ∈ D → ∃ ε > 0,
    (∀ s ∈ Icc (0 : ℝ) ε, (t + s, t + s) ∈ D) ∨
    (∀ s ∈ Icc (0 : ℝ) ε, (t - s, t - s) ∈ D)

/-- Graph node GT-04: one-sided centre segments give unique
within-trace derivatives, including at segment endpoints. -/
theorem gt04_uniqueDiff_centreTrace {D : Set (ℝ × ℝ)} (hseg : HasCentreSegments D)
    {t : ℝ} (hp : (t, t) ∈ D) :
    UniqueDiffWithinAt ℝ {s : ℝ | (s, s) ∈ D} t := by
  obtain ⟨ε, hε, hforward | hback⟩ := hseg t hp
  · apply (uniqueDiffOn_Icc (show t < t + ε by linarith) t ⟨le_rfl, by linarith⟩).mono
    intro s hs
    have hm := hforward (s - t) ⟨by linarith [hs.1], by linarith [hs.2]⟩
    simpa using hm
  · apply (uniqueDiffOn_Icc (show t - ε < t by linarith) t ⟨by linarith, le_rfl⟩).mono
    intro s hs
    have hm := hback (t - s) ⟨by linarith [hs.2], by linarith [hs.1]⟩
    simpa using hm

/-- Graph node GT-04(a): nonnegative radius on the
side u≤v forces the outgoing centre derivative to be nonnegative. This uses
real tangent-cone limits with the same scalar in both factors, so the scalar's
sign cancels in their product. -/
theorem gt04_outgoing_nonneg {D : Set (ℝ × ℝ)} {r : ℝ × ℝ → ℝ}
    {t : ℝ} (hD : UniqueDiffWithinAt ℝ D (t, t))
    (hr : DifferentiableWithinAt ℝ r D (t, t))
    (hside : D ⊆ {q | q.1 ≤ q.2}) (hnonneg : ∀ q ∈ D, 0 ≤ r q)
    (hzero : r (t, t) = 0) (htan : partialU D r (t, t) + partialV D r (t, t) = 0) :
    0 ≤ partialV D r (t, t) := by
  let L : (ℝ × ℝ) →L[ℝ] ℝ :=
    ContinuousLinearMap.snd ℝ ℝ ℝ - ContinuousLinearMap.fst ℝ ℝ ℝ
  have hex : ∃ w ∈ tangentConeAt ℝ D (t, t), L w ≠ 0 := by
    by_contra! h
    have he : L = 0 := ContinuousLinearMap.ext_on hD.dense_tangentConeAt (by
      intro w hw
      simpa using h w hw)
    have hz := congrArg (fun f : (ℝ × ℝ) →L[ℝ] ℝ => f (0, 1)) he
    norm_num [L] at hz
  obtain ⟨w, hw, hLw⟩ := hex
  obtain ⟨ι, l, hl, c, d, hd, hmem, hcd⟩ := exists_fun_of_mem_tangentConeAt hw
  have hrlim := hr.hasFDerivWithinAt.lim hd hmem hcd
  have hLlim := L.hasFDerivAt.hasFDerivWithinAt.lim hd hmem hcd
  have hprod : 0 ≤ (fderivWithin ℝ r D (t, t) w) * L w := by
    apply ge_of_tendsto (hrlim.mul hLlim)
    filter_upwards [hmem] with i hi
    have hr0 : 0 ≤ r ((t, t) + d i) - r (t, t) := by
      rw [hzero, sub_zero]
      exact hnonneg _ hi
    have hδ0 : 0 ≤ L ((t, t) + d i) - L (t, t) := by
      have hs := hside hi
      change 0 ≤ ((t, t) + d i).2 - ((t, t) + d i).1 - (t - t)
      change ((t, t) + d i).1 ≤ ((t, t) + d i).2 at hs
      linarith
    simp only [smul_eq_mul]
    nlinarith [mul_nonneg (sq_nonneg (c i)) (mul_nonneg hr0 hδ0)]
  have hrw : fderivWithin ℝ r D (t, t) w = partialV D r (t, t) * L w := by
    rw [CentreExt.clm_apply_pair]
    change w.1 * partialU D r (t, t) + w.2 * partialV D r (t, t) = _
    change w.1 * partialU D r (t, t) + w.2 * partialV D r (t, t) =
      partialV D r (t, t) * (w.2 - w.1)
    rw [show partialU D r (t, t) = -partialV D r (t, t) by linarith]
    ring
  rw [hrw] at hprod
  have hs : 0 < (L w) ^ 2 := sq_pos_of_ne_zero hLw
  nlinarith


/-- Minimal unfrozen carrier for GT-04, exactly
with 's s0 typing. It contains the two source wave equations, no wave-lapse
or Ray equations, and no development geometry or initial data. -/
structure RegularCentre (Λ : ℝ) (D : Set (ℝ × ℝ)) (Ω2 r φ : ℝ × ℝ → ℝ) : Prop where
  uniqueDiff : UniqueDiffOn ℝ D
  radiusRegular : ContDiffOn ℝ 2 r D
  lapseRegular : ContDiffOn ℝ 1 Ω2 D
  scalarRegular : ContDiffOn ℝ 1 φ D
  lapsePositive : ∀ p ∈ D, 0 < Ω2 p
  side : D ⊆ {q | q.1 ≤ q.2}
  radiusNonneg : ∀ p ∈ D, 0 ≤ r p
  segments : HasCentreSegments D
  radiusZero : ∀ t : ℝ, (t, t) ∈ D → r (t, t) = 0
  massZero : ∀ t : ℝ, (t, t) ∈ D → hawkingMass Λ D Ω2 r (t, t) = 0
  waveScalar : ∀ p ∈ D,
    2 * r p * partialU D (partialV D φ) p =
      -(partialU D r p * partialV D φ p) - partialV D r p * partialU D φ p
  waveRadius : ∀ p ∈ D,
    2 * partialU D (partialV D r) p = Λ * Ω2 p * r p

/-- Graph node GT-04(a): the complete
first-order centre radius and lapse identities, with a chosen as ∂ᵥr. -/
theorem gt04_centre_firstOrder {Λ : ℝ} {D : Set (ℝ × ℝ)} {Ω2 r φ : ℝ × ℝ → ℝ}
    (h : RegularCentre Λ D Ω2 r φ) {t : ℝ} (hp : (t, t) ∈ D) :
    partialU D r (t, t) = -partialV D r (t, t) ∧
    0 < partialV D r (t, t) ∧
    Ω2 (t, t) = 4 * partialV D r (t, t) ^ 2 ∧
    partialV D r (t, t) - partialU D r (t, t) = 2 * partialV D r (t, t) ∧
    0 < partialV D r (t, t) - partialU D r (t, t) := by
  have hd := h.radiusRegular.differentiableOn (by norm_num) (t, t) hp
  have htan := Ode3.partialU_add_partialV_eq_zero_of_const_on_diagonal hd
    h.radiusZero (gt04_uniqueDiff_centreTrace h.segments hp) (h.uniqueDiff _ hp) hp
  have hmass := h.massZero t hp
  have hΩ := h.lapsePositive (t, t) hp
  have halg : Ω2 (t, t) = 4 * partialV D r (t, t) ^ 2 := by
    unfold hawkingMass at hmass
    rw [h.radiusZero t hp] at hmass
    have hneg : partialU D r (t, t) = -partialV D r (t, t) := by linarith
    rw [hneg] at hmass
    field_simp [ne_of_gt hΩ] at hmass
    nlinarith
  have hnonneg := gt04_outgoing_nonneg (h.uniqueDiff _ hp) hd h.side h.radiusNonneg
    (h.radiusZero t hp) htan
  have hv : 0 < partialV D r (t, t) := by nlinarith
  exact ⟨by linarith, hv, halg, by linarith, by linarith⟩

/-- Graph node GT-04(c): the scalar has
vanishing radial first derivative at the centre, without a closure-interior premise. -/
theorem gt04_centre_scalarParity {Λ : ℝ} {D : Set (ℝ × ℝ)} {Ω2 r φ : ℝ × ℝ → ℝ}
    (h : RegularCentre Λ D Ω2 r φ) {t : ℝ} (hp : (t, t) ∈ D) :
    partialU D φ (t, t) = partialV D φ (t, t) := by
  have ha := gt04_centre_firstOrder h hp
  have hw := h.waveScalar (t, t) hp
  rw [h.radiusZero t hp, ha.1] at hw
  have hv := ha.2.1
  nlinarith

/-- Graph node GT-04(b): the mixed
radius jet vanishes and the pure radius jets are opposite. -/
theorem gt04_centre_secondOrder {Λ : ℝ} {D : Set (ℝ × ℝ)} {Ω2 r φ : ℝ × ℝ → ℝ}
    (h : RegularCentre Λ D Ω2 r φ) {t : ℝ} (hp : (t, t) ∈ D)
    (hpi : (t, t) ∈ closure (interior D)) :
    partialU D (partialV D r) (t, t) = 0 ∧
    partialU D (partialU D r) (t, t) = -partialV D (partialV D r) (t, t) := by
  have huv : partialU D (partialV D r) (t, t) = 0 := by
    have hw := h.waveRadius (t, t) hp
    rw [h.radiusZero t hp] at hw
    linarith
  have hcomm := DoubleNull.partialU_partialV_comm h.radiusRegular h.uniqueDiff hp hpi
  have hdu := DoubleNull.differentiableWithinAt_partialU h.radiusRegular h.uniqueDiff hp
  have hdv := DoubleNull.differentiableWithinAt_partialV h.radiusRegular h.uniqueDiff hp
  have ht := Ode3.partialU_add_partialV_eq_zero_of_const_on_diagonal (c := 0) (hdu.add hdv)
    (fun s hs => by
      change partialU D r (s, s) + partialV D r (s, s) = 0
      have ha := (gt04_centre_firstOrder h hs).1
      linarith)
    (gt04_uniqueDiff_centreTrace h.segments hp) (h.uniqueDiff _ hp) hp
  change partialU D (fun q => partialU D r q + partialV D r q) (t, t) +
    partialV D (fun q => partialU D r q + partialV D r q) (t, t) = 0 at ht
  rw [DoubleNull.partialU_add (h.uniqueDiff _ hp) hdu hdv,
    DoubleNull.partialV_add (h.uniqueDiff _ hp) hdu hdv, ← hcomm, huv] at ht
  exact ⟨huv, by linarith⟩

/-- Graph node GT-04(b): a(t)=∂ᵥr(t,t)
has one-sided trace derivative a′=∂ᵥ²r, including at endpoints. -/
theorem gt04_centre_aDerivative {Λ : ℝ} {D : Set (ℝ × ℝ)} {Ω2 r φ : ℝ × ℝ → ℝ}
    (h : RegularCentre Λ D Ω2 r φ) {t : ℝ} (hp : (t, t) ∈ D) :
    HasDerivWithinAt (fun s : ℝ => partialV D r (s, s))
      (partialV D (partialV D r) (t, t)) {s : ℝ | (s, s) ∈ D} t := by
  have hd := DoubleNull.differentiableWithinAt_partialV h.radiusRegular h.uniqueDiff hp
  have hg : HasDerivWithinAt (fun s : ℝ => ((s, s) : ℝ × ℝ)) (1, 1)
      {s : ℝ | (s, s) ∈ D} t :=
    ((hasDerivAt_id t).prodMk (hasDerivAt_id t)).hasDerivWithinAt
  have hc := hd.hasFDerivWithinAt.comp_hasDerivWithinAt (f := fun s : ℝ => (s, s)) t hg (fun s hs => hs)
  have huv : partialU D (partialV D r) (t, t) = 0 := by
    have hw := h.waveRadius (t, t) hp
    rw [h.radiusZero t hp] at hw
    linarith
  have he : fderivWithin ℝ (partialV D r) D (t, t) (1, 1) =
      partialV D (partialV D r) (t, t) := by
    rw [CentreExt.clm_apply_pair]
    change 1 * partialU D (partialV D r) (t, t) +
      1 * partialV D (partialV D r) (t, t) = _
    rw [huv]
    ring
  rwa [he] at hc


/-- Graph node GT-04(d): both centre
constraint relations. The argument actually uses only C² radius regularity. -/
theorem gt04_centre_constraints {Λ : ℝ} {D : Set (ℝ × ℝ)} {Ω2 r φ : ℝ × ℝ → ℝ}
    (h : RegularCentre Λ D Ω2 r φ) {t : ℝ} (hp : (t, t) ∈ D)
    (hpi : (t, t) ∈ closure (interior D)) :
    GT03.constraintU D Ω2 r φ (t, t) = GT03.constraintV D Ω2 r φ (t, t) ∧
    GT03.constraintU D Ω2 r φ (t, t) + GT03.constraintV D Ω2 r φ (t, t) =
      -partialV D r (t, t) *
        (partialV D (fun q => Real.log (Ω2 q)) (t, t) -
          partialU D (fun q => Real.log (Ω2 q)) (t, t)) := by
  have ha := gt04_centre_firstOrder h hp
  have hb := gt04_centre_secondOrder h hp hpi
  have hD := h.uniqueDiff (t, t) hp
  have hΩd := h.lapseRegular.differentiableOn (by norm_num) (t, t) hp
  have hvd := DoubleNull.differentiableWithinAt_partialV h.radiusRegular h.uniqueDiff hp
  have hsq : DifferentiableWithinAt ℝ (fun q => partialV D r q ^ 2) D (t, t) := hvd.pow 2
  have hF : DifferentiableWithinAt ℝ
      (fun q => Ω2 q - 4 * partialV D r q ^ 2) D (t, t) :=
    hΩd.sub (hsq.const_mul 4)
  have ht := Ode3.partialU_add_partialV_eq_zero_of_const_on_diagonal (c := 0) hF
    (fun s hs => by have he := (gt04_centre_firstOrder h hs).2.2.1; linarith)
    (gt04_uniqueDiff_centreTrace h.segments hp) hD hp
  have hU4 : partialU D (fun q => 4 * partialV D r q ^ 2) (t, t) =
      8 * partialV D r (t, t) * partialU D (partialV D r) (t, t) := by
    rw [DoubleNull.partialU_mul hD (differentiableWithinAt_const (c := (4 : ℝ))) hsq,
      DoubleNull.partialU_sq hD hvd]
    simp [partialU]
    ring
  have hV4 : partialV D (fun q => 4 * partialV D r q ^ 2) (t, t) =
      8 * partialV D r (t, t) * partialV D (partialV D r) (t, t) := by
    rw [DoubleNull.partialV_mul hD (differentiableWithinAt_const (c := (4 : ℝ))) hsq,
      DoubleNull.partialV_sq hD hvd]
    simp [partialV]
    ring
  rw [DoubleNull.partialU_sub hD hΩd (hsq.const_mul 4),
    DoubleNull.partialV_sub hD hΩd (hsq.const_mul 4), hU4, hV4, hb.1] at ht
  have hlogU := GT03.partialU_log hD hΩd (ne_of_gt (h.lapsePositive _ hp))
  have hlogV := GT03.partialV_log hD hΩd (ne_of_gt (h.lapsePositive _ hp))
  have htlog : partialU D (fun q => Real.log (Ω2 q)) (t, t) +
      partialV D (fun q => Real.log (Ω2 q)) (t, t) =
      2 * partialV D (partialV D r) (t, t) / partialV D r (t, t) := by
    rw [hlogU, hlogV, ha.2.2.1]
    field_simp [ne_of_gt ha.2.1]
    nlinarith [ht]
  unfold GT03.constraintU GT03.constraintV
  rw [h.radiusZero t hp, ha.1, hb.2]
  simp only [zero_mul, add_zero]
  constructor
  · have he := (eq_div_iff (ne_of_gt ha.2.1)).mp htlog
    nlinarith [he]
  · ring


/-- Graph node GT-04(e): the inverse-lapse
chain rule in both null directions, used to translate the frozen Ray equations. -/
private theorem gt04_inverse_partials {D : Set (ℝ × ℝ)} {f : ℝ × ℝ → ℝ}
    {p : ℝ × ℝ} (hD : UniqueDiffWithinAt ℝ D p)
    (hf : DifferentiableWithinAt ℝ f D p) (hne : f p ≠ 0) :
    partialU D (fun q => (f q)⁻¹) p = -(f p)⁻¹ ^ 2 * partialU D f p ∧
    partialV D (fun q => (f q)⁻¹) p = -(f p)⁻¹ ^ 2 * partialV D f p := by
  have hc := (hasFDerivAt_inv' hne).comp_hasFDerivWithinAt p hf.hasFDerivWithinAt
  have he := hc.fderivWithin hD
  constructor
  · have hu := congrArg (fun L : (ℝ × ℝ) →L[ℝ] ℝ => L (1, 0)) he
    simpa [partialU, Function.comp_def, pow_two, mul_comm, mul_left_comm, mul_assoc] using hu
  · have hv := congrArg (fun L : (ℝ × ℝ) →L[ℝ] ℝ => L (0, 1)) he
    simpa [partialV, Function.comp_def, pow_two, mul_comm, mul_left_comm, mul_assoc] using hv

/-- Graph node GT-04(e): the two frozen Ray
clauses imply vanishing constraint expressions, under only C² radius and C¹ lapse. -/
theorem gt04_constraints_of_ray {D : Set (ℝ × ℝ)} {Ω2 r φ : ℝ × ℝ → ℝ}
    (hD : UniqueDiffOn ℝ D) (hr : ContDiffOn ℝ 2 r D) (hΩ : ContDiffOn ℝ 1 Ω2 D)
    {p : ℝ × ℝ} (hp : p ∈ D) (hpos : 0 < Ω2 p)
    (hRayU : partialU D (fun q => (Ω2 q)⁻¹ * partialU D r q) p =
      -((Ω2 p)⁻¹ * r p * partialU D φ p ^ 2))
    (hRayV : partialV D (fun q => (Ω2 q)⁻¹ * partialV D r q) p =
      -((Ω2 p)⁻¹ * r p * partialV D φ p ^ 2)) :
    GT03.constraintU D Ω2 r φ p = 0 ∧ GT03.constraintV D Ω2 r φ p = 0 := by
  have hdΩ := hΩ.differentiableOn (by norm_num) p hp
  have hne := ne_of_gt hpos
  have hdi : DifferentiableWithinAt ℝ (fun q => (Ω2 q)⁻¹) D p := hdΩ.inv hne
  have hdu := DoubleNull.differentiableWithinAt_partialU hr hD hp
  have hdv := DoubleNull.differentiableWithinAt_partialV hr hD hp
  have hi := gt04_inverse_partials (hD p hp) hdΩ hne
  rw [DoubleNull.partialU_mul (hD p hp) hdi hdu, hi.1] at hRayU
  rw [DoubleNull.partialV_mul (hD p hp) hdi hdv, hi.2] at hRayV
  unfold GT03.constraintU GT03.constraintV
  rw [GT03.partialU_log (hD p hp) hdΩ hne, GT03.partialV_log (hD p hp) hdΩ hne]
  field_simp [hne] at hRayU hRayV ⊢
  constructor <;> nlinarith

/-- Graph node GT-04(e): with both Ray equations,
the radial lapse derivative and the second radial radius derivative vanish. -/
theorem gt04_centre_rayParity {Λ : ℝ} {D : Set (ℝ × ℝ)} {Ω2 r φ : ℝ × ℝ → ℝ}
    (h : RegularCentre Λ D Ω2 r φ) {t : ℝ} (hp : (t, t) ∈ D)
    (hpi : (t, t) ∈ closure (interior D))
    (hRayU : partialU D (fun q => (Ω2 q)⁻¹ * partialU D r q) (t, t) =
      -((Ω2 (t, t))⁻¹ * r (t, t) * partialU D φ (t, t) ^ 2))
    (hRayV : partialV D (fun q => (Ω2 q)⁻¹ * partialV D r q) (t, t) =
      -((Ω2 (t, t))⁻¹ * r (t, t) * partialV D φ (t, t) ^ 2)) :
    DoubleNull.partialRho D (fun q => Real.log (Ω2 q)) (t, t) = 0 ∧
    DoubleNull.partialRho D (DoubleNull.partialRho D r) (t, t) = 0 := by
  have hE := gt04_constraints_of_ray h.uniqueDiff h.radiusRegular h.lapseRegular hp
    (h.lapsePositive _ hp) hRayU hRayV
  have hc := (gt04_centre_constraints h hp hpi).2
  have ha := (gt04_centre_firstOrder h hp).2.1
  have hb := gt04_centre_secondOrder h hp hpi
  have hcomm := DoubleNull.partialU_partialV_comm h.radiusRegular h.uniqueDiff hp hpi
  constructor
  · change partialV D (fun q => Real.log (Ω2 q)) (t, t) -
      partialU D (fun q => Real.log (Ω2 q)) (t, t) = 0
    rw [hE.1, hE.2] at hc
    nlinarith [hc]
  · have hu := DoubleNull.differentiableWithinAt_partialU h.radiusRegular h.uniqueDiff hp
    have hv := DoubleNull.differentiableWithinAt_partialV h.radiusRegular h.uniqueDiff hp
    rw [DoubleNull.partialRho, DoubleNull.partialRho_def,
      DoubleNull.partialV_sub (h.uniqueDiff _ hp) hv hu,
      DoubleNull.partialU_sub (h.uniqueDiff _ hp) hv hu,
      ← hcomm, hb.1, hb.2]
    ring


/-- Graph node GT-04(e): the incoming/outgoing
mass calculation from GT-01 under precisely the radius wave and Ray inputs it
uses, without adding the wave-lapse equation or higher scalar regularity. -/
private theorem gt04_mass_du_from_radiusRay {Λ : ℝ} {D : Set (ℝ × ℝ)}
    {Ω2 r φ : ℝ × ℝ → ℝ} (hD : UniqueDiffOn ℝ D)
    (hr2 : ContDiffOn ℝ 2 r D) (hΩ1 : ContDiffOn ℝ 1 Ω2 D)
    (hpos : ∀ q ∈ D, 0 < Ω2 q) {p : ℝ × ℝ} (hp : p ∈ D)
    (hwaveR : 2 * partialU D (partialV D r) p = Λ * Ω2 p * r p)
    (hrayU : partialU D (fun q => (Ω2 q)⁻¹ * partialU D r q) p =
      -((Ω2 p)⁻¹ * r p * partialU D φ p ^ 2)) :
    partialU D (fun q => hawkingMass Λ D Ω2 r q) p =
      -4 * (Ω2 p)⁻¹ * partialV D r p * r p * partialU D φ p ^ 2 := by
  have hΩinv : ContDiffOn ℝ 1 (fun q => (Ω2 q)⁻¹) D :=
    (hΩ1.inv (fun q hq => (hpos q hq).ne')).of_le (by norm_num)
  have huR : DifferentiableWithinAt ℝ (partialU D r) D p :=
    DoubleNull.differentiableWithinAt_partialU hr2 hD hp
  have hvR : DifferentiableWithinAt ℝ (partialV D r) D p :=
    DoubleNull.differentiableWithinAt_partialV hr2 hD hp
  have hinv : DifferentiableWithinAt ℝ (fun q => (Ω2 q)⁻¹) D p :=
    (hΩinv.differentiableOn (by norm_num)) p hp
  have hprod : DifferentiableWithinAt ℝ
      (fun q => (Ω2 q)⁻¹ * partialU D r q) D p := hinv.mul huR
  have hF : DifferentiableWithinAt ℝ
      (fun q => (Ω2 q)⁻¹ * partialU D r q * partialV D r q) D p := hprod.mul hvR
  have hrDiff : DifferentiableWithinAt ℝ r D p :=
    (hr2.differentiableOn (by norm_num)) p hp
  have hrSq : DifferentiableWithinAt ℝ (fun q => r q ^ 2) D p := hrDiff.pow 2
  have hFderiv := DoubleNull.partialU_mul (hD p hp) hprod hvR
  have hrSqDeriv := DoubleNull.partialU_sq (hD p hp) hrDiff
  have hconstF := DoubleNull.partialU_mul (hD p hp)
    (differentiableWithinAt_const (c := (4 : ℝ))) hF
  have hconstR := DoubleNull.partialU_mul (hD p hp)
    (differentiableWithinAt_const (c := (-Λ : ℝ))) hrSq
  have hconst1 : partialU D (fun _ : ℝ × ℝ => (1 : ℝ)) p = 0 := by
    simp [partialU]
  have hconst4 : partialU D (fun _ : ℝ × ℝ => (4 : ℝ)) p = 0 := by
    simp [partialU]
  have hconstΛ : partialU D (fun _ : ℝ × ℝ => -Λ) p = 0 := by
    simp [partialU]
  have hmassForm : (fun q => hawkingMass Λ D Ω2 r q) =
      (fun q => 4 * ((Ω2 q)⁻¹ * partialU D r q * partialV D r q) +
        (-Λ) * r q ^ 2 + 1) := by
    funext q
    simp [hawkingMass]
    ring
  have hAB : DifferentiableWithinAt ℝ
      (fun q => 4 * ((Ω2 q)⁻¹ * partialU D r q * partialV D r q) +
        (-Λ) * r q ^ 2) D p :=
    (DifferentiableWithinAt.const_mul hF (4 : ℝ)).add
      (DifferentiableWithinAt.const_mul hrSq (-Λ : ℝ))
  have hone : DifferentiableWithinAt ℝ (fun _ : ℝ × ℝ => (1 : ℝ)) D p :=
    differentiableWithinAt_const (c := (1 : ℝ))
  rw [hmassForm, DoubleNull.partialU_add (hD p hp) hAB hone,
    DoubleNull.partialU_add (hD p hp)
      (DifferentiableWithinAt.const_mul hF (4 : ℝ))
      (DifferentiableWithinAt.const_mul hrSq (-Λ : ℝ)),
    hconstF, hconstR, hconst1, hFderiv, hrSqDeriv]
  simp only [add_zero]
  have hwaveR' : partialU D (partialV D r) p = Λ * Ω2 p * r p / 2 := by
    linarith
  rw [hrayU, hwaveR']
  rw [hconst4, hconstΛ]
  field_simp [ne_of_gt (hpos p hp)]
  ring


/-- Graph node GT-04(e): the incoming/outgoing
mass calculation from GT-01 under precisely the radius wave and Ray inputs it
uses, without adding the wave-lapse equation or higher scalar regularity. -/
private theorem gt04_mass_dv_from_radiusRay {Λ : ℝ} {D : Set (ℝ × ℝ)}
    {Ω2 r φ : ℝ × ℝ → ℝ} (hD : UniqueDiffOn ℝ D)
    (hr2 : ContDiffOn ℝ 2 r D) (hΩ1 : ContDiffOn ℝ 1 Ω2 D)
    (hpos : ∀ q ∈ D, 0 < Ω2 q) {p : ℝ × ℝ} (hp : p ∈ D)
    (hpi : p ∈ closure (interior D))
    (hwaveR : 2 * partialU D (partialV D r) p = Λ * Ω2 p * r p)
    (hrayV : partialV D (fun q => (Ω2 q)⁻¹ * partialV D r q) p =
      -((Ω2 p)⁻¹ * r p * partialV D φ p ^ 2)) :
    partialV D (fun q => hawkingMass Λ D Ω2 r q) p =
      -4 * (Ω2 p)⁻¹ * partialU D r p * r p * partialV D φ p ^ 2 := by
  have hΩinv : ContDiffOn ℝ 1 (fun q => (Ω2 q)⁻¹) D :=
    (hΩ1.inv (fun q hq => (hpos q hq).ne')).of_le (by norm_num)
  have huR : DifferentiableWithinAt ℝ (partialU D r) D p :=
    DoubleNull.differentiableWithinAt_partialU hr2 hD hp
  have hvR : DifferentiableWithinAt ℝ (partialV D r) D p :=
    DoubleNull.differentiableWithinAt_partialV hr2 hD hp
  have hinv : DifferentiableWithinAt ℝ (fun q => (Ω2 q)⁻¹) D p :=
    (hΩinv.differentiableOn (by norm_num)) p hp
  have hprod : DifferentiableWithinAt ℝ
      (fun q => (Ω2 q)⁻¹ * partialV D r q) D p := hinv.mul hvR
  have hrDiff : DifferentiableWithinAt ℝ r D p :=
    (hr2.differentiableOn (by norm_num)) p hp
  have hrSq : DifferentiableWithinAt ℝ (fun q => r q ^ 2) D p := hrDiff.pow 2
  have hterm : DifferentiableWithinAt ℝ
      (fun q => partialU D r q * ((Ω2 q)⁻¹ * partialV D r q)) D p := huR.mul hprod
  have htermDeriv := DoubleNull.partialV_mul (hD p hp) huR hprod
  have hrSqDeriv := DoubleNull.partialV_sq (hD p hp) hrDiff
  have hconst4 : partialV D (fun _ : ℝ × ℝ => (4 : ℝ)) p = 0 := by simp [partialV]
  have hconstΛ : partialV D (fun _ : ℝ × ℝ => -Λ) p = 0 := by simp [partialV]
  have hconst1 : partialV D (fun _ : ℝ × ℝ => (1 : ℝ)) p = 0 := by simp [partialV]
  have hΛsqDeriv := DoubleNull.partialV_mul (hD p hp)
    (differentiableWithinAt_const (c := (-Λ : ℝ))) hrSq
  rw [hconstΛ, hrSqDeriv] at hΛsqDeriv
  have hmassForm : (fun q => hawkingMass Λ D Ω2 r q) =
      (fun q => 4 * (partialU D r q * ((Ω2 q)⁻¹ * partialV D r q)) +
        (-Λ) * r q ^ 2 + 1) := by
    funext q
    simp [hawkingMass]
    ring
  have hAB : DifferentiableWithinAt ℝ
      (fun q => 4 * (partialU D r q * ((Ω2 q)⁻¹ * partialV D r q)) +
        (-Λ) * r q ^ 2) D p :=
    (DifferentiableWithinAt.const_mul hterm (4 : ℝ)).add
      (DifferentiableWithinAt.const_mul hrSq (-Λ : ℝ))
  have hone : DifferentiableWithinAt ℝ (fun _ : ℝ × ℝ => (1 : ℝ)) D p :=
    differentiableWithinAt_const (c := (1 : ℝ))
  have hABderiv := DoubleNull.partialV_add (hD p hp)
    (DifferentiableWithinAt.const_mul hterm (4 : ℝ))
    (DifferentiableWithinAt.const_mul hrSq (-Λ : ℝ))
  have hsumderiv := DoubleNull.partialV_add (hD p hp) hAB hone
  rw [hmassForm, hsumderiv, hABderiv]
  rw [DoubleNull.partialV_mul (hD p hp)
      (differentiableWithinAt_const (c := (4 : ℝ))) hterm,
    hconst4, htermDeriv, hΛsqDeriv, hconst1]
  simp only [zero_mul, zero_add, add_zero]
  have hcomm := DoubleNull.partialU_partialV_comm hr2 hD hp hpi
  have hwaveR' : partialV D (partialU D r) p = Λ * Ω2 p * r p / 2 := by
    rw [← hcomm]
    linarith
  rw [hrayV, hwaveR']
  field_simp [ne_of_gt (hpos p hp)]
  ring


/-- Graph node GT-04(e): both
null derivatives of the centre Hawking mass vanish, using exactly the two Ray
clauses in addition to the minimal regular-centre carrier. -/
theorem gt04_centre_massGradient {Λ : ℝ} {D : Set (ℝ × ℝ)} {Ω2 r φ : ℝ × ℝ → ℝ}
    (h : RegularCentre Λ D Ω2 r φ) {t : ℝ} (hp : (t, t) ∈ D)
    (hpi : (t, t) ∈ closure (interior D))
    (hRayU : partialU D (fun q => (Ω2 q)⁻¹ * partialU D r q) (t, t) =
      -((Ω2 (t, t))⁻¹ * r (t, t) * partialU D φ (t, t) ^ 2))
    (hRayV : partialV D (fun q => (Ω2 q)⁻¹ * partialV D r q) (t, t) =
      -((Ω2 (t, t))⁻¹ * r (t, t) * partialV D φ (t, t) ^ 2)) :
    partialU D (fun q => hawkingMass Λ D Ω2 r q) (t, t) = 0 ∧
    partialV D (fun q => hawkingMass Λ D Ω2 r q) (t, t) = 0 := by
  have hu := gt04_mass_du_from_radiusRay h.uniqueDiff h.radiusRegular h.lapseRegular
    h.lapsePositive hp (h.waveRadius _ hp) hRayU
  have hv := gt04_mass_dv_from_radiusRay h.uniqueDiff h.radiusRegular h.lapseRegular
    h.lapsePositive hp hpi (h.waveRadius _ hp) hRayV
  simpa [h.radiusZero t hp] using And.intro hu hv

/-- Graph node GT-04(e): the complete
additional conclusion under Ray-u and Ray-v, with their source domain scope. -/
theorem gt04_centre_rayConsequences {Λ : ℝ} {D : Set (ℝ × ℝ)} {Ω2 r φ : ℝ × ℝ → ℝ}
    (h : RegularCentre Λ D Ω2 r φ)
    (hRayU : ∀ p ∈ D, partialU D (fun q => (Ω2 q)⁻¹ * partialU D r q) p =
      -((Ω2 p)⁻¹ * r p * partialU D φ p ^ 2))
    (hRayV : ∀ p ∈ D, partialV D (fun q => (Ω2 q)⁻¹ * partialV D r q) p =
      -((Ω2 p)⁻¹ * r p * partialV D φ p ^ 2))
    {t : ℝ} (hp : (t, t) ∈ D) (hpi : (t, t) ∈ closure (interior D)) :
    DoubleNull.partialRho D (fun q => Real.log (Ω2 q)) (t, t) = 0 ∧
    partialU D (fun q => hawkingMass Λ D Ω2 r q) (t, t) = 0 ∧
    partialV D (fun q => hawkingMass Λ D Ω2 r q) (t, t) = 0 ∧
    DoubleNull.partialRho D (DoubleNull.partialRho D r) (t, t) = 0 := by
  have hm := gt04_centre_massGradient h hp hpi (hRayU _ hp) (hRayV _ hp)
  have hr := gt04_centre_rayParity h hp hpi (hRayU _ hp) (hRayV _ hp)
  exact ⟨hr.1, hm.1, hm.2, hr.2⟩


/-- Graph node GT-04(a),(c):
the complete conclusions that do not require closure-interior typing. -/
theorem gt04_regularCentre_first {Λ : ℝ} {D : Set (ℝ × ℝ)} {Ω2 r φ : ℝ × ℝ → ℝ}
    (h : RegularCentre Λ D Ω2 r φ) {t : ℝ} (hp : (t, t) ∈ D) :
    (∃ a : ℝ, 0 < a ∧ partialU D r (t, t) = -a ∧ partialV D r (t, t) = a ∧
      Ω2 (t, t) = 4 * a ^ 2 ∧ DoubleNull.partialRho D r (t, t) = 2 * a ∧
      0 < DoubleNull.partialRho D r (t, t)) ∧
    DoubleNull.partialRho D φ (t, t) = 0 := by
  have ha := gt04_centre_firstOrder h hp
  refine ⟨⟨partialV D r (t, t), ha.2.1, ha.1, rfl, ha.2.2.1, ha.2.2.2⟩, ?_⟩
  change partialV D φ (t, t) - partialU D φ (t, t) = 0
  rw [gt04_centre_scalarParity h hp]
  ring

/-- Graph node GT-04(b),(d):
the complete second-jet and constraint conclusions at a closure-interior centre
point; a(t) is the source's ∂ᵥr(t,t), differentiated within the centre trace. -/
theorem gt04_regularCentre_second {Λ : ℝ} {D : Set (ℝ × ℝ)} {Ω2 r φ : ℝ × ℝ → ℝ}
    (h : RegularCentre Λ D Ω2 r φ) {t : ℝ} (hp : (t, t) ∈ D)
    (hpi : (t, t) ∈ closure (interior D)) :
    partialU D (partialV D r) (t, t) = 0 ∧
    partialU D (partialU D r) (t, t) = -partialV D (partialV D r) (t, t) ∧
    derivWithin (fun s : ℝ => partialV D r (s, s)) {s : ℝ | (s, s) ∈ D} t =
      partialV D (partialV D r) (t, t) ∧
    GT03.constraintU D Ω2 r φ (t, t) = GT03.constraintV D Ω2 r φ (t, t) ∧
    GT03.constraintU D Ω2 r φ (t, t) + GT03.constraintV D Ω2 r φ (t, t) =
      -partialV D r (t, t) * DoubleNull.partialRho D (fun q => Real.log (Ω2 q)) (t, t) := by
  have hb := gt04_centre_secondOrder h hp hpi
  have hd := (gt04_centre_aDerivative h hp).derivWithin (gt04_uniqueDiff_centreTrace h.segments hp)
  have hc := gt04_centre_constraints h hp hpi
  exact ⟨hb.1, hb.2, hd, hc.1, hc.2⟩

end CriticalCollapse.BPIds2
