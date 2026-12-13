module

public import CriticalCollapse.Proofs.Flat.FLACm
public import CriticalCollapse.Proofs.GGGou2.RectangleRegularity

/-!
# FL-A: the complete local C^m clause

See L.1050–1056 and L.241–246 for the source argument and conventions.
All endpoint and triangle derivatives are within-domain derivatives.
The finite-order extension is proved from the local data. Arbitrary-order regularity
uses the GGGou2.contDiffOn_of_sliceRegular bridge. The word induction then
identifies every coordinate derivative and gives the constant-one norm estimate.
-/

@[expose] public section

namespace CriticalCollapse.Flat

open Real Set MeasureTheory intervalIntegral Filter Topology
open scoped ENNReal

/-- Graph node FL-A (GENERAL-THEORY L.1055): finite-order interval data
have a global extension of the same order. The construction extends the derivative
inductively and integrates it, so it preserves the one-sided endpoint values. -/
theorem flACm3_extension {a b : ℝ} (hab : a < b) (n : ℕ) {F : ℝ → ℝ}
    (hF : ContDiffOn ℝ n F (Icc a b)) :
    ∃ G : ℝ → ℝ, ContDiff ℝ n G ∧ EqOn G F (Icc a b) := by
  induction n generalizing F with
  | zero =>
    let G : ℝ → ℝ := fun x => F (projIcc a b hab.le x)
    have hc : Continuous G := hF.continuousOn.comp_continuous
      (continuous_subtype_val.comp (continuous_projIcc (a := a) (b := b) (h := hab.le)))
      (fun x => (projIcc a b hab.le x).property)
    refine ⟨G, contDiff_zero.mpr hc, ?_⟩
    intro x hx
    dsimp [G]
    rw [projIcc_of_mem hab.le hx]
  | succ n ih =>
    have hF' : ContDiffOn ℝ ((n : WithTop ℕ∞) + 1) F (Icc a b) := by
      convert hF using 1; norm_cast
    have hsplit := (contDiffOn_succ_iff_derivWithin (uniqueDiffOn_Icc hab)).mp hF'
    obtain ⟨G, hG, heq⟩ := ih hsplit.2.2
    let H : ℝ → ℝ := fun x => F a + ∫ t in a..x, G t
    have hd : ∀ x, HasDerivAt H (G x) x := by
      intro x
      exact (intervalIntegral.integral_hasDerivAt_right (hG.continuous.intervalIntegrable a x)
        hG.continuous.aestronglyMeasurable.stronglyMeasurableAtFilter hG.continuous.continuousAt).const_add (F a)
    have hH : ContDiff ℝ (n + 1 : ℕ) H := by
      rw [show ((n + 1 : ℕ) : WithTop ℕ∞) = (n : WithTop ℕ∞) + 1 by norm_cast,
        contDiff_succ_iff_deriv]
      refine ⟨fun x => (hd x).differentiableAt, by simp, ?_⟩
      have he : deriv H = G := funext (fun x => (hd x).deriv)
      rw [he]
      exact hG
    refine ⟨H, hH, ?_⟩
    apply eq_of_derivWithin_eq (hH.differentiable (by simp)).differentiableOn hsplit.1
    · intro x hx
      rw [(hd x).hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc hab x (mem_Icc_of_Ico hx))]
      exact heq (mem_Icc_of_Ico hx)
    · simp [H]

/-- GENERAL-THEORY L.1052–1055: the smooth-weight theta form of the arcsine
average, in the source's `(rho,t)` coordinates. -/
noncomputable def flatThetaAverage (φ F : ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  (1 / π) * ∫ θ in (-(π / 2))..(π / 2), φ θ * F (p.2 + p.1 * sin θ)

/-- Graph node FL-A (GENERAL-THEORY L.1055): continuity of the weighted theta
average for globally continuous data. -/
theorem flACm3_theta_continuous {F φ : ℝ → ℝ} (hF : Continuous F)
    (hφ : Continuous φ) : Continuous (flatThetaAverage φ F) := by
  apply continuous_const.mul
  exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (by fun_prop) _ _

/-- Graph node FL-A (GENERAL-THEORY L.1055): the two slice derivatives of a theta
average are again theta averages, with the rho derivative adding a sine factor. -/
theorem flACm3_theta_slices {F φ : ℝ → ℝ} (hF : Differentiable ℝ F)
    (hF' : Continuous (deriv F)) (hφ : Continuous φ) (p : ℝ × ℝ) :
    HasDerivAt (fun r => flatThetaAverage φ F (r, p.2))
      (flatThetaAverage (fun θ => φ θ * sin θ) (deriv F) p) p.1 ∧
    HasDerivAt (fun t => flatThetaAverage φ F (p.1, t))
      (flatThetaAverage φ (deriv F) p) p.2 := by
  constructor
  · exact (hasDerivAt_theta_rho (fun x => (hF x).hasDerivAt) hF' hφ p.2 p.1).const_mul _
  · exact (hasDerivAt_theta_t (fun x => (hF x).hasDerivAt) hF' hφ p.2 p.1).const_mul _

/-- Graph node FL-A (GENERAL-THEORY L.1055): the weighted integral has continuous
slice derivatives of every finite order allowed by the source data. -/
theorem flACm3_theta_sliceRegular (n : ℕ) {F φ : ℝ → ℝ}
    (hF : ContDiff ℝ n F) (hφ : Continuous φ) :
    GGGou2.SliceRegular univ univ n (flatThetaAverage φ F) := by
  induction n generalizing F φ with
  | zero => exact (flACm3_theta_continuous hF.continuous hφ).continuousOn
  | succ n ih =>
    have hF' : ContDiff ℝ ((n : WithTop ℕ∞) + 1) F := by
      convert hF using 1; norm_cast
    obtain ⟨hd, -, hdc⟩ := contDiff_succ_iff_deriv.mp hF'
    refine ⟨(flACm3_theta_continuous hF.continuous hφ).continuousOn,
      flatThetaAverage (fun θ => φ θ * sin θ) (deriv F),
      flatThetaAverage φ (deriv F), ih hdc (hφ.mul continuous_sin), ih hdc hφ, ?_, ?_⟩
    · intro p _
      exact (flACm3_theta_slices hd hdc.continuous hφ p).1.hasDerivWithinAt
    · intro p _
      exact (flACm3_theta_slices hd hdc.continuous hφ p).2.hasDerivWithinAt

/-- Graph node FL-A (GENERAL-THEORY L.1055): arbitrary finite regularity of the
weighted theta integral, using the closed-product slice bridge. -/
theorem flACm3_theta_contDiff (n : ℕ) {F φ : ℝ → ℝ}
    (hF : ContDiff ℝ n F) (hφ : Continuous φ) :
    ContDiff ℝ n (flatThetaAverage φ F) := by
  rw [← contDiffOn_univ]
  have h := GGGou2.contDiffOn_of_sliceRegular (convex_univ : Convex ℝ (univ : Set ℝ))
    convex_univ (by simp : (interior ((univ : Set ℝ) ×ˢ univ)).Nonempty)
    (flACm3_theta_sliceRegular n hF hφ)
  simpa using h

/-- Graph node FL-A (GENERAL-THEORY L.1014): the closed triangle is convex. -/
theorem flACm3_triangle_convex (t₀ δ : ℝ) : Convex ℝ (flatTriangle t₀ δ) := by
  intro p hp q hq a b ha hb hab
  change 0 ≤ a * p.1 + b * q.1 ∧ a * p.1 + b * q.1 ≤ δ / 2 ∧
    t₀ + (a * p.1 + b * q.1) ≤ a * p.2 + b * q.2 ∧
    a * p.2 + b * q.2 ≤ t₀ + δ - (a * p.1 + b * q.1)
  rcases hp with ⟨hp0, hpδ, hpl, hpr⟩
  rcases hq with ⟨hq0, hqδ, hql, hqr⟩
  have ht : a * t₀ + b * t₀ = t₀ := by rw [← add_mul, hab, one_mul]
  have htδ : a * (t₀ + δ) + b * (t₀ + δ) = t₀ + δ := by
    rw [← add_mul, hab, one_mul]
  refine ⟨by positivity, ?_, ?_, ?_⟩
  · nlinarith [mul_nonneg ha (sub_nonneg.mpr hpδ),
      mul_nonneg hb (sub_nonneg.mpr hqδ)]
  · nlinarith [mul_nonneg ha (sub_nonneg.mpr hpl),
      mul_nonneg hb (sub_nonneg.mpr hql)]
  · nlinarith [mul_nonneg ha (sub_nonneg.mpr hpr),
      mul_nonneg hb (sub_nonneg.mpr hqr)]

/-- Graph node FL-A (GENERAL-THEORY L.1014): positive width gives a
triangle with nonempty interior, hence unique within-domain derivatives. -/
theorem flACm3_triangle_interior {t₀ δ : ℝ} (hδ : 0 < δ) :
    (interior (flatTriangle t₀ δ)).Nonempty := by
  let U : Set (ℝ × ℝ) := {p | 0 < p.1 ∧ p.1 < δ / 2 ∧
    t₀ + p.1 < p.2 ∧ p.2 < t₀ + δ - p.1}
  have hU : IsOpen U :=
    (isOpen_lt continuous_const continuous_fst).inter
      ((isOpen_lt continuous_fst continuous_const).inter
        ((isOpen_lt (continuous_const.add continuous_fst) continuous_snd).inter
          (isOpen_lt continuous_snd (continuous_const.sub continuous_fst))))
  have hsub : U ⊆ flatTriangle t₀ δ := fun p hp =>
    ⟨hp.1.le, hp.2.1.le, hp.2.2.1.le, hp.2.2.2.le⟩
  refine ⟨(δ / 4, t₀ + δ / 2), hU.subset_interior_iff.mpr hsub ?_⟩
  dsimp [U]
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

/-- Graph node FL-A: uniqueness of the triangle differential. -/
theorem flACm3_triangle_uniqueDiff {t₀ δ : ℝ} (hδ : 0 < δ) :
    UniqueDiffOn ℝ (flatTriangle t₀ δ) :=
  uniqueDiffOn_convex (flACm3_triangle_convex t₀ δ) (flACm3_triangle_interior hδ)

/-- Graph node FL-A: every argument sampled by the arcsine average
belongs to the prescribed source interval. -/
theorem flACm3_argument_mem {t₀ δ : ℝ} {p : ℝ × ℝ}
    (hp : p ∈ flatTriangle t₀ δ) {s : ℝ} (hs : s ∈ Icc (-1 : ℝ) 1) :
    p.2 + p.1 * s ∈ Icc t₀ (t₀ + δ) := by
  rcases hp with ⟨hp0, -, hpl, hpr⟩
  constructor
  · nlinarith [mul_le_mul_of_nonneg_left hs.1 hp0]
  · nlinarith [mul_le_mul_of_nonneg_left hs.2 hp0]

/-- Graph node FL-A (GENERAL-THEORY L.1052): the local average depends
only on the source data on J, also in theta coordinates. -/
theorem flACm3_average_eq {F G : ℝ → ℝ} {t₀ δ : ℝ}
    (heq : EqOn G F (Icc t₀ (t₀ + δ))) :
    EqOn (fun p : ℝ × ℝ => flatA F p.2 p.1) (flatThetaAverage (fun _ => 1) G)
      (flatTriangle t₀ δ) := by
  intro p hp
  change flatA F p.2 p.1 = flatThetaAverage (fun _ => 1) G p
  rw [flatA_eq_theta]
  unfold flatThetaAverage
  congr 1
  apply intervalIntegral.integral_congr
  intro θ _
  change 1 * F (p.2 + p.1 * sin θ) = 1 * G (p.2 + p.1 * sin θ)
  rw [heq (flACm3_argument_mem hp ⟨neg_one_le_sin θ, sin_le_one θ⟩)]

/-- Graph node FL-A (GENERAL-THEORY L.1055): the full arbitrary-order
local regularity clause under exactly the closed-interval source hypothesis. -/
theorem flACm3_contDiffOn {F : ℝ → ℝ} {t₀ δ : ℝ} {m : ℕ} (hδ : 0 < δ)
    (hF : ContDiffOn ℝ m F (Icc t₀ (t₀ + δ))) :
    ContDiffOn ℝ m (fun p : ℝ × ℝ => flatA F p.2 p.1) (flatTriangle t₀ δ) := by
  obtain ⟨G, hG, heq⟩ := flACm3_extension (by linarith : t₀ < t₀ + δ) m hF
  exact (flACm3_theta_contDiff m hG continuous_const).contDiffOn.congr
    (flACm3_average_eq heq)

/-- Graph node FL-A (GENERAL-THEORY L.1055): the actual full differential
of the weighted integral is assembled from its two slice derivatives. -/
theorem flACm3_theta_hasFDerivAt {F φ : ℝ → ℝ} (hF : Differentiable ℝ F)
    (hF' : Continuous (deriv F)) (hφ : Continuous φ) (p : ℝ × ℝ) :
    HasFDerivAt (flatThetaAverage φ F)
      (GGGou2.sliceDifferential
        (flatThetaAverage (fun θ => φ θ * sin θ) (deriv F) p)
        (flatThetaAverage φ (deriv F) p)) p := by
  have hd := GGGou2.hasFDerivWithinAt_of_slices
    (f := flatThetaAverage φ F)
    (a := flatThetaAverage (fun θ => φ θ * sin θ) (deriv F))
    (b := flatThetaAverage φ (deriv F))
    (convex_univ : Convex ℝ (univ : Set ℝ)) convex_univ
    (by simp : (interior ((univ : Set ℝ) ×ˢ univ)).Nonempty)
    (flACm3_theta_continuous hF.continuous hφ).continuousOn
    (flACm3_theta_continuous hF' (hφ.mul continuous_sin)).continuousOn
    (flACm3_theta_continuous hF' hφ).continuousOn
    (fun q _ => (flACm3_theta_slices hF hF' hφ q).1.hasDerivWithinAt)
    (fun q _ => (flACm3_theta_slices hF hF' hφ q).2.hasDerivWithinAt) p (by simp)
  simpa only [univ_prod_univ, hasFDerivWithinAt_univ] using hd

/-- Graph node FL-A: equality on the named domain is
preserved by every ordered within-domain coordinate derivative. -/
theorem flACm3_word_congr {S : Set (ℝ × ℝ)} (w : List Bool)
    {f g : ℝ × ℝ → ℝ} (heq : EqOn f g S) :
    EqOn (flatWordDerivative S w f) (flatWordDerivative S w g) S := by
  induction w generalizing f g with
  | nil => exact heq
  | cons c w ih =>
    cases c with
    | false =>
      apply ih
      intro p hp
      unfold flatDt
      rw [fderivWithin_congr' heq hp]
    | true =>
      apply ih
      intro p hp
      unfold flatDρ
      rw [fderivWithin_congr' heq hp]

/-- Graph node FL-A (GENERAL-THEORY L.1055): within any domain with
unique differentials, the rho and t derivatives add respectively one and zero
powers of sine to the theta weight. -/
theorem flACm3_theta_partials {S : Set (ℝ × ℝ)} (hS : UniqueDiffOn ℝ S)
    {F : ℝ → ℝ} (hF : Differentiable ℝ F) (hF' : Continuous (deriv F)) (a : ℕ) :
    EqOn (flatDρ S (flatThetaAverage (fun θ => sin θ ^ a) F))
      (flatThetaAverage (fun θ => sin θ ^ (a + 1)) (deriv F)) S ∧
    EqOn (flatDt S (flatThetaAverage (fun θ => sin θ ^ a) F))
      (flatThetaAverage (fun θ => sin θ ^ a) (deriv F)) S := by
  have hd (p : ℝ × ℝ) (hp : p ∈ S) :=
    (flACm3_theta_hasFDerivAt (φ := fun θ => sin θ ^ a) hF hF' (by fun_prop) p).hasFDerivWithinAt.fderivWithin
      (hS p hp)
  constructor
  · intro p hp
    unfold flatDρ
    rw [hd p hp]
    simp only [GGGou2.sliceDifferential_apply, one_smul, zero_smul, add_zero, pow_succ]
  · intro p hp
    unfold flatDt
    rw [hd p hp]
    simp only [GGGou2.sliceDifferential_apply, one_smul, zero_smul, zero_add]

/-- Graph node FL-A (GENERAL-THEORY L.1055): induction over all
coordinate words gives the weighted integral formula at every finite order. -/
theorem flACm3_theta_word {S : Set (ℝ × ℝ)} (hS : UniqueDiffOn ℝ S)
    (w : List Bool) (a : ℕ) {F : ℝ → ℝ} (hF : ContDiff ℝ w.length F) :
    EqOn (flatWordDerivative S w (flatThetaAverage (fun θ => sin θ ^ a) F))
      (flatThetaAverage (fun θ => sin θ ^ (a + w.count true))
        (iteratedDeriv w.length F)) S := by
  induction w generalizing a F with
  | nil => intro p _; simp [flatWordDerivative, iteratedDeriv_zero]
  | cons c w ih =>
    have hF' : ContDiff ℝ ((w.length : WithTop ℕ∞) + 1) F := by
      convert hF using 1; simp
    obtain ⟨hd, -, hdc⟩ := contDiff_succ_iff_deriv.mp hF'
    have hpartials := flACm3_theta_partials hS hd hdc.continuous a
    cases c with
    | false =>
      intro p hp
      change flatWordDerivative S w (flatDt S (flatThetaAverage (fun θ => sin θ ^ a) F)) p = _
      rw [flACm3_word_congr w hpartials.2 hp, ih a hdc hp]
      simp only [List.count_cons_of_ne (by decide : false ≠ true), List.length_cons,
        iteratedDeriv_succ']
    | true =>
      intro p hp
      change flatWordDerivative S w (flatDρ S (flatThetaAverage (fun θ => sin θ ^ a) F)) p = _
      rw [flACm3_word_congr w hpartials.1 hp, ih (a + 1) hdc hp]
      simp only [List.count_cons_self, List.length_cons, iteratedDeriv_succ']
      have ha : a + 1 + w.count true = a + (w.count true + 1) := by omega
      rw [ha]

/-- Graph node FL-A (GENERAL-THEORY L.1055): the closed-triangle
word derivative is exactly the arcsine average of the corresponding within-J
derivative, with one factor of s for each rho letter. -/
theorem flACm3_word_formula {F : ℝ → ℝ} {t₀ δ : ℝ} {m : ℕ} (hδ : 0 < δ)
    (hF : ContDiffOn ℝ m F (Icc t₀ (t₀ + δ))) (w : List Bool) (hw : w.length ≤ m)
    (p : ℝ × ℝ) (hp : p ∈ flatTriangle t₀ δ) :
    flatWordDerivative (flatTriangle t₀ δ) w (fun q => flatA F q.2 q.1) p =
      (1 / π) * ∫ s in (-1 : ℝ)..1,
        s ^ (w.count true) *
          iteratedDerivWithin w.length F (Icc t₀ (t₀ + δ)) (p.2 + p.1 * s) *
          (1 - s ^ 2) ^ (-(1 / 2 : ℝ)) := by
  obtain ⟨G, hG, heq⟩ := flACm3_extension (by linarith : t₀ < t₀ + δ) m hF
  have hGj : ContDiff ℝ w.length G := hG.of_le (by exact_mod_cast hw)
  have heA : EqOn (fun q => flatA F q.2 q.1)
      (flatThetaAverage (fun θ => sin θ ^ 0) G) (flatTriangle t₀ δ) := by
    simpa only [pow_zero] using flACm3_average_eq heq
  rw [flACm3_word_congr w heA hp,
    flACm3_theta_word (flACm3_triangle_uniqueDiff hδ) w 0 hGj hp]
  simp only [zero_add]
  unfold flatThetaAverage
  rw [← integral_arcsine_weight
    (fun s => s ^ w.count true * iteratedDeriv w.length G (p.2 + p.1 * s))]
  congr 1
  apply intervalIntegral.integral_congr
  intro s hs
  have hs' : s ∈ Icc (-1 : ℝ) 1 := by
    simpa only [uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] using hs
  have hx := flACm3_argument_mem hp hs'
  have hder : iteratedDerivWithin w.length F (Icc t₀ (t₀ + δ)) (p.2 + p.1 * s) =
      iteratedDeriv w.length G (p.2 + p.1 * s) := by
    rw [iteratedDerivWithin_congr heq.symm hx]
    exact iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc (by linarith))
      hGj.contDiffAt hx
  dsimp only
  rw [hder]

/-- Graph node FL-A (GENERAL-THEORY L.1055): powers of the arcsine
parameter have absolute value at most one under the averaging operator. In the theta coordinates this is the factor `sin(θ)^a`; and the substitution in FLA.lean. -/
theorem flACm3_weighted_average_bound {F : ℝ → ℝ} {t₀ δ M : ℝ}
    (hF : ∀ x ∈ Icc t₀ (t₀ + δ), |F x| ≤ M) (a : ℕ) :
    ∀ p ∈ flatTriangle t₀ δ,
      |(1 / Real.pi) * ∫ s in (-1 : ℝ)..1,
        s ^ a * F (p.2 + p.1 * s) * (1 - s ^ 2) ^ (-(1 / 2 : ℝ))| ≤ M := by
  intro p hp
  have hpoint : ∀ θ ∈ uIcc (-(Real.pi / 2)) (Real.pi / 2),
      |F (p.2 + p.1 * Real.sin θ)| ≤ M := by
    intro θ hθ
    rw [uIcc_of_le (by linarith [Real.pi_pos])] at hθ
    apply hF
    obtain ⟨hρ0, hρδ, hleft, hright⟩ := hp
    constructor
    · have hs : -1 ≤ Real.sin θ := Real.neg_one_le_sin θ
      nlinarith [mul_le_mul_of_nonneg_left hs hρ0]
    · have hs : Real.sin θ ≤ 1 := Real.sin_le_one θ
      nlinarith [mul_le_mul_of_nonneg_left hs hρ0]
  have hinterval : |∫ θ in (-(Real.pi / 2))..(Real.pi / 2),
      Real.sin θ ^ a * F (p.2 + p.1 * Real.sin θ)| ≤ M * Real.pi := by
    have hi : ∀ θ ∈ uIoc (-(Real.pi / 2)) (Real.pi / 2),
        ‖Real.sin θ ^ a * F (p.2 + p.1 * Real.sin θ)‖ ≤ M := by
      intro θ hθ
      have hsin : ‖Real.sin θ‖ ^ a ≤ 1 := by
        exact pow_le_one₀ (abs_nonneg _) (abs_le.mpr ⟨Real.neg_one_le_sin θ, Real.sin_le_one θ⟩)
      have hF' : ‖F (p.2 + p.1 * Real.sin θ)‖ ≤ M := by
        rw [Real.norm_eq_abs]
        exact hpoint θ (uIoc_subset_uIcc hθ)
      rw [norm_mul, norm_pow]
      calc
        ‖Real.sin θ‖ ^ a * ‖F (p.2 + p.1 * Real.sin θ)‖ ≤ 1 * M :=
          mul_le_mul hsin hF' (norm_nonneg _) (by norm_num)
        _ = M := one_mul M
    simpa [Real.norm_eq_abs, abs_of_pos Real.pi_pos] using
      (intervalIntegral.norm_integral_le_of_norm_le_const hi)
  rw [integral_arcsine_weight (fun s => s ^ a * F (p.2 + p.1 * s))]
  calc
    |(1 / Real.pi) * ∫ θ in (-(Real.pi / 2))..(Real.pi / 2),
        Real.sin θ ^ a * F (p.2 + p.1 * Real.sin θ)|
        = (1 / Real.pi) * |∫ θ in (-(Real.pi / 2))..(Real.pi / 2),
          Real.sin θ ^ a * F (p.2 + p.1 * Real.sin θ)| := by
            rw [abs_mul, abs_of_pos (by positivity : 0 < (1 / Real.pi : ℝ))]
    _ ≤ (1 / Real.pi) * (M * Real.pi) :=
          mul_le_mul_of_nonneg_left hinterval (by positivity)
    _ = M := by field_simp

/-- Graph node FL-A (LOC4 L.82–86): higher source interval seminorms
are finite under the corresponding `C^j` hypothesis.
The nondegenerate closed interval has unique within derivatives. -/
theorem flACm3_intervalOrderSemi_ne_top {F : ℝ → ℝ} {t₀ δ : ℝ} (j : ℕ)
    (hδ : 0 < δ) (hF : ContDiffOn ℝ j F (Icc t₀ (t₀ + δ))) :
    flatIntervalOrderSemi t₀ δ j F ≠ ∞ := by
  let G : ℝ → ℝ := fun x => iteratedDerivWithin j F (Icc t₀ (t₀ + δ)) x
  have hGc : ContinuousOn G (Icc t₀ (t₀ + δ)) := by
    exact hF.continuousOn_iteratedDerivWithin le_rfl (uniqueDiffOn_Icc (by linarith))
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn hGc
  have hbound : flatIntervalOrderSemi t₀ δ j F ≤ ENNReal.ofReal B := by
    apply iSup_le
    intro x
    apply iSup_le
    intro hx
    have h := hB x hx
    have hreal : |G x| ≤ B := by simpa [Real.norm_eq_abs] using h
    simpa [flatIntervalOrderSemi, G] using ENNReal.ofReal_le_ofReal hreal
  exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top hbound


/-- Graph node FL-A (GENERAL-THEORY L.1055): every order-j
triangle seminorm is bounded by the corresponding interval seminorm. -/
theorem flACm3_orderSemi_le {F : ℝ → ℝ} {t₀ δ : ℝ} (j : ℕ)
    (hδ : 0 < δ) (hF : ContDiffOn ℝ j F (Icc t₀ (t₀ + δ))) :
    flatOrderSemi t₀ δ j (fun p => flatA F p.2 p.1) ≤
      flatIntervalOrderSemi t₀ δ j F := by
  let S := flatIntervalOrderSemi t₀ δ j F
  have hS : S ≠ ∞ := flACm3_intervalOrderSemi_ne_top j hδ hF
  have hFx (x : ℝ) (hx : x ∈ Icc t₀ (t₀ + δ)) :
      ENNReal.ofReal |iteratedDerivWithin j F (Icc t₀ (t₀ + δ)) x| ≤ S := by
    apply le_iSup_of_le x
    apply le_iSup_of_le hx
    rfl
  have hFx' (x : ℝ) (hx : x ∈ Icc t₀ (t₀ + δ)) :
      |iteratedDerivWithin j F (Icc t₀ (t₀ + δ)) x| ≤ S.toReal :=
    (ENNReal.ofReal_le_iff_le_toReal hS).1 (hFx x hx)
  unfold flatOrderSemi
  apply iSup_le
  intro w
  apply iSup_le
  intro p
  apply iSup_le
  intro hp
  have hlen : (List.ofFn w).length = j := List.length_ofFn
  have hformula := flACm3_word_formula hδ hF (List.ofFn w) (by simp) p hp
  rw [hformula, hlen]
  exact (ENNReal.ofReal_le_iff_le_toReal hS).2
    (flACm3_weighted_average_bound
      (F := fun x => iteratedDerivWithin j F (Icc t₀ (t₀ + δ)) x)
      (fun x hx => hFx' x hx) (List.count true (List.ofFn w)) p hp)

/-- Graph node FL-A (GENERAL-THEORY L.1055): the complete
max-over-orders local C^m norm inequality, with constant exactly one. -/
theorem flACm3_cmNorm_le {F : ℝ → ℝ} {t₀ δ : ℝ} {m : ℕ}
    (hδ : 0 < δ) (hF : ContDiffOn ℝ m F (Icc t₀ (t₀ + δ))) :
    flatCmNorm t₀ δ m (fun p => flatA F p.2 p.1) ≤ flatIntervalCmNorm t₀ δ m F := by
  unfold flatCmNorm flatIntervalCmNorm
  apply iSup_le
  intro j
  have hjm : j.1 ≤ m := by omega
  have hFj : ContDiffOn ℝ j.1 F (Icc t₀ (t₀ + δ)) := hF.of_le (by exact_mod_cast hjm)
  exact le_iSup_of_le j (flACm3_orderSemi_le j.1 hδ hFj)

/-- Graph node FL-A (GENERAL-THEORY L.1055): local arbitrary-order
regularity, every ordered within-triangle derivative formula, every per-order
seminorm estimate, and the C^m norm inequality, under only F in C^m(J) and delta>0. -/
theorem flA_localCm {F : ℝ → ℝ} {t₀ δ : ℝ} {m : ℕ} (hδ : 0 < δ)
    (hF : ContDiffOn ℝ m F (Icc t₀ (t₀ + δ))) :
    ContDiffOn ℝ m (fun p : ℝ × ℝ => flatA F p.2 p.1) (flatTriangle t₀ δ) ∧
    (∀ (w : List Bool), w.length ≤ m → ∀ p ∈ flatTriangle t₀ δ,
      flatWordDerivative (flatTriangle t₀ δ) w (fun q => flatA F q.2 q.1) p =
        (1 / π) * ∫ s in (-1 : ℝ)..1,
          s ^ (w.count true) *
            iteratedDerivWithin w.length F (Icc t₀ (t₀ + δ)) (p.2 + p.1 * s) *
            (1 - s ^ 2) ^ (-(1 / 2 : ℝ))) ∧
    (∀ j : ℕ, j ≤ m → flatOrderSemi t₀ δ j (fun p => flatA F p.2 p.1) ≤
      flatIntervalOrderSemi t₀ δ j F) ∧
    flatCmNorm t₀ δ m (fun p => flatA F p.2 p.1) ≤ flatIntervalCmNorm t₀ δ m F := by
  refine ⟨flACm3_contDiffOn hδ hF, flACm3_word_formula hδ hF, ?_, flACm3_cmNorm_le hδ hF⟩
  intro j hj
  exact flACm3_orderSemi_le j hδ (hF.of_le (by exact_mod_cast hj))

/-- Graph node FL-A (LOC4 L.84–86): concatenating coordinate words
composes the corresponding within-domain differential operators. -/
theorem flACm3_word_append (S : Set (ℝ × ℝ)) (v w : List Bool)
    (f : ℝ × ℝ → ℝ) :
    flatWordDerivative S (v ++ w) f =
      flatWordDerivative S w (flatWordDerivative S v f) := by
  induction v generalizing f with
  | nil => rfl
  | cons c v ih => cases c <;> simp only [List.cons_append, flatWordDerivative, ih]

/-- Graph node FL-A (LOC4 L.84–86): a constant coordinate word is
the corresponding iterated within-domain coordinate operator. -/
theorem flACm3_word_replicate (S : Set (ℝ × ℝ)) (n : ℕ) (c : Bool)
    (f : ℝ × ℝ → ℝ) :
    flatWordDerivative S (List.replicate n c) f =
      (if c then flatDρ S else flatDt S)^[n] f := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih =>
    cases c <;> simp only [List.replicate_succ, flatWordDerivative,
      Bool.false_eq_true, ↓reduceIte, ih, Function.iterate_succ_apply]

/-- Graph node FL-A (GENERAL-THEORY L.1055): the explicit canonical
mixed derivative formula d_rho^a d_t^b, including every boundary point of Delta_J. -/
theorem flACm3_mixed_formula {F : ℝ → ℝ} {t₀ δ : ℝ} {m : ℕ} (hδ : 0 < δ)
    (hF : ContDiffOn ℝ m F (Icc t₀ (t₀ + δ))) (a b : ℕ) (hab : a + b ≤ m)
    (p : ℝ × ℝ) (hp : p ∈ flatTriangle t₀ δ) :
    ((flatDρ (flatTriangle t₀ δ))^[a]
      ((flatDt (flatTriangle t₀ δ))^[b] (fun q => flatA F q.2 q.1))) p =
      (1 / π) * ∫ s in (-1 : ℝ)..1,
        s ^ a * iteratedDerivWithin (a + b) F (Icc t₀ (t₀ + δ)) (p.2 + p.1 * s) *
          (1 - s ^ 2) ^ (-(1 / 2 : ℝ)) := by
  have hw : (List.replicate b false ++ List.replicate a true).length ≤ m := by
    simpa [Nat.add_comm] using hab
  have h := flACm3_word_formula hδ hF
    (List.replicate b false ++ List.replicate a true) hw p hp
  simpa [flACm3_word_append, flACm3_word_replicate, List.count_replicate, Nat.add_comm] using h

end CriticalCollapse.Flat
