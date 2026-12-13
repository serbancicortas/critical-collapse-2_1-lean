module

public import CriticalCollapse.Proofs.SideS3.S0Main
public import CriticalCollapse.Proofs.SideS3.S0ZeroWidth

/-! # Correct second-order estimates for the sideways EPD operator
Source: L.300–307 (GT-CT-S3p).
Coordinates are `(ρ,t)` and all partials are the frozen within-triangle partials.
-/

@[expose] public section
namespace CriticalCollapse.DsS3
open Real Set MeasureTheory intervalIntegral Filter Topology
  CriticalCollapse.Abel CriticalCollapse.SideS CriticalCollapse.SideS2
  CriticalCollapse.SideS3 CriticalCollapse.Loc4b

/-- Graph node GT-CT-S3p (L.307): integrating an affine radial majorant against
`s ds` gives the exact coefficients `1/2` and `1/3`. -/
lemma abs_avgI_one_le_affine {t₀ δ A B : ℝ} (hδ : 0 < δ)
    {H : ℝ × ℝ → ℝ} (hH : ContinuousOn H (sideTriangle t₀ δ))
    (hbound : ∀ q ∈ sideTriangle t₀ δ, |H q| ≤ A+B*q.1)
    {p : ℝ × ℝ} (hp : p ∈ sideTriangle t₀ δ) :
    |avgI 1 H p| ≤ A/2+B*p.1/3 := by
  have hstar := (sideTriangle_facts t₀ hδ).2.2.2.1
  have hi := intI hstar 1 hH hp
  have hpoly : IntervalIntegrable (fun s : ℝ => s*(A+B*(s*p.1))) volume 0 1 :=
    (by fun_prop : Continuous (fun s : ℝ => s*(A+B*(s*p.1)))).intervalIntegrable _ _
  have hb : (∫ s in (0:ℝ)..1, |s^1*H (scaleRho s p)|) ≤
      ∫ s in (0:ℝ)..1, s*(A+B*(s*p.1)) := by
    apply intervalIntegral.integral_mono_on zero_le_one hi.abs hpoly
    intro s hs
    rw [pow_one,abs_mul,abs_of_nonneg hs.1]
    exact mul_le_mul_of_nonneg_left (hbound _ (hstar p hp s hs)) hs.1
  calc
    |avgI 1 H p| ≤ ∫ s in (0:ℝ)..1, |s^1*H (scaleRho s p)| :=
      intervalIntegral.abs_integral_le_integral_abs zero_le_one
    _ ≤ ∫ s in (0:ℝ)..1, s*(A+B*(s*p.1)) := hb
    _ = A/2+B*p.1/3 := by
      have he : (fun s : ℝ => s*(A+B*(s*p.1))) =
          (fun s => s*A+s^2*(B*p.1)) := by funext s; ring
      rw [he,intervalIntegral.integral_add
        ((by fun_prop : Continuous (fun s : ℝ => s*A)).intervalIntegrable _ _)
        ((by fun_prop : Continuous (fun s : ℝ => s^2*(B*p.1))).intervalIntegrable _ _),
        intervalIntegral.integral_mul_const,intervalIntegral.integral_mul_const,
        integral_id,integral_pow]
      norm_num
      ring

/-- Graph node GT-CT-S3p (L.307): the regular quotient is bounded by the
radial average of the affine forcing bound and the S3a time bound. -/
theorem gtCtS3p_radialTrace_affine {t₀ δ A B : ℝ} (hδ : 0 < δ)
    {g : ℝ × ℝ → ℝ} (hg : ContDiffOn ℝ 1 g (sideTriangle t₀ δ))
    (hbound : ∀ q ∈ sideTriangle t₀ δ, |g q| ≤ A+B*q.1)
    {p : ℝ × ℝ} (hp : p ∈ sideTriangle t₀ δ) :
    |s0RadialTrace t₀ δ g p| ≤ A/2+
      (B/3+(4/9)*sideC0Norm t₀ δ (partialV (sideTriangle t₀ δ) g))*p.1 := by
  have hgt : ContinuousOn (partialV (sideTriangle t₀ δ) g) (sideTriangle t₀ δ) :=
    (hg.continuousOn_fderivWithin (uniqueDiffOn_sideTriangle hδ) (by norm_num)).clm_apply continuousOn_const
  have hb := abs_avgI_one_le_affine hδ
    (hg.continuousOn.add (continuousOn_sideST_triangle hgt hδ.le))
    (A := A) (B := B+(4/3)*sideC0Norm t₀ δ (partialV (sideTriangle t₀ δ) g))
    (fun q hq => by
      calc
        _ ≤ |g q|+|sideST (partialV (sideTriangle t₀ δ) g) q| := abs_add_le _ _
        _ ≤ (A+B*q.1)+(4/3)*q.1*sideC0Norm t₀ δ (partialV (sideTriangle t₀ δ) g) :=
          add_le_add (hbound q hq) (gtCtS3a_time hgt q hq).2
        _ = _ := by ring) hp
  change |s0RadialTrace t₀ δ g p| ≤ _ at hb
  convert hb using 1; ring

/-- The C¹ norm of: maximum of the sup norms
of the three coordinate partials of orders at most one, on the closed triangle. -/
noncomputable def sideC1Norm (t₀ δ : ℝ) (g : ℝ × ℝ → ℝ) : ℝ :=
  max (sideC0Norm t₀ δ g)
    (max (sideC0Norm t₀ δ (partialU (sideTriangle t₀ δ) g))
      (sideC0Norm t₀ δ (partialV (sideTriangle t₀ δ) g)))

/-- Graph node GT-CT-S3p (L.300–303): the quotient estimate has coefficients
`1/2` and `4/9`; the continuous quotient also obeys the same bound at Γ. -/
theorem gtCtS3p_radialQuotient {t₀ δ : ℝ} (hδ : 0 < δ)
    {g : ℝ × ℝ → ℝ} (hg : ContDiffOn ℝ 1 g (sideTriangle t₀ δ))
    {p : ℝ × ℝ} (hp : p ∈ sideTriangle t₀ δ) :
    |s0RadialTrace t₀ δ g p| ≤ (1/2)*sideC0Norm t₀ δ g+
      (4/9)*p.1*sideC0Norm t₀ δ (partialV (sideTriangle t₀ δ) g) ∧
    |partialU (sideTriangle t₀ δ) (sideS g) p/p.1| ≤ (1/2)*sideC0Norm t₀ δ g+
      (4/9)*p.1*sideC0Norm t₀ δ (partialV (sideTriangle t₀ δ) g) := by
  have hb := gtCtS3p_radialTrace_affine hδ hg (A := sideC0Norm t₀ δ g) (B := 0)
    (fun q hq => by simpa using abs_le_sideC0Norm hg.continuousOn hq) hp
  have hb' : |s0RadialTrace t₀ δ g p| ≤ (1/2)*sideC0Norm t₀ δ g+
      (4/9)*p.1*sideC0Norm t₀ δ (partialV (sideTriangle t₀ δ) g) := by
    convert hb using 1; ring
  refine ⟨hb',?_⟩
  rw [gtCtS0_radialTrace hδ hg hp]
  by_cases hr : p.1 = 0
  · simp only [hr,mul_zero,zero_mul,zero_div,abs_zero] at *
    exact (abs_nonneg _).trans hb'
  · simpa only [mul_div_cancel_left₀ _ hr] using hb'

/-- Graph node GT-CT-S3p (L.300–304): all four actual second partials obey
the corrected bounds, including both orders of the mixed partial. -/
theorem gtCtS3p_secondOrder {t₀ δ : ℝ} (hδ : 0 < δ)
    {g : ℝ × ℝ → ℝ} (hg : ContDiffOn ℝ 1 g (sideTriangle t₀ δ))
    {p : ℝ × ℝ} (hp : p ∈ sideTriangle t₀ δ) :
    |partialV (sideTriangle t₀ δ) (partialV (sideTriangle t₀ δ) (sideS g)) p| ≤
        (4/3)*p.1*sideC0Norm t₀ δ (partialV (sideTriangle t₀ δ) g) ∧
    |partialU (sideTriangle t₀ δ) (partialV (sideTriangle t₀ δ) (sideS g)) p| ≤
        (5/4)*p.1*sideC0Norm t₀ δ (partialV (sideTriangle t₀ δ) g) ∧
    |partialV (sideTriangle t₀ δ) (partialU (sideTriangle t₀ δ) (sideS g)) p| ≤
        (5/4)*p.1*sideC0Norm t₀ δ (partialV (sideTriangle t₀ δ) g) ∧
    |partialU (sideTriangle t₀ δ) (partialU (sideTriangle t₀ δ) (sideS g)) p| ≤
        (3/2)*sideC0Norm t₀ δ g+
          2*p.1*sideC0Norm t₀ δ (partialV (sideTriangle t₀ δ) g) := by
  have ht := gtCtS0_timeSecond_bounds hδ hg p hp
  have hc := partialV_partialU_comm (uniqueDiffOn_sideTriangle hδ)
    (subset_closure_interior_deltaJ t₀ hδ) (gtCtS0_C2 hδ hg) hp
  refine ⟨ht.1,ht.2,by rw [hc]; exact ht.2,?_⟩
  have hgt : ContinuousOn (partialV (sideTriangle t₀ δ) g) (sideTriangle t₀ δ) :=
    (hg.continuousOn_fderivWithin (uniqueDiffOn_sideTriangle hδ) (by norm_num)).clm_apply continuousOn_const
  have hg0 := abs_le_sideC0Norm hg.continuousOn hp
  have htrace := (gtCtS3p_radialQuotient hδ hg hp).1
  have hst := (gtCtS3a_time hgt p hp).2
  have hMt : 0 ≤ sideC0Norm t₀ δ (partialV (sideTriangle t₀ δ) g) :=
    (abs_nonneg _).trans (abs_le_sideC0Norm hgt hp)
  rw [gtCtS0_radialSecond_eq hδ hg hp,s0RadialSecond]
  have hab : |g p+sideST (partialV (sideTriangle t₀ δ) g) p-s0RadialTrace t₀ δ g p| ≤
      |g p|+|sideST (partialV (sideTriangle t₀ δ) g) p|+|s0RadialTrace t₀ δ g p| :=
    (abs_sub _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
  nlinarith [mul_nonneg hp.1 hMt]

/-- Graph node GT-CT-S3p (L.305–307): when `|g| ≤ Bρ`, every second
coordinate partial is bounded by `(2B+2‖g‖C¹)ρ` on the whole closed triangle. -/
theorem gtCtS3p_vanishing {t₀ δ B : ℝ} (hδ : 0 < δ)
    {g : ℝ × ℝ → ℝ} (hg : ContDiffOn ℝ 1 g (sideTriangle t₀ δ))
    (hB : ∀ q ∈ sideTriangle t₀ δ, |g q| ≤ B*q.1)
    {p : ℝ × ℝ} (hp : p ∈ sideTriangle t₀ δ) :
    |partialV (sideTriangle t₀ δ) (partialV (sideTriangle t₀ δ) (sideS g)) p| ≤
        (2*B+2*sideC1Norm t₀ δ g)*p.1 ∧
    |partialU (sideTriangle t₀ δ) (partialV (sideTriangle t₀ δ) (sideS g)) p| ≤
        (2*B+2*sideC1Norm t₀ δ g)*p.1 ∧
    |partialV (sideTriangle t₀ δ) (partialU (sideTriangle t₀ δ) (sideS g)) p| ≤
        (2*B+2*sideC1Norm t₀ δ g)*p.1 ∧
    |partialU (sideTriangle t₀ δ) (partialU (sideTriangle t₀ δ) (sideS g)) p| ≤
        (2*B+2*sideC1Norm t₀ δ g)*p.1 := by
  have hB0 : 0 ≤ B := by
    have hq : (δ/4,t₀+δ/2) ∈ sideTriangle t₀ δ :=
      ⟨by positivity,by linarith,by linarith,by linarith⟩
    have h := (abs_nonneg _).trans (hB _ hq)
    nlinarith
  have hgt : ContinuousOn (partialV (sideTriangle t₀ δ) g) (sideTriangle t₀ δ) :=
    (hg.continuousOn_fderivWithin (uniqueDiffOn_sideTriangle hδ) (by norm_num)).clm_apply continuousOn_const
  have hMt : 0 ≤ sideC0Norm t₀ δ (partialV (sideTriangle t₀ δ) g) :=
    (abs_nonneg _).trans (abs_le_sideC0Norm hgt hp)
  have hM : sideC0Norm t₀ δ (partialV (sideTriangle t₀ δ) g) ≤ sideC1Norm t₀ δ g :=
    (le_max_right _ _).trans (le_max_right _ _)
  have ht := gtCtS0_timeSecond_bounds hδ hg p hp
  have hc := partialV_partialU_comm (uniqueDiffOn_sideTriangle hδ)
    (subset_closure_interior_deltaJ t₀ hδ) (gtCtS0_C2 hδ hg) hp
  have htr := gtCtS3p_radialTrace_affine hδ hg (A := 0) (B := B)
    (fun q hq => by simpa using hB q hq) hp
  have hst := (gtCtS3a_time hgt p hp).2
  have hbp := hB p hp
  have hrr : |partialU (sideTriangle t₀ δ) (partialU (sideTriangle t₀ δ) (sideS g)) p| ≤
      (2*B+2*sideC1Norm t₀ δ g)*p.1 := by
    rw [gtCtS0_radialSecond_eq hδ hg hp,s0RadialSecond]
    have hab : |g p+sideST (partialV (sideTriangle t₀ δ) g) p-s0RadialTrace t₀ δ g p| ≤
        |g p|+|sideST (partialV (sideTriangle t₀ δ) g) p|+|s0RadialTrace t₀ δ g p| :=
      (abs_sub _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
    nlinarith [mul_nonneg hp.1 hB0,mul_nonneg hp.1 hMt,mul_le_mul_of_nonneg_right hM hp.1]
  refine ⟨?_,?_,?_,hrr⟩
  · nlinarith [mul_nonneg hp.1 hB0,mul_nonneg hp.1 hMt,mul_le_mul_of_nonneg_right hM hp.1]
  · nlinarith [mul_nonneg hp.1 hB0,mul_nonneg hp.1 hMt,mul_le_mul_of_nonneg_right hM hp.1]
  · rw [hc]
    nlinarith [mul_nonneg hp.1 hB0,mul_nonneg hp.1 hMt,mul_le_mul_of_nonneg_right hM hp.1]

/-- Graph node GT-CT-S3p: the complete
corrected second-order estimate, including its quotient clause and optional
vanishing improvement. Only C¹ source data are assumed. The zero-width case
also holds, because all frozen partials on a singleton vanish. -/
theorem gtCtS3p {t₀ δ : ℝ} {g : ℝ × ℝ → ℝ}
    (hg : ContDiffOn ℝ 1 g (sideTriangle t₀ δ)) :
    ∀ p ∈ sideTriangle t₀ δ,
      (|partialV (sideTriangle t₀ δ) (partialV (sideTriangle t₀ δ) (sideS g)) p| ≤
          (4/3)*p.1*sideC0Norm t₀ δ (partialV (sideTriangle t₀ δ) g) ∧
       |partialU (sideTriangle t₀ δ) (partialV (sideTriangle t₀ δ) (sideS g)) p| ≤
          (5/4)*p.1*sideC0Norm t₀ δ (partialV (sideTriangle t₀ δ) g) ∧
       |partialV (sideTriangle t₀ δ) (partialU (sideTriangle t₀ δ) (sideS g)) p| ≤
          (5/4)*p.1*sideC0Norm t₀ δ (partialV (sideTriangle t₀ δ) g) ∧
       |partialU (sideTriangle t₀ δ) (partialU (sideTriangle t₀ δ) (sideS g)) p| ≤
          (3/2)*sideC0Norm t₀ δ g+2*p.1*sideC0Norm t₀ δ (partialV (sideTriangle t₀ δ) g)) ∧
      (|partialU (sideTriangle t₀ δ) (sideS g) p/p.1| ≤
          (1/2)*sideC0Norm t₀ δ g+(4/9)*p.1*sideC0Norm t₀ δ (partialV (sideTriangle t₀ δ) g)) ∧
      (∀ B : ℝ, (∀ q ∈ sideTriangle t₀ δ, |g q| ≤ B*q.1) →
        |partialV (sideTriangle t₀ δ) (partialV (sideTriangle t₀ δ) (sideS g)) p| ≤
            (2*B+2*sideC1Norm t₀ δ g)*p.1 ∧
        |partialU (sideTriangle t₀ δ) (partialV (sideTriangle t₀ δ) (sideS g)) p| ≤
            (2*B+2*sideC1Norm t₀ δ g)*p.1 ∧
        |partialV (sideTriangle t₀ δ) (partialU (sideTriangle t₀ δ) (sideS g)) p| ≤
            (2*B+2*sideC1Norm t₀ δ g)*p.1 ∧
        |partialU (sideTriangle t₀ δ) (partialU (sideTriangle t₀ δ) (sideS g)) p| ≤
            (2*B+2*sideC1Norm t₀ δ g)*p.1) := by
  intro p hp
  by_cases hδ : 0 < δ
  · exact ⟨gtCtS3p_secondOrder hδ hg hp,(gtCtS3p_radialQuotient hδ hg hp).2,
      fun B hB => gtCtS3p_vanishing hδ hg hB hp⟩
  · have hδ0 : δ = 0 := by linarith [hp.1,hp.2.1]
    subst δ
    have hp0 : p = (0,t₀) := by simpa only [sideTriangle_zeroWidth,mem_singleton_iff] using hp
    subst p
    have ha : ¬AccPt ((0:ℝ),t₀) (𝓟 {((0:ℝ),t₀)}) :=
      fun h => (finite_singleton ((0:ℝ),t₀)).not_infinite (Set.Infinite.of_accPt h)
    have hfd (f : ℝ × ℝ → ℝ) : fderivWithin ℝ f (sideTriangle t₀ 0) (0,t₀) = 0 := by
      rw [sideTriangle_zeroWidth,fderivWithin_zero_of_not_accPt ha]
    have hn : 0 ≤ sideC0Norm t₀ 0 g :=
      (abs_nonneg _).trans (abs_le_sideC0Norm hg.continuousOn hp)
    simp only [partialU,partialV,hfd,zero_apply,abs_zero,mul_zero,zero_mul,
      zero_div,add_zero,le_refl,true_and,and_true,implies_true]
    exact ⟨by positivity,by positivity⟩

end CriticalCollapse.DsS3
