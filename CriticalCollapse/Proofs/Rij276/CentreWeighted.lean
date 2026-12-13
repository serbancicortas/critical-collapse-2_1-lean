module

public import CriticalCollapse.Proofs.Rij276.SqrtCalculus
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.DistLEIntegral

@[expose] public section
namespace CriticalCollapse.Rij276
open Set Filter Topology DoubleNull

/-- Graph node RR-63A-C1, centre limit in clause 6.4
(RR-63A-CLOSE L194,L216): sqrt(r) f has zero within-domain derivative
where r=f=0, using only continuity of r and differentiability of f.
Thus the singular sqrt factor requires no differentiable extension. -/
theorem sqrtProduct_hasFDerivWithinAt_zero {D : Set (ℝ × ℝ)} {r f : ℝ × ℝ → ℝ}
    {p : ℝ × ℝ} (hr : ContinuousWithinAt r D p)
    (hf : DifferentiableWithinAt ℝ f D p) (hr0 : r p = 0) (hf0 : f p = 0) :
    HasFDerivWithinAt (fun q => Real.sqrt (r q)*f q) (0 : (ℝ × ℝ) →L[ℝ] ℝ) D p := by
  have hs : Tendsto (fun q => Real.sqrt (r q)) (𝓝[D] p) (𝓝 0) := by
    simpa only [hr0,Real.sqrt_zero] using hr.sqrt.tendsto
  have hlo : (fun q => Real.sqrt (r q)) =o[𝓝[D] p] (fun _ => (1:ℝ)) :=
    (Asymptotics.isLittleO_one_iff ℝ).2 hs
  have hbig : f =O[𝓝[D] p] (fun q => q-p) := by
    simpa only [hf0,sub_zero] using hf.isBigO_sub
  have hprod := hlo.smul_isBigO hbig
  apply HasFDerivWithinAt.of_isLittleO
  simpa only [hr0,hf0,Real.sqrt_zero,zero_mul,zero_apply,
    sub_zero,smul_eq_mul,one_smul] using hprod

/-- Graph node RR-63A-C1, centre-limit majorant (RR-63A-CLOSE
L194,L216): the formal first derivative of sqrt(r) f is bounded by
sqrt(r) times a nonsingular coefficient when |f|<=A r. -/
theorem sqrtProduct_expr_bound {R f a b A B : ℝ} (hR : 0 ≤ R)
    (_hA : 0 ≤ A) (hB : 0 ≤ B) (hf : |f| ≤ A*R) (ha : |a| ≤ B) :
    |Real.sqrt R*b+a*f/(2*Real.sqrt R)| ≤ Real.sqrt R*(|b|+B*A/2) := by
  by_cases hz : R = 0
  · simp only [hz,Real.sqrt_zero,zero_mul,mul_zero,div_zero,add_zero,abs_zero,le_refl]
  have hS : 0 < Real.sqrt R := Real.sqrt_pos.mpr (lt_of_le_of_ne hR (Ne.symm hz))
  have hsq := Real.sq_sqrt hR
  have hprod := mul_le_mul ha hf (abs_nonneg f) hB
  have hdiv : |a*f/(2*Real.sqrt R)| ≤ (B*A/2)*Real.sqrt R := by
    rw [abs_div,abs_mul,abs_of_pos (by positivity : 0 < 2*Real.sqrt R)]
    apply (div_le_iff₀ (by positivity : 0 < 2*Real.sqrt R)).2
    calc
      _ ≤ B*(A*R) := hprod
      _ = B*A*(Real.sqrt R)^2 := by rw [hsq]; ring
      _ = ((B*A/2)*Real.sqrt R)*(2*Real.sqrt R) := by ring
  have hh := abs_add_le (Real.sqrt R*b) (a*f/(2*Real.sqrt R))
  rw [abs_mul,abs_of_nonneg (Real.sqrt_nonneg R)] at hh
  nlinarith only [hh,hdiv]

/-- Graph node RR-63A-C1, centre limit in clause 6.4
(RR-63A-CLOSE L194,L216): the source derivative expression is continuous
on a closed null segment, including its zero-radius endpoint. The C0
estimate removes the apparent division by sqrt(r). -/
theorem sqrtProduct_expr_continuousOn {S : Set ℝ} {r f a b : ℝ → ℝ} {A B : ℝ}
    (hr : ContinuousOn r S) (hf : ContinuousOn f S) (ha : ContinuousOn a S)
    (hb : ContinuousOn b S) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hrpos : ∀ t ∈ S, 0 ≤ r t) (hfab : ∀ t ∈ S, |f t| ≤ A*r t)
    (hab : ∀ t ∈ S, |a t| ≤ B) :
    ContinuousOn (fun t => Real.sqrt (r t)*b t+a t*f t/(2*Real.sqrt (r t))) S := by
  intro t ht
  by_cases hz : r t = 0
  · have hlim : Tendsto (fun s => Real.sqrt (r s)*(|b s|+B*A/2)) (𝓝[S] t) (𝓝 0) := by
      simpa only [Pi.mul_def,Pi.add_def,hz,Real.sqrt_zero,zero_mul] using
        ((hr t ht).sqrt.mul ((hb t ht).abs.add
          (continuousWithinAt_const (b := B*A/2)))).tendsto
    have hbound : ∀ᶠ s in 𝓝[S] t,
        ‖Real.sqrt (r s)*b s+a s*f s/(2*Real.sqrt (r s))‖ ≤
          Real.sqrt (r s)*(|b s|+B*A/2) := by
      filter_upwards [self_mem_nhdsWithin] with s hs
      exact sqrtProduct_expr_bound (hrpos s hs) hA hB (hfab s hs) (hab s hs)
    have hh := squeeze_zero_norm' hbound hlim
    change Tendsto _ _ _
    simpa only [hz,Real.sqrt_zero,zero_mul,mul_zero,div_zero,add_zero] using hh
  · exact ((hr t ht).sqrt.mul (hb t ht)).add
      (((ha t ht).mul (hf t ht)).div ((hr t ht).sqrt.const_mul 2)
        (mul_ne_zero (by norm_num) (Real.sqrt_ne_zero'.mpr (lt_of_le_of_ne (hrpos t ht) (Ne.symm hz)))))


/-- Graph node RR-63A-C1, first weighted derivative (RR-63A-CLOSE
L224–226): the exact incoming product formula holds at the centre as
well as away from it; its centre derivative follows from the preceding
zero-derivative lemma, without differentiating sqrt at zero. -/
theorem sqrtProduct_partialU {D : Set (ℝ × ℝ)} {r f : ℝ × ℝ → ℝ}
    (hD : UniqueDiffOn ℝ D) (hr : ContDiffOn ℝ 1 r D)
    (hf : ContDiffOn ℝ 1 f D) {p : ℝ × ℝ} (hp : p ∈ D)
    (hz : r p = 0 → f p = 0) :
    partialU D (fun q => Real.sqrt (r q)*f q) p =
      Real.sqrt (r p)*partialU D f p+partialU D r p*f p/(2*Real.sqrt (r p)) := by
  have dr := hr.differentiableOn one_ne_zero p hp
  have df := hf.differentiableOn one_ne_zero p hp
  by_cases hn : r p = 0
  · have hd := sqrtProduct_hasFDerivWithinAt_zero (hr.continuousOn p hp) df hn (hz hn)
    rw [partialU_eq_of_hasFDerivWithinAt hd (hD p hp)]
    simp only [hn,Real.sqrt_zero,zero_mul,mul_zero,div_zero,add_zero,zero_apply]
  · rw [partialU_mul (hD p hp) (dr.sqrt hn) df,partialU_sqrt (hD p hp) dr hn]
    ring

/-- Graph node RR-63A-C1, first weighted derivative (RR-63A-CLOSE
L224–226): the exact outgoing product formula, including its centre value. -/
theorem sqrtProduct_partialV {D : Set (ℝ × ℝ)} {r f : ℝ × ℝ → ℝ}
    (hD : UniqueDiffOn ℝ D) (hr : ContDiffOn ℝ 1 r D)
    (hf : ContDiffOn ℝ 1 f D) {p : ℝ × ℝ} (hp : p ∈ D)
    (hz : r p = 0 → f p = 0) :
    partialV D (fun q => Real.sqrt (r q)*f q) p =
      Real.sqrt (r p)*partialV D f p+partialV D r p*f p/(2*Real.sqrt (r p)) := by
  have dr := hr.differentiableOn one_ne_zero p hp
  have df := hf.differentiableOn one_ne_zero p hp
  by_cases hn : r p = 0
  · have hd := sqrtProduct_hasFDerivWithinAt_zero (hr.continuousOn p hp) df hn (hz hn)
    rw [partialV_eq_of_hasFDerivWithinAt hd (hD p hp)]
    simp only [hn,Real.sqrt_zero,zero_mul,mul_zero,div_zero,add_zero,zero_apply]
  · rw [partialV_mul (hD p hp) (dr.sqrt hn) df,partialV_sqrt (hD p hp) dr hn]
    ring

/-- Graph node RR-63A-C1, off-centre calculus for clause 6.4
(RR-63A-CLOSE L216–222): both first within-domain derivatives of
sqrt(r) f are differentiable at every positive-radius point. -/
theorem sqrtProduct_partials_differentiable {D : Set (ℝ × ℝ)} {r f : ℝ × ℝ → ℝ}
    (hD : UniqueDiffOn ℝ D) (hr : ContDiffOn ℝ 2 r D)
    (hf : ContDiffOn ℝ 2 f D) {p : ℝ × ℝ} (hp : p ∈ D) (hrp : 0 < r p) :
    DifferentiableWithinAt ℝ (partialU D (fun q => Real.sqrt (r q)*f q)) D p ∧
    DifferentiableWithinAt ℝ (partialV D (fun q => Real.sqrt (r q)*f q)) D p := by
  have hw : ContDiffWithinAt ℝ 2 (fun q => Real.sqrt (r q)*f q) D p :=
    ((hr p hp).sqrt hrp.ne').mul (hf p hp)
  exact ⟨(hw.fderivWithin_right_apply (k := fun _ => ((1:ℝ),0))
      (m := 1) contDiffWithinAt_const hD (by norm_num) hp).differentiableWithinAt one_ne_zero,
    (hw.fderivWithin_right_apply (k := fun _ => ((0:ℝ),1))
      (m := 1) contDiffWithinAt_const hD (by norm_num) hp).differentiableWithinAt one_ne_zero⟩


/-- Graph node RR-63A-C1, local Schwarz step (RR-63A-CLOSE L220):
pointwise within-domain C² regularity suffices to commute the weighted
mixed derivatives. No C² assertion for sqrt(r) on Gamma is required. -/
theorem partialUV_comm_withinAt {D : Set (ℝ × ℝ)} {f : ℝ × ℝ → ℝ}
    (hD : UniqueDiffOn ℝ D) {p : ℝ × ℝ} (hp : p ∈ D)
    (hf : ContDiffWithinAt ℝ 2 f D p) (hpi : p ∈ closure (interior D)) :
    partialU D (partialV D f) p = partialV D (partialU D f) p := by
  have hd := (hf.fderivWithin_right hD (m := 1) (by norm_num) hp).differentiableWithinAt one_ne_zero
  have he (a b : ℝ × ℝ) :
      fderivWithin ℝ (fun q => fderivWithin ℝ f D q b) D p a =
        fderivWithin ℝ (fderivWithin ℝ f D) D p a b := by
    rw [fderivWithin_clm_apply (hD p hp) hd (differentiableWithinAt_const (c := b))]
    simp
  change fderivWithin ℝ (fun q => fderivWithin ℝ f D q (0,1)) D p (1,0) =
    fderivWithin ℝ (fun q => fderivWithin ℝ f D q (1,0)) D p (0,1)
  rw [he,he]
  exact hf.isSymmSndFDerivWithinAt (by norm_num) hD hpi hp _ _

end CriticalCollapse.Rij276
