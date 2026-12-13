module

public import Mathlib
public import CriticalCollapse.Proofs.DoubleNull.Calculus

@[expose] public section

namespace CriticalCollapse
namespace P52PEN2

open MeasureTheory

/-- Graph node P52P-EN: pointwise outgoing
energy identity from the commuted wave equation. -/
theorem enV_pointwise {a b psiU psiV psiUV forcing : ℝ}
    (heq : 2 * psiUV + a * psiV + b * psiU = forcing) :
    2 * psiV * psiUV = psiV * (forcing - a * psiV - b * psiU) := by
  have hsolve : 2 * psiUV = forcing - a * psiV - b * psiU := by linarith
  calc
    2 * psiV * psiUV = psiV * (2 * psiUV) := by ring
    _ = psiV * (forcing - a * psiV - b * psiU) := by rw [hsolve]

/-- Graph node P52P-EN: pointwise incoming
energy identity from the same commuted wave equation. -/
theorem enU_pointwise {a b psiU psiV psiUV forcing : ℝ}
    (heq : 2 * psiUV + a * psiV + b * psiU = forcing) :
    2 * psiU * psiUV = psiU * (forcing - a * psiV - b * psiU) := by
  have hsolve : 2 * psiUV = forcing - a * psiV - b * psiU := by linarith
  calc
    2 * psiU * psiUV = psiU * (2 * psiUV) := by ring
    _ = psiU * (forcing - a * psiV - b * psiU) := by rw [hsolve]

/-- Graph node P52P-EN: quadratic Young
estimate for either energy identity and its positive coefficient `c`. -/
theorem weighted_young {c x y : ℝ} (hc : 0 < c) :
    2 * |x * y| ≤ c * x ^ 2 + c⁻¹ * y ^ 2 := by
  rw [abs_mul]
  have hsq : 0 ≤ (c * |x| - |y|) ^ 2 := sq_nonneg _
  have hci : c * c⁻¹ = 1 := mul_inv_cancel₀ (ne_of_gt hc)
  have hx : |x| ^ 2 = x ^ 2 := sq_abs x
  have hy : |y| ^ 2 = y ^ 2 := sq_abs y
  by_contra hnot
  have hbad : 2 * (|x| * |y|) > c * x ^ 2 + c⁻¹ * y ^ 2 := lt_of_not_ge hnot
  have hbadmul := mul_lt_mul_of_pos_left hbad hc
  have hyci : c * c⁻¹ * y ^ 2 = y ^ 2 := by rw [hci, one_mul]
  have hx' : c ^ 2 * |x| ^ 2 = c ^ 2 * x ^ 2 := congrArg (fun z => c ^ 2 * z) hx
  have hy' : |y| ^ 2 = y ^ 2 := hy
  nlinarith [hsq, hyci, hx', hy']

/-- Graph node P52P-EN: elementary outgoing
flux integral following the (L1) pointwise bound. -/
theorem integral_square_id (V : ℝ) :
    ∫ t in (0:ℝ)..V, t ^ 2 = V ^ 3 / 3 := by
  have hderiv : ∀ t ∈ Set.uIcc (0:ℝ) V,
      HasDerivAt (fun x : ℝ => x ^ 3 / 3) (t ^ 2) t := by
    intro t ht
    convert (hasDerivAt_pow 3 t).div_const 3 using 1
    norm_num
  have hint : IntervalIntegrable (fun t : ℝ => t ^ 2) volume 0 V :=
    (continuous_id.pow 2).intervalIntegrable _ _
  calc
    ∫ t in (0:ℝ)..V, t ^ 2 = V ^ 3 / 3 - (0 ^ 3 / 3) :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
    _ = V ^ 3 / 3 := by norm_num

/-- Graph node P52P-EN: integrated (L1)
flux bound, where `R` is the source weight `|u_*|^((k+1)β)`. -/
theorem outgoing_flux_bound {f : ℝ → ℝ} {V C R : ℝ}
    (hV : 0 ≤ V) (hC : 0 ≤ C) (hR : 0 ≤ R)
    (hf : ContinuousOn f (Set.Icc (0:ℝ) V))
    (hpoint : ∀ t ∈ Set.Icc (0:ℝ) V, |f t| ≤ C * t * R) :
    ∫ t in (0:ℝ)..V, f t ^ 2 ≤ C ^ 2 / 3 * V ^ 3 * R ^ 2 := by
  have hbound : ∀ t ∈ Set.Icc (0:ℝ) V, f t ^ 2 ≤ (C * t * R) ^ 2 := by
    intro t ht
    have htpos : 0 ≤ t := ht.1
    have hnonneg : 0 ≤ C * t * R := mul_nonneg (mul_nonneg hC htpos) hR
    have habs := hpoint t ht
    rw [← sq_abs]
    exact (sq_le_sq₀ (abs_nonneg _) hnonneg).2 habs
  have hleft : IntervalIntegrable (fun t : ℝ => f t ^ 2) volume 0 V :=
    (hf.pow 2).intervalIntegrable_of_Icc hV
  have hcont : Continuous fun t : ℝ => (C * t * R) ^ 2 := by fun_prop
  have hright : IntervalIntegrable (fun t : ℝ => (C * t * R) ^ 2) volume 0 V :=
    hcont.intervalIntegrable _ _
  have hmono := intervalIntegral.integral_mono_on hV hleft hright hbound
  calc
    ∫ t in (0:ℝ)..V, f t ^ 2 ≤ ∫ t in (0:ℝ)..V, (C * t * R) ^ 2 := hmono
    _ = (C * R) ^ 2 * (V ^ 3 / 3) := by
      rw [show (fun t : ℝ => (C * t * R) ^ 2) = fun t => (C * R) ^ 2 * t ^ 2 by
        funext t
        ring]
      rw [intervalIntegral.integral_const_mul, integral_square_id]
    _ = C ^ 2 / 3 * V ^ 3 * R ^ 2 := by ring


open Set

/-- P52P-EN: the closed integration rectangle. -/
def rectangle (u uStar V : ℝ) : Set (ℝ × ℝ) := Icc u uStar ×ˢ Icc 0 V

/-- P52P-EN: the unoriented area integral
on the source rectangle; all applications have u <= uStar and V >= 0. -/
noncomputable def bulk (u uStar V : ℝ) (f : ℝ × ℝ → ℝ) : ℝ :=
  ∫ p in rectangle u uStar V, f p

/-- P52P-EN: a continuous first-derivative
jet of the commuted scalar, its common continuous mixed derivative, continuous
coefficients and forcing, and the commuted wave equation. The two derivative
fields are the source's du psi_i and dV psi_i; only their transverse slice
 derivatives are required, including one-sided derivatives at the boundary.
This carrier also permits any curl-free first-order jet, a stronger analytic
scope than jets arising from a scalar field. -/
structure ClassicalWaveJet (u uStar V : ℝ) where
  du : ℝ × ℝ → ℝ
  dv : ℝ × ℝ → ℝ
  mixed : ℝ × ℝ → ℝ
  a : ℝ × ℝ → ℝ
  b : ℝ × ℝ → ℝ
  forcing : ℝ × ℝ → ℝ
  du_cont : ContinuousOn du (rectangle u uStar V)
  dv_cont : ContinuousOn dv (rectangle u uStar V)
  mixed_cont : ContinuousOn mixed (rectangle u uStar V)
  a_cont : ContinuousOn a (rectangle u uStar V)
  b_cont : ContinuousOn b (rectangle u uStar V)
  forcing_cont : ContinuousOn forcing (rectangle u uStar V)
  dv_deriv : ∀ p ∈ rectangle u uStar V,
    HasDerivWithinAt (fun t => dv (t, p.2)) (mixed p) (Icc u uStar) p.1
  du_deriv : ∀ p ∈ rectangle u uStar V,
    HasDerivWithinAt (fun s => du (p.1, s)) (mixed p) (Icc 0 V) p.2
  wave : ∀ p ∈ rectangle u uStar V,
    2 * mixed p + a p * dv p + b p * du p = forcing p

/-- Auxiliary for P52P-EN (L.269-L.284): continuous bulk integrands are integrable. -/
theorem bulk_integrable {u uStar V : ℝ} {f : ℝ × ℝ → ℝ}
    (hf : ContinuousOn f (rectangle u uStar V)) :
    IntegrableOn f (rectangle u uStar V) :=
  hf.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)

/-- Auxiliary for P52P-EN (L.269-L.284): bulk integration preserves inequalities. -/
theorem bulk_mono {u uStar V : ℝ} {f g : ℝ × ℝ → ℝ}
    (hf : ContinuousOn f (rectangle u uStar V))
    (hg : ContinuousOn g (rectangle u uStar V))
    (h : ∀ p ∈ rectangle u uStar V, f p ≤ g p) :
    bulk u uStar V f ≤ bulk u uStar V g := by
  exact setIntegral_mono_on (bulk_integrable hf) (bulk_integrable hg)
    (measurableSet_Icc.prod measurableSet_Icc) h

/-- Auxiliary for P52P-EN (L.269-L.284): additivity of the area integral. -/
theorem bulk_add {u uStar V : ℝ} {f g : ℝ × ℝ → ℝ}
    (hf : ContinuousOn f (rectangle u uStar V))
    (hg : ContinuousOn g (rectangle u uStar V)) :
    bulk u uStar V (fun p => f p + g p) = bulk u uStar V f + bulk u uStar V g :=
  integral_add (bulk_integrable hf) (bulk_integrable hg)

/-- Auxiliary for P52P-EN (L.269-L.284): homogeneity of the area integral. -/
theorem bulk_const_mul (u uStar V c : ℝ) (f : ℝ × ℝ → ℝ) :
    bulk u uStar V (fun p => c * f p) = c * bulk u uStar V f := by
  exact integral_const_mul c f

/-- Auxiliary for P52P-EN (L.269-L.284): Fubini with u integrated first. -/
theorem bulk_eq_vu {u uStar V : ℝ} {f : ℝ × ℝ → ℝ}
    (hf : ContinuousOn f (rectangle u uStar V)) :
    bulk u uStar V f = ∫ s in Icc 0 V, ∫ t in Icc u uStar, f (t, s) := by
  have hi : IntegrableOn f (Icc u uStar ×ˢ Icc 0 V) (volume.prod volume) := by
    simpa [rectangle, Measure.volume_eq_prod] using bulk_integrable hf
  change (∫ p in Icc u uStar ×ˢ Icc 0 V, f p) = _
  rw [Measure.volume_eq_prod]
  rw [setIntegral_prod f hi]
  apply integral_integral_swap
  change Integrable f ((volume.restrict (Icc u uStar)).prod (volume.restrict (Icc 0 V)))
  rw [Measure.prod_restrict]
  exact hi

/-- Auxiliary for P52P-EN (L.279-L.284): Fubini with V integrated first. -/
theorem bulk_eq_uv {u uStar V : ℝ} {f : ℝ × ℝ → ℝ}
    (hf : ContinuousOn f (rectangle u uStar V)) :
    bulk u uStar V f = ∫ t in Icc u uStar, ∫ s in Icc 0 V, f (t, s) := by
  have hi : IntegrableOn f (Icc u uStar ×ˢ Icc 0 V) (volume.prod volume) := by
    simpa [rectangle, Measure.volume_eq_prod] using bulk_integrable hf
  change (∫ p in Icc u uStar ×ˢ Icc 0 V, f p) = _
  rw [Measure.volume_eq_prod]
  exact setIntegral_prod f hi

/-- Auxiliary for P52P-EN (L.269-L.284): FTC uses one-sided slice derivatives. -/
theorem integral_square_deriv {f g : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hf : ContinuousOn f (Icc a b)) (hg : ContinuousOn g (Icc a b))
    (hd : ∀ t ∈ Icc a b, HasDerivWithinAt f (g t) (Icc a b) t) :
    (∫ t in Icc a b, 2 * f t * g t) = f b ^ 2 - f a ^ 2 := by
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hab]
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab (hf.pow 2)
  · intro t ht
    have hh := (hd t ⟨ht.1.le, ht.2.le⟩).hasDerivAt (Icc_mem_nhds ht.1 ht.2)
    convert hh.pow 2 using 1; simp
  · exact ((continuousOn_const.mul hf).mul hg).intervalIntegrable_of_Icc hab

/-- Graph node P52P-EN (L.269-L.271): the exact outgoing boundary difference,
with the outgoing flux retained. -/
theorem enV_boundary {u uStar V : ℝ} (J : ClassicalWaveJet u uStar V)
    (hu : u ≤ uStar) :
    bulk u uStar V (fun p => 2 * J.dv p * J.mixed p) =
      (∫ s in Icc 0 V, J.dv (uStar, s) ^ 2) -
        ∫ s in Icc 0 V, J.dv (u, s) ^ 2 := by
  rw [bulk_eq_vu (f := fun p => 2 * J.dv p * J.mixed p)
    ((continuousOn_const.mul J.dv_cont).mul J.mixed_cont)]
  have hslice (t) (ht : t ∈ Icc u uStar) :
      ContinuousOn (fun s => J.dv (t, s) ^ 2) (Icc 0 V) :=
    (J.dv_cont.comp (continuous_const.prodMk continuous_id).continuousOn
      (fun s hs => ⟨ht, hs⟩)).pow 2
  rw [← integral_sub (hslice uStar ⟨hu, le_rfl⟩).integrableOn_Icc
    (hslice u ⟨le_rfl, hu⟩).integrableOn_Icc]
  apply setIntegral_congr_fun measurableSet_Icc
  intro s hs
  apply integral_square_deriv hu
  · exact J.dv_cont.comp (continuous_id.prodMk continuous_const).continuousOn
      (fun t ht => ⟨ht, hs⟩)
  · exact J.mixed_cont.comp (continuous_id.prodMk continuous_const).continuousOn
      (fun t ht => ⟨ht, hs⟩)
  · intro t ht
    exact J.dv_deriv (t, s) ⟨ht, hs⟩


/-- Auxiliary for P52P-EN (L.274-L.277): the outgoing pointwise Young
estimate with the precise theta powers, before rewriting the radial weight. -/
theorem enV_young {a b x y m F theta t B : ℝ}
    (htheta : 0 < theta) (ht : 0 < t) (hB : 0 ≤ B)
    (ha : a ≤ -(theta / t)) (hb : |b| ≤ theta⁻¹ * B)
    (heq : 2 * m + a * y + b * x = F) :
    theta / (2 * t) * y ^ 2 ≤ 2 * y * m +
      theta⁻¹ ^ 3 * t * B ^ 2 * x ^ 2 + theta⁻¹ * t * F ^ 2 := by
  have hw := weighted_young (x := y) (y := b * x - F) (div_pos htheta ht)
  rw [inv_div] at hw
  have hsq : (b * x - F) ^ 2 ≤ 2 * b ^ 2 * x ^ 2 + 2 * F ^ 2 := by
    nlinarith [sq_nonneg (b * x + F)]
  have hsq' := mul_le_mul_of_nonneg_left hsq (div_nonneg ht.le htheta.le)
  have hya := mul_le_mul_of_nonneg_right ha (sq_nonneg y)
  have habs : (b * x - F) * y ≤ |y * (b * x - F)| := by
    simpa [mul_comm] using le_abs_self (y * (b * x - F))
  have hhalf : theta / (2 * t) = (theta / t) / 2 := by ring
  have hfirst : theta / (2 * t) * y ^ 2 ≤
      2 * y * m + (t / theta) * (b ^ 2 * x ^ 2 + F ^ 2) := by
    rw [hhalf]
    have he := congrArg (fun z => z * y) heq
    nlinarith [he]
  have hb2 : b ^ 2 ≤ (theta⁻¹ * B) ^ 2 := by
    rw [← sq_abs]
    exact (sq_le_sq₀ (abs_nonneg b) (mul_nonneg (inv_nonneg.2 htheta.le) hB)).2 hb
  have hbound : (t / theta) * (b ^ 2 * x ^ 2 + F ^ 2) ≤
      (t / theta) * ((theta⁻¹ * B) ^ 2 * x ^ 2 + F ^ 2) := by
    apply mul_le_mul_of_nonneg_left _ (div_nonneg ht.le htheta.le)
    exact add_le_add (mul_le_mul_of_nonneg_right hb2 (sq_nonneg x)) le_rfl
  have halg : (t / theta) * ((theta⁻¹ * B) ^ 2 * x ^ 2 + F ^ 2) =
      theta⁻¹ ^ 3 * t * B ^ 2 * x ^ 2 + theta⁻¹ * t * F ^ 2 := by
    simp only [div_eq_mul_inv]
    ring
  rw [halg] at hbound
  linarith

/-- Auxiliary for P52P-EN (L.279-L.284): the incoming pointwise estimate
retains only the B boundary flux after the nonnegative b bulk is discarded. -/
theorem enU_abs {a b x y m F theta t : ℝ}
    (ht : 0 ≤ t) (hb : 0 ≤ b) (ha : t * |a| ≤ theta⁻¹)
    (heq : 2 * m + a * y + b * x = F) :
    t * (2 * x * m) ≤ theta⁻¹ * |x * y| + t * |F * x| := by
  have hcoef := mul_le_mul_of_nonneg_right ha (abs_nonneg (x * y))
  have hF := mul_le_mul_of_nonneg_left (le_abs_self (F * x)) ht
  have haTerm : -(a * y * x) ≤ |a| * |x * y| := by
    calc
      -(a * y * x) ≤ |-(a * y * x)| := le_abs_self _
      _ = |a| * |x * y| := by rw [abs_neg, abs_mul, abs_mul, abs_mul]; ring
  have haTerm' := mul_le_mul_of_nonneg_left haTerm ht
  have hgood : 0 ≤ t * b * x ^ 2 := mul_nonneg (mul_nonneg ht hb) (sq_nonneg x)
  have he := congrArg (fun z => t * x * z) heq
  nlinarith [he]

/-- Graph node P52P-EN (L.279-L.284): the exact incoming boundary difference
has a B term and no outgoing-edge term. -/
theorem enU_boundary {u uStar V : ℝ} (J : ClassicalWaveJet u uStar V)
    (hV : 0 ≤ V) :
    bulk u uStar V (fun p => |p.1| * (2 * J.du p * J.mixed p)) =
      (∫ t in Icc u uStar, |t| * J.du (t, V) ^ 2) -
        ∫ t in Icc u uStar, |t| * J.du (t, 0) ^ 2 := by
  have hT : ContinuousOn (fun p : ℝ × ℝ => |p.1|) (rectangle u uStar V) :=
    continuous_fst.abs.continuousOn
  rw [bulk_eq_uv (f := fun p => |p.1| * (2 * J.du p * J.mixed p))
    (hT.mul ((continuousOn_const.mul J.du_cont).mul J.mixed_cont))]
  have hslice (s) (hs : s ∈ Icc 0 V) :
      ContinuousOn (fun t => |t| * J.du (t, s) ^ 2) (Icc u uStar) :=
    continuous_abs.continuousOn.mul
      ((J.du_cont.comp (continuous_id.prodMk continuous_const).continuousOn
        (fun t ht => ⟨ht, hs⟩)).pow 2)
  rw [← integral_sub (hslice V ⟨hV, le_rfl⟩).integrableOn_Icc
    (hslice 0 ⟨le_rfl, hV⟩).integrableOn_Icc]
  apply setIntegral_congr_fun measurableSet_Icc
  intro t ht
  dsimp only
  rw [integral_const_mul]
  have hFTC := integral_square_deriv hV
    (J.du_cont.comp (continuous_const.prodMk continuous_id).continuousOn
      (fun s hs => ⟨ht, hs⟩))
    (J.mixed_cont.comp (continuous_const.prodMk continuous_id).continuousOn
      (fun s hs => ⟨ht, hs⟩))
    (fun s hs => J.du_deriv (t, s) ⟨ht, hs⟩)
  dsimp only [Function.comp_def, id_eq] at hFTC
  rw [hFTC]
  ring

/-- Graph node P52P-EN (L.269-L.271): the integrated EN-V identity with
its precise signs and its nonzero outgoing flux. -/
theorem enV_identity {u uStar V : ℝ} (J : ClassicalWaveJet u uStar V)
    (hu : u ≤ uStar) (ha : ∀ p ∈ rectangle u uStar V, J.a p ≤ 0) :
    (∫ s in Icc 0 V, J.dv (u, s) ^ 2) +
        bulk u uStar V (fun p => |J.a p| * J.dv p ^ 2) =
      (∫ s in Icc 0 V, J.dv (uStar, s) ^ 2) +
        bulk u uStar V (fun p => (J.b p * J.du p - J.forcing p) * J.dv p) := by
  have h1 : ContinuousOn (fun p => |J.a p| * J.dv p ^ 2) (rectangle u uStar V) :=
    J.a_cont.abs.mul (J.dv_cont.pow 2)
  have h2 : ContinuousOn (fun p => (J.b p * J.du p - J.forcing p) * J.dv p)
      (rectangle u uStar V) :=
    ((J.b_cont.mul J.du_cont).sub J.forcing_cont).mul J.dv_cont
  have hsplit : bulk u uStar V (fun p => 2 * J.dv p * J.mixed p) =
      bulk u uStar V (fun p => |J.a p| * J.dv p ^ 2) -
        bulk u uStar V (fun p => (J.b p * J.du p - J.forcing p) * J.dv p) := by
    unfold bulk
    rw [← integral_sub (bulk_integrable h1) (bulk_integrable h2)]
    apply setIntegral_congr_fun (measurableSet_Icc.prod measurableSet_Icc)
    intro p hp
    dsimp only
    rw [abs_of_nonpos (ha p hp)]
    linear_combination (J.dv p) * J.wave p hp
  rw [enV_boundary J hu] at hsplit
  linarith

/-- Graph node P52P-EN (L.279-L.284): the integrated EN-u identity before
discarding the nonnegative b bulk. It has no outgoing-edge flux. -/
theorem enU_identity {u uStar V : ℝ} (J : ClassicalWaveJet u uStar V)
    (hV : 0 ≤ V) :
    (∫ t in Icc u uStar, |t| * J.du (t, V) ^ 2) +
        bulk u uStar V (fun p => |p.1| * J.b p * J.du p ^ 2) =
      (∫ t in Icc u uStar, |t| * J.du (t, 0) ^ 2) +
        bulk u uStar V (fun p => |p.1| * (J.forcing p - J.a p * J.dv p) * J.du p) := by
  have hT : ContinuousOn (fun p : ℝ × ℝ => |p.1|) (rectangle u uStar V) :=
    continuous_fst.abs.continuousOn
  have h1 : ContinuousOn (fun p => |p.1| * J.b p * J.du p ^ 2) (rectangle u uStar V) :=
    (hT.mul J.b_cont).mul (J.du_cont.pow 2)
  have h2 : ContinuousOn (fun p => |p.1| * (J.forcing p - J.a p * J.dv p) * J.du p)
      (rectangle u uStar V) :=
    (hT.mul (J.forcing_cont.sub (J.a_cont.mul J.dv_cont))).mul J.du_cont
  have hsplit : bulk u uStar V (fun p => |p.1| * (2 * J.du p * J.mixed p)) =
      bulk u uStar V (fun p => |p.1| * (J.forcing p - J.a p * J.dv p) * J.du p) -
        bulk u uStar V (fun p => |p.1| * J.b p * J.du p ^ 2) := by
    unfold bulk
    rw [← integral_sub (bulk_integrable h2) (bulk_integrable h1)]
    apply setIntegral_congr_fun (measurableSet_Icc.prod measurableSet_Icc)
    intro p hp
    linear_combination (|p.1| * J.du p) * J.wave p hp
  rw [enU_boundary J hV] at hsplit
  linarith


/-- Auxiliary for P52P-EN (L.274-L.277): combine the square of the beta
weight with the extra u factor from Young's inequality. -/
theorem weight_square {t beta : ℝ} (ht : 0 < t) :
    t * (t ^ beta) ^ 2 = t ^ (2 * beta + 1) := by
  rw [← Real.rpow_mul_natCast ht.le beta 2]
  calc
    t * t ^ (beta * 2) = t ^ (1 : ℝ) * t ^ (beta * 2) := by rw [Real.rpow_one]
    _ = t ^ (1 + beta * 2) := (Real.rpow_add ht _ _).symm
    _ = t ^ (2 * beta + 1) := by congr 1; ring

/-- Graph node P52P-EN (L.274-L.277): integrated EN-V with the source's
precise Young coefficients theta^-3 |u'|^(2 beta+1) and theta^-1 |u'|.
The outgoing flux at uStar is retained without any vanishing hypothesis. -/
theorem enV_estimate {u uStar V theta beta : ℝ} (J : ClassicalWaveJet u uStar V)
    (hu : u ≤ uStar) (huStar : uStar < 0) (htheta : 0 < theta)
    (ha : ∀ p ∈ rectangle u uStar V, J.a p ≤ -(theta / |p.1|))
    (hb : ∀ p ∈ rectangle u uStar V, |J.b p| ≤ theta⁻¹ * |p.1| ^ beta) :
    (∫ s in Icc 0 V, J.dv (u, s) ^ 2) +
        (theta / 2) * bulk u uStar V (fun p => |p.1|⁻¹ * J.dv p ^ 2) ≤
      (∫ s in Icc 0 V, J.dv (uStar, s) ^ 2) +
        theta⁻¹ ^ 3 * bulk u uStar V (fun p => |p.1| ^ (2 * beta + 1) * J.du p ^ 2) +
        theta⁻¹ * bulk u uStar V (fun p => |p.1| * J.forcing p ^ 2) := by
  have ht : ∀ p ∈ rectangle u uStar V, 0 < |p.1| := by
    intro p hp
    exact abs_pos.2 (lt_of_le_of_lt hp.1.2 huStar).ne
  have hT : ContinuousOn (fun p : ℝ × ℝ => |p.1|) (rectangle u uStar V) :=
    continuous_fst.abs.continuousOn
  have hL : ContinuousOn (fun p => |p.1|⁻¹ * J.dv p ^ 2) (rectangle u uStar V) :=
    (hT.inv₀ (fun p hp => (ht p hp).ne')).mul (J.dv_cont.pow 2)
  have hD : ContinuousOn (fun p => 2 * J.dv p * J.mixed p) (rectangle u uStar V) :=
    (continuousOn_const.mul J.dv_cont).mul J.mixed_cont
  have hX : ContinuousOn (fun p => |p.1| ^ (2 * beta + 1) * J.du p ^ 2)
      (rectangle u uStar V) :=
    (hT.rpow_const (fun p hp => Or.inl (ht p hp).ne')).mul (J.du_cont.pow 2)
  have hF : ContinuousOn (fun p => |p.1| * J.forcing p ^ 2) (rectangle u uStar V) :=
    hT.mul (J.forcing_cont.pow 2)
  have hDX : ContinuousOn (fun p => 2 * J.dv p * J.mixed p +
      theta⁻¹ ^ 3 * (|p.1| ^ (2 * beta + 1) * J.du p ^ 2)) (rectangle u uStar V) :=
    hD.add (continuousOn_const.mul hX)
  have hi := bulk_mono (continuousOn_const.mul hL)
    (hDX.add (continuousOn_const.mul hF)) (fun p hp => show
      (theta / 2) * (|p.1|⁻¹ * J.dv p ^ 2) ≤
        (2 * J.dv p * J.mixed p + theta⁻¹ ^ 3 * (|p.1| ^ (2 * beta + 1) * J.du p ^ 2)) +
          theta⁻¹ * (|p.1| * J.forcing p ^ 2) from by
      have hy := enV_young htheta (ht p hp) (Real.rpow_nonneg (abs_nonneg _) _)
        (ha p hp) (hb p hp) (J.wave p hp)
      calc
        (theta / 2) * (|p.1|⁻¹ * J.dv p ^ 2) =
            theta / (2 * |p.1|) * J.dv p ^ 2 := by simp only [div_eq_mul_inv, mul_inv_rev]; ring
        _ ≤ _ := hy
        _ = _ := by rw [← weight_square (ht p hp)]; ring)
  change bulk u uStar V (fun p => (theta / 2) * (|p.1|⁻¹ * J.dv p ^ 2)) ≤
    bulk u uStar V (fun p => (2 * J.dv p * J.mixed p +
      theta⁻¹ ^ 3 * (|p.1| ^ (2 * beta + 1) * J.du p ^ 2)) +
      theta⁻¹ * (|p.1| * J.forcing p ^ 2)) at hi
  rw [bulk_const_mul,
    bulk_add (f := fun p => 2 * J.dv p * J.mixed p +
      theta⁻¹ ^ 3 * (|p.1| ^ (2 * beta + 1) * J.du p ^ 2))
      (g := fun p => theta⁻¹ * (|p.1| * J.forcing p ^ 2)) hDX (continuousOn_const.mul hF),
    bulk_add (f := fun p => 2 * J.dv p * J.mixed p)
      (g := fun p => theta⁻¹ ^ 3 * (|p.1| ^ (2 * beta + 1) * J.du p ^ 2))
      hD (continuousOn_const.mul hX), bulk_const_mul, bulk_const_mul,
    enV_boundary J hu] at hi
  linarith

/-- Graph node P52P-EN (L.279-L.284): integrated EN-u after discarding
its nonnegative b bulk; the sole boundary contribution is on B. -/
theorem enU_estimate {u uStar V theta : ℝ} (J : ClassicalWaveJet u uStar V)
    (hV : 0 ≤ V)
    (ha : ∀ p ∈ rectangle u uStar V, |p.1| * |J.a p| ≤ theta⁻¹)
    (hb : ∀ p ∈ rectangle u uStar V, 0 ≤ J.b p) :
    (∫ t in Icc u uStar, |t| * J.du (t, V) ^ 2) ≤
      (∫ t in Icc u uStar, |t| * J.du (t, 0) ^ 2) +
        theta⁻¹ * bulk u uStar V (fun p => |J.du p * J.dv p|) +
        bulk u uStar V (fun p => |p.1| * |J.forcing p * J.du p|) := by
  have hT : ContinuousOn (fun p : ℝ × ℝ => |p.1|) (rectangle u uStar V) :=
    continuous_fst.abs.continuousOn
  have hD : ContinuousOn (fun p => |p.1| * (2 * J.du p * J.mixed p))
      (rectangle u uStar V) :=
    hT.mul ((continuousOn_const.mul J.du_cont).mul J.mixed_cont)
  have hX : ContinuousOn (fun p => |J.du p * J.dv p|) (rectangle u uStar V) :=
    (J.du_cont.mul J.dv_cont).abs
  have hF : ContinuousOn (fun p => |p.1| * |J.forcing p * J.du p|) (rectangle u uStar V) :=
    hT.mul (J.forcing_cont.mul J.du_cont).abs
  have hi := bulk_mono hD ((continuousOn_const.mul hX).add hF)
    (fun p hp => enU_abs (abs_nonneg _) (hb p hp) (ha p hp) (J.wave p hp))
  change bulk u uStar V (fun p => |p.1| * (2 * J.du p * J.mixed p)) ≤
    bulk u uStar V (fun p => theta⁻¹ * |J.du p * J.dv p| +
      |p.1| * |J.forcing p * J.du p|) at hi
  rw [bulk_add (f := fun p => theta⁻¹ * |J.du p * J.dv p|)
    (g := fun p => |p.1| * |J.forcing p * J.du p|)
    (continuousOn_const.mul hX) hF, bulk_const_mul, enU_boundary J hV] at hi
  linarith

/-- Auxiliary for P52P-EN (L.274-L.284): the source two-sided coefficient
bounds supply exactly the absolute-value hypotheses of both energy estimates. -/
theorem coefficient_bounds {a b theta t beta : ℝ} (htheta : 0 < theta) (ht : 0 < t)
    (ha : -(theta⁻¹ / t) ≤ a ∧ a ≤ -(theta / t))
    (hb : theta * t ^ beta ≤ b ∧ b ≤ theta⁻¹ * t ^ beta) :
    |b| ≤ theta⁻¹ * t ^ beta ∧ t * |a| ≤ theta⁻¹ ∧ 0 ≤ b := by
  have hb0 : 0 ≤ b := (mul_nonneg htheta.le (Real.rpow_nonneg ht.le _)).trans hb.1
  have ha0 : a ≤ 0 := ha.2.trans (neg_nonpos.2 (div_nonneg htheta.le ht.le))
  refine ⟨by simpa [abs_of_nonneg hb0] using hb.2, ?_, hb0⟩
  rw [abs_of_nonpos ha0]
  have hh : -a ≤ theta⁻¹ / t := by linarith [ha.1]
  calc
    t * -a ≤ t * (theta⁻¹ / t) := mul_le_mul_of_nonneg_left hh ht.le
    _ = theta⁻¹ := by field_simp


/-- Graph node P52P-EN (L.286-L.288): the indexed L1 bound gives the cubic
outgoing flux with exactly the source power 2(i+1) beta + 2 beta. -/
theorem outgoing_flux_indexed {f : ℝ → ℝ} {u uStar V C beta : ℝ} {k i : ℕ}
    (hu : u ≤ uStar) (huStar : uStar < 0) (huSmall : |u| ≤ 1)
    (hV : 0 ≤ V) (hVSmall : V ≤ 1) (hC : 0 ≤ C) (hbeta : 0 ≤ beta) (hi : i < k)
    (hf : ContinuousOn f (Icc 0 V))
    (hL : ∀ s ∈ Icc 0 V,
      |f s| ≤ C * s ^ (k - i) * |uStar| ^ (((k : ℝ) + 1) * beta)) :
    (∫ s in Icc 0 V, f s ^ 2) ≤
      (C ^ 2 / 3) * V ^ 3 * |u| ^ (2 * ((i : ℝ) + 1) * beta + 2 * beta) := by
  have huNeg : u < 0 := hu.trans_lt huStar
  have huPos : 0 < |u| := abs_pos.2 huNeg.ne
  have habs : |uStar| ≤ |u| := by rw [abs_of_neg huStar, abs_of_neg huNeg]; linarith
  have hindex : (i : ℝ) + 2 ≤ (k : ℝ) + 1 := by
    exact_mod_cast (show i + 2 ≤ k + 1 by omega)
  have hw : |uStar| ^ (((k : ℝ) + 1) * beta) ≤ |u| ^ (((i : ℝ) + 2) * beta) := by
    calc
      _ ≤ |u| ^ (((k : ℝ) + 1) * beta) :=
        Real.rpow_le_rpow (abs_nonneg _) habs (mul_nonneg (by positivity) hbeta)
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_ge huPos huSmall
        (mul_le_mul_of_nonneg_right hindex hbeta)
  have hpoint : ∀ s ∈ Icc 0 V, |f s| ≤ C * s * |u| ^ (((i : ℝ) + 2) * beta) := by
    intro s hs
    have hpow : s ^ (k - i) ≤ s :=
      pow_le_of_le_one hs.1 (hs.2.trans hVSmall) (by omega)
    exact (hL s hs).trans (mul_le_mul (mul_le_mul_of_nonneg_left hpow hC) hw
      (Real.rpow_nonneg (abs_nonneg _) _) (mul_nonneg hC hs.1))
  have hflux := outgoing_flux_bound hV hC (Real.rpow_nonneg (abs_nonneg u) _ ) hf hpoint
  rw [← Real.rpow_mul_natCast (abs_nonneg u) (((i : ℝ) + 2) * beta) 2] at hflux
  have hexp : (((i : ℝ) + 2) * beta) * 2 =
      2 * ((i : ℝ) + 1) * beta + 2 * beta := by ring
  norm_num only [Nat.cast_ofNat] at hflux
  rw [hexp] at hflux
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hV]
  exact hflux


/-- P52P-EN (F2 at L.48-L.55): form the
analytic jet from the frozen within-domain partials of a C1 commuted scalar.
The transverse one-sided derivatives and their common continuous value are
precisely F2; no pure second derivative or global extension is assumed. -/
noncomputable def classicalWaveJetOfScalar {u uStar V : ℝ} {D : Set (ℝ × ℝ)}
    (psi a b F : ℝ × ℝ → ℝ)
    (hD : UniqueDiffOn ℝ D) (hpsi : ContDiffOn ℝ 1 psi D)
    (hQ : rectangle u uStar V ⊆ D)
    (hm : ContinuousOn (partialU D (partialV D psi)) (rectangle u uStar V))
    (ha : ContinuousOn a (rectangle u uStar V))
    (hb : ContinuousOn b (rectangle u uStar V))
    (hF : ContinuousOn F (rectangle u uStar V))
    (hdv : ∀ p ∈ rectangle u uStar V,
      HasDerivWithinAt (fun t => partialV D psi (t, p.2))
        (partialU D (partialV D psi) p) (Icc u uStar) p.1)
    (hdu : ∀ p ∈ rectangle u uStar V,
      HasDerivWithinAt (fun s => partialU D psi (p.1, s))
        (partialU D (partialV D psi) p) (Icc 0 V) p.2)
    (heq : ∀ p ∈ rectangle u uStar V,
      2 * partialU D (partialV D psi) p + a p * partialV D psi p +
        b p * partialU D psi p = F p) : ClassicalWaveJet u uStar V where
  du := partialU D psi
  dv := partialV D psi
  mixed := partialU D (partialV D psi)
  a := a
  b := b
  forcing := F
  du_cont := (DoubleNull.contDiffOn_partialU (n := 0) (by simpa using hpsi) hD).continuousOn.mono hQ
  dv_cont := (DoubleNull.contDiffOn_partialV (n := 0) (by simpa using hpsi) hD).continuousOn.mono hQ
  mixed_cont := hm
  a_cont := ha
  b_cont := hb
  forcing_cont := hF
  dv_deriv := hdv
  du_deriv := hdu
  wave := heq

/-- P52P-EN: both exact energy identities
and both source inequalities on the closed rectangle. Area integrals are with
respect to product Lebesgue measure, equivalent to either iterated order by Fubini. -/
structure EnergyConclusions {u uStar V : ℝ} (J : ClassicalWaveJet u uStar V)
    (theta beta : ℝ) : Prop where
  outgoing_identity :
    (∫ s in Icc 0 V, J.dv (u, s) ^ 2) +
        bulk u uStar V (fun p => |J.a p| * J.dv p ^ 2) =
      (∫ s in Icc 0 V, J.dv (uStar, s) ^ 2) +
        bulk u uStar V (fun p => (J.b p * J.du p - J.forcing p) * J.dv p)
  incoming_identity :
    (∫ t in Icc u uStar, |t| * J.du (t, V) ^ 2) +
        bulk u uStar V (fun p => |p.1| * J.b p * J.du p ^ 2) =
      (∫ t in Icc u uStar, |t| * J.du (t, 0) ^ 2) +
        bulk u uStar V (fun p => |p.1| * (J.forcing p - J.a p * J.dv p) * J.du p)
  outgoing_estimate :
    (∫ s in Icc 0 V, J.dv (u, s) ^ 2) +
        (theta / 2) * bulk u uStar V (fun p => |p.1|⁻¹ * J.dv p ^ 2) ≤
      (∫ s in Icc 0 V, J.dv (uStar, s) ^ 2) +
        theta⁻¹ ^ 3 * bulk u uStar V (fun p => |p.1| ^ (2 * beta + 1) * J.du p ^ 2) +
        theta⁻¹ * bulk u uStar V (fun p => |p.1| * J.forcing p ^ 2)
  incoming_estimate :
    (∫ t in Icc u uStar, |t| * J.du (t, V) ^ 2) ≤
      (∫ t in Icc u uStar, |t| * J.du (t, 0) ^ 2) +
        theta⁻¹ * bulk u uStar V (fun p => |J.du p * J.dv p|) +
        bulk u uStar V (fun p => |p.1| * |J.forcing p * J.du p|)

/-- Graph node P52P-EN: both integrated
energy identities, both weighted estimates, and the cubic outgoing flux for
0 <= i < k. The coefficient theta is exactly (4 C_H^2)^-1. All displayed
constants are explicit in the source constants C_H,C_L; hence fixing these
from n,|Lambda| introduces no epsilon, rectangle, or solution dependence.
The source's beta=c^2+1>1 and C_L>=1 imply the weaker sign premises used here. -/
theorem p52pEn {u uStar V C_H C_L beta : ℝ} {k i : ℕ}
    (J : ClassicalWaveJet u uStar V)
    (hu : u ≤ uStar) (huStar : uStar < 0) (huSmall : |u| ≤ 1)
    (hV : 0 ≤ V) (hVSmall : V ≤ 1) (hCH : 1 ≤ C_H) (hCL : 0 ≤ C_L)
    (hbeta : 0 ≤ beta) (hi : i < k)
    (ha : ∀ p ∈ rectangle u uStar V,
      -(((4 * C_H ^ 2)⁻¹)⁻¹ / |p.1|) ≤ J.a p ∧
        J.a p ≤ -((4 * C_H ^ 2)⁻¹ / |p.1|))
    (hb : ∀ p ∈ rectangle u uStar V,
      (4 * C_H ^ 2)⁻¹ * |p.1| ^ beta ≤ J.b p ∧
        J.b p ≤ ((4 * C_H ^ 2)⁻¹)⁻¹ * |p.1| ^ beta)
    (hL : ∀ s ∈ Icc 0 V,
      |J.dv (uStar, s)| ≤ C_L * s ^ (k - i) * |uStar| ^ (((k : ℝ) + 1) * beta)) :
    EnergyConclusions J (4 * C_H ^ 2)⁻¹ beta ∧
      (∫ s in Icc 0 V, J.dv (uStar, s) ^ 2) ≤
        (C_L ^ 2 / 3) * V ^ 3 * |u| ^ (2 * ((i : ℝ) + 1) * beta + 2 * beta) := by
  let theta := (4 * C_H ^ 2)⁻¹
  have htheta : 0 < theta := by dsimp [theta]; positivity
  have ht : ∀ p ∈ rectangle u uStar V, 0 < |p.1| := by
    intro p hp
    exact abs_pos.2 (lt_of_le_of_lt hp.1.2 huStar).ne
  have hcoeff := fun p hp => coefficient_bounds htheta (ht p hp) (ha p hp) (hb p hp)
  have ha0 : ∀ p ∈ rectangle u uStar V, J.a p ≤ 0 := by
    intro p hp
    exact (ha p hp).2.trans (neg_nonpos.2 (div_nonneg htheta.le (ht p hp).le))
  refine ⟨⟨enV_identity J hu ha0, enU_identity J hV,
    enV_estimate J hu huStar htheta (fun p hp => (ha p hp).2)
      (fun p hp => (hcoeff p hp).1),
    enU_estimate J hV (fun p hp => (hcoeff p hp).2.1)
      (fun p hp => (hcoeff p hp).2.2)⟩, ?_⟩
  exact outgoing_flux_indexed hu huStar huSmall hV hVSmall hCL hbeta hi
    (J.dv_cont.comp (continuous_const.prodMk continuous_id).continuousOn
      (fun s hs => ⟨⟨hu, le_rfl⟩, hs⟩)) hL

/-- Graph node P52P-EN: on the commuted profiles
whose B derivative vanishes, the incoming estimate has zero B flux. -/
theorem enU_estimate_zeroB {u uStar V theta : ℝ} (J : ClassicalWaveJet u uStar V)
    (hV : 0 ≤ V)
    (ha : ∀ p ∈ rectangle u uStar V, |p.1| * |J.a p| ≤ theta⁻¹)
    (hb : ∀ p ∈ rectangle u uStar V, 0 ≤ J.b p)
    (hB : ∀ t ∈ Icc u uStar, J.du (t, 0) = 0) :
    (∫ t in Icc u uStar, |t| * J.du (t, V) ^ 2) ≤
      theta⁻¹ * bulk u uStar V (fun p => |J.du p * J.dv p|) +
        bulk u uStar V (fun p => |p.1| * |J.forcing p * J.du p|) := by
  have hzero : (∫ t in Icc u uStar, |t| * J.du (t, 0) ^ 2) = 0 := by
    apply setIntegral_eq_zero_of_forall_eq_zero
    intro t ht
    rw [hB t ht]
    ring
  simpa [hzero] using enU_estimate J hV ha hb

end P52PEN2
end CriticalCollapse
