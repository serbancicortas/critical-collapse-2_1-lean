module

public import CriticalCollapse.Proofs.Skel.BG_CEPS_JQ
import CriticalCollapse.Proofs.Ident.DvLogGamma
import CriticalCollapse.Proofs.MiscBGB.FirstStripBackground
public import CriticalCollapse.Proofs.MiscBGB.FirstStripDomain
public import CriticalCollapse.Proofs.MiscBGB.CommonBackgroundChart
import CriticalCollapse.Proofs.MiscBGB.FirstStripUniformGeometry
import CriticalCollapse.Proofs.MiscBGB.RegionIRadiusRefined
import CriticalCollapse.Proofs.Riixi300.BulkGammaDvr
import Mathlib.MeasureTheory.Integral.DominatedConvergence

@[expose] public section
namespace CriticalCollapse.Cond.BgCepsJq

open Set B0 Elem NCData Ri211 Riixi300 Gt36 DoubleNull MeasureTheory intervalIntegral
open MiscBGA MiscBGB O2Chain

/- These proofs replay the office arguments for first-strip geometry and the
   two bulk summands from MiscBGB and Prio4. The radius estimate uses the
   landed uniform width directly. -/

/-- IIF-PHI matching curve (II-F-CLOSE section 4.5): the perturbed
curve is the standard source curve at the perturbed parameter. -/
theorem firstStrip_epsilon_curve_eq {c Lambda eps : ℝ}
    (hc : cEps c eps ≠ 0) (u : ℝ) :
    vCurveEps c Lambda eps u = vCurve (cEps c eps) Lambda u := by
  rw [epsilon_curve_monomial hc, background_curve_monomial hc]
  simp only [curveCoeffEps, zEps, zC]
  rfl

/-- IIF-PHI vertical characteristic (II-F-CLOSE section 4.5).
The literal inverse matching point lies between the observation and
terminal incoming ray. Every intervening point remains on the actual
closed first strip, including the matching endpoint. -/
theorem firstStrip_vertical_segment {n : ℕ}
    {c Lambda eps uIn u v : ℝ} (hLambda : Lambda < 0)
    (he : 0 < eps) (hc : cEps c eps ≠ 0)
    (hu : u ∈ Icc uIn (Elem.uEps eps))
    (hvlo : vCurveEps c Lambda eps u ≤ v)
    (hvhi : v ≤ vCurveEps c Lambda eps (Elem.uEps eps)) :
    let uC := uCurve (cEps c eps) Lambda v
    let V := B0.b0Vchart n v
    uC ∈ Icc u (Elem.uEps eps) ∧ uC < 0 ∧
    vCurveEps c Lambda eps uC = v ∧
    (uC,V) ∈ firstStripCommonDomain n c Lambda eps uIn ∧
    ∀ t ∈ Icc |uC| |u|,
      (-t,V) ∈ firstStripCommonDomain n c Lambda eps uIn ∧
      -t ∈ Icc uIn (Elem.uEps eps) := by
  intro uC V
  have hE := Elem.uEps_neg he
  have hu0 := hu.2.trans_lt hE
  have hv0 := hvhi.trans_lt (vCurveEps_neg c Lambda eps _ hLambda hc hE)
  have hCurve := firstStrip_epsilon_curve_eq (Lambda := Lambda) hc
  have hUC : uC < 0 := uCurve_neg_of_neg hc hLambda hv0
  have hInv : vCurveEps c Lambda eps uC = v := by
    rw [hCurve]
    exact Riid288.vCurve_uCurve (sq_pos_of_ne_zero hc) hLambda hv0
  have hLower : u ≤ uC := by
    apply (vCurve_le_iff_le_uCurve hc hLambda hu0 hv0).1
    rwa [← hCurve]
  have hUpper : uC ≤ Elem.uEps eps := by
    by_contra! h
    have H := (vCurve_le_iff_le_uCurve hc hLambda hE hv0).2 h.le
    have hEq : vCurve (cEps c eps) Lambda (Elem.uEps eps) = v :=
      le_antisymm H (by rwa [← hCurve])
    have hRec := congrArg (uCurve (cEps c eps) Lambda) hEq
    rw [Riid288.uCurve_vCurve (sq_pos_of_ne_zero hc) hLambda hE] at hRec
    exact (ne_of_lt h) hRec
  have hC : uC ∈ Icc uIn (Elem.uEps eps) := ⟨hu.1.trans hLower,hUpper⟩
  have hChart (s : ℝ) (hs : s ∈ Icc uIn (Elem.uEps eps))
      (hsv : vCurveEps c Lambda eps s ≤ v) :
      (s,V) ∈ firstStripCommonDomain n c Lambda eps uIn :=
    ⟨(s,v),⟨hs,hsv,hvhi⟩,rfl⟩
  refine ⟨⟨hLower,hUpper⟩,hUC,hInv,hChart uC hC hInv.le,?_⟩
  intro t ht
  have htu : u ≤ -t := by rw [abs_of_neg hu0] at ht; linarith only [ht.2]
  have htC : -t ≤ uC := by rw [abs_of_neg hUC] at ht; linarith only [ht.1]
  have htI : -t ∈ Icc uIn (Elem.uEps eps) :=
    ⟨hu.1.trans htu,htC.trans hUpper⟩
  refine ⟨hChart (-t) htI ?_,htI⟩
  rw [hCurve]
  exact (vCurve_le_iff_le_uCurve hc hLambda (htC.trans_lt hUC) hv0).2 htC

/-- IIF-R/IIF-GAM actual first-strip Jacobian (II-F-CLOSE sections
2.1 and 5): every first-strip point lies in the actual source domain and
has a positive common-chart radial derivative. Both source cases and
the exact coordinate Jacobian are proved internally. -/
theorem iifBg_firstStrip_radial_positive {n : ℕ} (hn : 4 ≤ n)
    {Lambda : ℝ} (hLambda : Lambda < 0) :
    ∃ U > 0, U ≤ 1 ∧ U ≤ bgSourceCutoff hn hLambda ∧
    ∃ E > 0, E ≤ 1/16 ∧ ∀ eps uIn : ℝ,
      0 < eps → eps ≤ E → uIn ∈ Ico (-U) 0 →
      ∀ u v : ℝ, u ∈ Icc uIn (Elem.uEps eps) →
        vCurveEps (b0c n) Lambda eps u ≤ v →
        v ≤ vCurveEps (b0c n) Lambda eps (Elem.uEps eps) →
        (u,v) ∈ B0.b0D uIn ∧
        0 < partialV (B0.toUV n '' B0.b0D uIn)
          (bgCommonRadius hn hLambda uIn) (u,B0.b0Vchart n v) := by
  obtain ⟨C,_,UI,hUI,hUI1,hUIS,HI⟩ := bgSource_regionI_bounds hn hLambda
  obtain ⟨US,hUS,_,E,hE,hE16,HS⟩ :=
    iifBg_firstStrip_source_split hn (b0Par_c_sq n hn) hLambda
  let U := min UI (min (u9SourceCutoff hn hLambda) US)
  have hU : 0 < U := lt_min hUI (lt_min (u9SourceCutoff_spec hn hLambda).1 hUS)
  have hUI' : U ≤ UI := min_le_left _ _
  have hU9 : U ≤ u9SourceCutoff hn hLambda := (min_le_right _ _).trans (min_le_left _ _)
  have hUS' : U ≤ US := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨U,hU,hUI'.trans hUI1,hUI'.trans hUIS,E,hE,hE16,?_⟩
  intro eps uIn he heE huIn u v hu hvlo hvhi
  have hcut : |uIn| ≤ U := by rw [abs_of_neg huIn.2]; linarith only [huIn.1]
  have huS : uIn ∈ Ico (-bgSourceCutoff hn hLambda) 0 :=
    ⟨by linarith only [huIn.1,hUI',hUIS],huIn.2⟩
  have hs := HS eps uIn u v he heE (hcut.trans hUS') hu hvlo hvhi
  rcases hs.1 with hpI | hpII
  · have hp := hs.2 hpI
    have hpD := bgSource_regionI_subset hn hLambda uIn hp
    have hsol := (bgSource_solution hn hLambda uIn huS).1 2 le_rfl
    have hc := (bgCommon_regionI_pullback_partials hn hLambda uIn huS
      (hcut.trans hU9) (hsol.2.2.2.1.of_le (by norm_num)) (u,v) hp).2
    have hb := (HI uIn huIn.2 (hcut.trans hUI') (u,v) hp).1
    have hvraw : 0 < partialV
        (regionK (b0c n^2) ((4:ℝ)^(zC (b0c n)-1)*|Lambda|^(1/b0c n^2)) uIn)
        (bgSourceRadius hn hLambda uIn) (u,v) := by linarith only [hb]
    have hnR : (0:ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    have hV := B0.b0Vchart_neg (n := n) hpD.2.2
    refine ⟨hpD,?_⟩
    change 0 < partialV _ _ (B0.toUV n (u,v))
    change partialV (B0.toUV n '' B0.b0D uIn) (bgCommonRadius hn hLambda uIn)
      (B0.toUV n (u,v)) = _ at hc
    rw [hc]
    exact mul_pos (mul_pos (mul_pos (by norm_num) hnR)
      (Real.rpow_pos_of_pos (abs_pos.mpr hV.ne) _)) hvraw
  · have hc : 0 < b0c n^2 := sq_pos_of_pos (b0Par_c_pos n hn)
    have hexp : 1+alphaC (b0c n)/b0c n^2 = b0c n^2+2 := by
      rw [alphaC,mul_div_cancel_left₀ _ hc.ne']; ring
    have hreg : B0.regionII n Lambda uIn = CriticalCollapse.regionII (b0c n) Lambda uIn := by
      simp only [B0.regionII,CriticalCollapse.regionII,b0vC,b0K,b0z,zC,hexp,neg_mul]
    have hp : (u,v) ∈ B0.regionII n Lambda uIn := by rwa [hreg]
    exact ⟨bgSource_regionII_subset hn hLambda uIn huS hp,
      (bgCommon_regionII_W_bound hn hLambda uIn huS
        (B0.toUV n (u,v)) ⟨(u,v),hp,rfl⟩).1⟩

/-- Helper for Graph node BG-CEPS-JQ: the
integrability margin is at least 1/n, uniformly in epsilon. -/
theorem bgCepsJq_exponentMargin (n : ℕ) (hn : 4 ≤ n) :
    (n : ℝ)⁻¹ ≤ 2 - b0alpha n := by
  have hn4 : (4 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  rw [(b0Par_two_sub_alpha n hn).1]
  rw [le_div_iff₀ (by positivity : 0 < 4 * (n : ℝ) ^ 2)]
  have he : (n : ℝ)⁻¹ * (4 * (n : ℝ) ^ 2) = 4 * (n : ℝ) := by
    field_simp
  rw [he]
  linarith

/-- Helper for Graph node BG-CEPS-JQ, term J2:
the factor |v_C| cancels against the relative B1 denominator. -/
theorem bgCepsJq_J2_pointwise {dlog c2 ce2 v U C alpha : ℝ}
    (hv : 0 < v) (hU : 0 < U) (hC : 0 ≤ C)
    (hce0 : 0 ≤ ce2) (hce1 : ce2 ≤ 1)
    (hB1 : |dlog - c2 / v| ≤ C * U ^ (2 - alpha) / v) :
    |(2 + ce2) * (v / U) * (dlog - c2 / v)| ≤ 3 * C * U ^ (1 - alpha) := by
  have hcoef : 0 ≤ (2 + ce2) * (v / U) := by positivity
  rw [abs_mul, abs_of_nonneg hcoef]
  calc
    _ ≤ (2 + ce2) * (v / U) * (C * U ^ (2 - alpha) / v) :=
      mul_le_mul_of_nonneg_left hB1 hcoef
    _ = (2 + ce2) * C * U ^ (1 - alpha) := by
      rw [show 2 - alpha = (1 - alpha) + 1 by ring,
        Real.rpow_add hU, Real.rpow_one]
      field_simp
    _ ≤ 3 * C * U ^ (1 - alpha) := by gcongr; linarith

/-- Helper for Graph node BG-CEPS-JQ: exact
positive-coordinate power integration bounds an arbitrary integrable source.
This supplies the J2 and Q integrations once their actual pointwise
majorants have been extracted from the full predecessor contracts. -/
private theorem bgCepsJq_powerIntegral {f : ℝ → ℝ} {a b beta C : ℝ}
    (ha : 0 < a) (hab : a ≤ b) (hb : 0 < beta) (hC : 0 ≤ C)
    (hf : IntervalIntegrable f volume a b)
    (hbound : ∀ s ∈ Icc a b, |f s| ≤ C * s ^ (beta - 1)) :
    |∫ s in a..b, f s| ≤ C * b ^ beta / beta := by
  have hbpos : 0 < b := ha.trans_le hab
  have hrpow : IntervalIntegrable (fun s : ℝ => s ^ (beta - 1)) volume a b :=
    intervalIntegral.intervalIntegrable_rpow' (by linarith)
  have hmaj : IntervalIntegrable (fun s : ℝ => C * s ^ (beta - 1)) volume a b :=
    hrpow.const_mul C
  have hmono := intervalIntegral.integral_mono_on hab hf.abs hmaj hbound
  have heq : (∫ s in a..b, C * s ^ (beta - 1)) = C * ((b ^ beta - a ^ beta) / beta) := by
    rw [intervalIntegral.integral_const_mul, integral_rpow (Or.inl (by linarith))]
    ring_nf
  have hnonneg : 0 ≤ C * a ^ beta / beta := by positivity
  calc
    _ ≤ ∫ s in a..b, |f s| := by
      exact intervalIntegral.abs_integral_le_integral_abs hab
    _ ≤ C * ((b ^ beta - a ^ beta) / beta) := by simpa only [heq] using hmono
    _ ≤ C * b ^ beta / beta := by
      have hpow := Real.rpow_nonneg ha.le beta
      have hx : C * (b ^ beta - a ^ beta) ≤ C * b ^ beta := by nlinarith
      simpa only [mul_div_assoc] using (div_le_div_of_nonneg_right hx hb.le)

private theorem printedDensity_continuous
    {D R : Set (ℝ × ℝ)} {Ω2 r φ : ℝ × ℝ → ℝ} {Λ : ℝ}
    (hSol : IsDoubleNullSolution 2 Λ D Ω2 r φ) (hsub : R ⊆ D) :
    ContinuousOn (printedSourceDensity D Ω2 φ Λ) R :=
  ((hSol.2.2.1.continuousOn.mono hsub).const_mul _).sub
    (((contDiffOn_partialU (n := 1) hSol.2.2.2.2.1 hSol.2.1).continuousOn.mono hsub).mul
      ((contDiffOn_partialV (n := 1) hSol.2.2.2.2.1 hSol.2.1).continuousOn.mono hsub))

/-- Graph node O2-J2 (RR-O2 §3.4, O2-L2): source J2 summands are
continuous along a compact negative matching-curve interval. This supplies
integrability from the solution class rather than assuming it as a new input. -/
theorem boundaryJ2_continuous
    {Λ cSharp cε a b : ℝ} {D : Set (ℝ × ℝ)} {Ω2 r φ : ℝ × ℝ → ℝ}
    (hSol : IsDoubleNullSolution 2 Λ D Ω2 r φ)
    (hΛ : Λ < 0) (hcε : 0 < cε ^ 2) (hb : b < 0)
    (hcurve : ∀ u ∈ Icc a b, (u, vCurve cε Λ u) ∈ D)
    (hrv : ∀ u ∈ Icc a b, partialV D r (u, vCurve cε Λ u) ≠ 0) :
    ContinuousOn (boundaryJ2 D Ω2 r cSharp cε Λ) (Icc a b) := by
  have hu (u : ℝ) (hu : u ∈ Icc a b) : u < 0 := hu.2.trans_lt hb
  have hv (u : ℝ) (hu' : u ∈ Icc a b) : vCurve cε Λ u ≠ 0 := by
    rw [Riid288.vCurve_eq hcε]
    exact neg_ne_zero.mpr (mul_ne_zero (Riid288.curveK_pos _ hΛ).ne'
      (Real.rpow_pos_of_pos (abs_pos.mpr (hu u hu').ne) _).ne')
  have hvc : ContinuousOn (vCurve cε Λ) (Icc a b) := by
    unfold vCurve
    exact ((continuousOn_id.abs.rpow_const
      (fun u hu' => Or.inl (abs_ne_zero.mpr (hu u hu').ne))).const_mul _).neg
  have hmap : ContinuousOn (fun u => (u, vCurve cε Λ u)) (Icc a b) :=
    continuousOn_id.prodMk hvc
  have hrad := hSol.2.2.2.1.continuousOn.comp hmap hcurve
  have hdrad := (DoubleNull.contDiffOn_partialV (n := 1)
    (hSol.2.2.2.1.of_le (by norm_num)) hSol.2.1).continuousOn.comp hmap hcurve
  have hscalar := (DoubleNull.contDiffOn_partialV (n := 1)
    hSol.2.2.2.2.1 hSol.2.1).continuousOn.comp hmap hcurve
  have hray : ContinuousOn (fun u =>
      r (u, vCurve cε Λ u) * (partialV D φ (u, vCurve cε Λ u)) ^ 2 /
        partialV D r (u, vCurve cε Λ u)) (Icc a b) :=
    (hrad.mul (hscalar.pow 2)).div hdrad hrv
  have hlog : ContinuousOn (fun u =>
      partialV D (fun q => Real.log (Model2.renormLapse D Ω2 r q))
        (u, vCurve cε Λ u)) (Icc a b) := by
    apply hray.congr
    intro u hu'
    exact (Ident.pDvLogGamma_fst hSol (hcurve u hu') (hrv u hu'))
  unfold boundaryJ2
  exact (((hvc.abs.div continuousOn_id.abs
    (fun u hu' => abs_ne_zero.mpr (hu u hu').ne)).const_mul _).mul
      (hlog.sub (continuousOn_const.div hvc.abs
        (fun u hu' => abs_ne_zero.mpr (hv u hu'))))).neg

/-- Integration in the actual negative u coordinate for Graph node
BG-CEPS-JQ. This transfers the positive power
integral to [u,u_C], keeping the endpoint |u| and the exact denominator. -/
theorem bgCepsJq_negativePowerIntegral {f : ℝ → ℝ} {a b beta C : ℝ}
    (hab : a ≤ b) (hb : b < 0) (hbeta : 0 < beta) (hC : 0 ≤ C)
    (hf : IntervalIntegrable f volume a b)
    (hbound : ∀ u ∈ Icc a b, |f u| ≤ C*|u|^(beta-1)) :
    |∫ u in a..b, f u| ≤ C*|a|^beta/beta := by
  have hneg : IntervalIntegrable (fun s => f (-s)) volume (-b) (-a) :=
    ((IntervalIntegrable.iff_comp_neg).mp hf).symm
  have h := bgCepsJq_powerIntegral (neg_pos.mpr hb) (by linarith : -b ≤ -a) hbeta hC hneg
    (fun s hs => by
      have hu : -s ∈ Icc a b := ⟨by linarith [hs.2],by linarith [hs.1]⟩
      simpa only [abs_neg,abs_of_pos (show 0 < s by linarith [hs.1])] using hbound (-s) hu)
  rw [intervalIntegral.integral_comp_neg,neg_neg,neg_neg] at h
  simpa only [abs_of_neg (hab.trans_lt hb)] using h

/-- RR-O2 §4.3. A continuous density on a closed characteristic region
has a continuous outgoing integral as the matching endpoint moves.
The affine parametrization also covers the collapsed top slice. -/
private theorem firstStrip_J3_continuous_integral {u b v : ℝ} {curve : ℝ → ℝ}
    {F : ℝ × ℝ → ℝ} {D : Set (ℝ × ℝ)}
    (hcurve : ContinuousOn curve (Icc u b))
    (horder : ∀ t ∈ Icc u b, curve t ≤ v)
    (hmem : ∀ t ∈ Icc u b, ∀ w ∈ Icc (curve t) v, (t, w) ∈ D)
    (hF : ContinuousOn F D) :
    ContinuousOn (fun t => ∫ w in curve t..v, F (t, w)) (Icc u b) := by
  let S := Icc u b
  let clamp : ℝ → ℝ := fun s => max 0 (min 1 s)
  let path : S × ℝ → ℝ × ℝ := fun z =>
    (z.1, curve z.1 + (v - curve z.1) * clamp z.2)
  have hC : Continuous (fun t : S => curve t) := hcurve.domRestrict
  have hpath : Continuous path := by
    have hfirst : Continuous (fun z : S × ℝ => (z.1 : ℝ)) :=
      continuous_subtype_val.comp continuous_fst
    have hc : Continuous (fun z : S × ℝ => curve z.1) := hC.comp continuous_fst
    have hclamp : Continuous (fun z : S × ℝ => clamp z.2) := by
      dsimp [clamp]
      fun_prop
    exact hfirst.prodMk (hc.add ((continuous_const.sub hc).mul hclamp))
  have hpathD : ∀ z, path z ∈ D := by
    intro z
    have ht : (z.1 : ℝ) ∈ S := z.1.property
    have ha : 0 ≤ clamp z.2 := le_max_left _ _
    have hb : clamp z.2 ≤ 1 := max_le zero_le_one (min_le_left _ _)
    have hgap : 0 ≤ v - curve z.1 := sub_nonneg.mpr (horder z.1 ht)
    apply hmem z.1 ht
    constructor
    · exact le_add_of_nonneg_right (mul_nonneg hgap ha)
    · linarith only [mul_le_mul_of_nonneg_left hb hgap]
  have hcomp : Continuous (F ∘ path) := hF.comp_continuous hpath hpathD
  have hparam := intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (μ := volume) (f := fun (t : S) s => F (path (t, s))) hcomp 0 1
  have hprod := ((continuous_const (y := v)).sub hC).mul hparam
  apply continuousOn_iff_continuous_domRestrict.2
  convert hprod using 1
  funext t
  change (∫ w in curve t..v, F (t, w)) =
    (v - curve t) * ∫ s in (0 : ℝ)..1, F (path (t, s))
  have hchange : (∫ s in (0 : ℝ)..1, F (path (t, s))) =
      ∫ s in (0 : ℝ)..1, F (t, curve t + (v - curve t) * s) := by
    apply intervalIntegral.integral_congr
    intro s hs
    have hs' : 0 ≤ s ∧ s ≤ 1 := by simpa using hs
    simp only [path, clamp, min_eq_right hs'.2, max_eq_right hs'.1]
  rw [hchange]
  have h := intervalIntegral.smul_integral_comp_add_mul (fun w => F (t, w))
    (a := (0 : ℝ)) (b := 1) (v - curve t) (curve t)
  simpa only [smul_eq_mul, mul_zero, add_zero, mul_one, add_sub_cancel] using h.symm

/-- O2-MJ (RR-O2 §4.0, K4), the selected background radius differs
from half the incoming scale by at most its cubic source error plus
the matching width. The landed IIF-BG lapse bound gives the matching
incoming power for gamma on the same strip. -/
private theorem firstStrip_bootstrap_background_K4 {n : ℕ} (hn : 4 ≤ n)
    {Lambda : ℝ} (hLambda : Lambda < 0) :
    ∃ U E C : ℝ, 0 < U ∧ U ≤ 1 ∧ U ≤ bgSourceCutoff hn hLambda ∧
      0 < E ∧ E ≤ 1/16 ∧ 0 < C ∧
      ∀ eps uIn : ℝ, 0 < eps → eps ≤ E → uIn ∈ Ico (-U) 0 →
      let D := B0.toUV n '' B0.b0D uIn
      let r := bgCommonRadius hn hLambda uIn
      let g := bondiGamma D (bgCommonLapse hn hLambda uIn) r
      ∀ u v : ℝ, u ∈ Icc uIn (Elem.uEps eps) →
        vCurveEps (b0c n) Lambda eps u ≤ v →
        v ≤ vCurveEps (b0c n) Lambda eps (Elem.uEps eps) →
        let p := (u, B0.b0Vchart n v)
        |r p - |u| / 2| ≤ C * |u| ^ (b0c n ^ 2 + 2) ∧
        g p ≤ C * |u| ^ (-2 : ℝ) := by
  obtain ⟨CI,hCI,UI,hUI,_,_,HI⟩ := bgSource_regionI_radius_errors hn hLambda
  obtain ⟨UB,hUB,hUB1,hUBS,EB,hEB,hEB16,CB,hCB,HB⟩ := iifBg hn hLambda
  obtain ⟨Z,hZ,HW⟩ := firstStrip_uniform_source_width hn (b0Par_c_sq n hn) hLambda
  let Zpow := Z ^ (2 * n)
  obtain ⟨US,hUS,_,ES,hES,_,HS⟩ :=
    iifBg_firstStrip_source_split hn (b0Par_c_sq n hn) hLambda
  let U := min UB (min UI US)
  let E := min EB ES
  let C := CB + CI + Zpow / 2 + bgSourceCoefficient hn hLambda
  have hUB' : U ≤ UB := min_le_left _ _
  have hUI' : U ≤ UI := (min_le_right _ _).trans (min_le_left _ _)
  have hUS' : U ≤ US := (min_le_right _ _).trans (min_le_right _ _)
  have hEB' : E ≤ EB := min_le_left _ _
  have hES' : E ≤ ES := min_le_right _ _
  have hC0 := bgSourceCoefficient_pos hn hLambda
  have hZpow : 0 < Zpow := pow_pos hZ _
  have hC : 0 < C := by dsimp only [C]; positivity
  refine ⟨U,E,C,lt_min hUB (lt_min hUI hUS),hUB'.trans hUB1,
    hUB'.trans hUBS,lt_min hEB hES,hEB'.trans hEB16,hC,?_⟩
  intro eps uIn he heE huIn D r g u v hu hvlo hvhi p
  have hCone {X : ℝ} (hX : U ≤ X) : uIn ∈ Ico (-X) 0 :=
    ⟨(neg_le_neg hX).trans huIn.1,huIn.2⟩
  have hcut : |uIn| ≤ U := by rw [abs_of_neg huIn.2]; linarith only [huIn.1]
  have hu0 := hu.2.trans_lt (Elem.uEps_neg he)
  have he16 := heE.trans (hEB'.trans hEB16)
  have hce : cEps (b0c n) eps ≠ 0 :=
    mul_ne_zero (by linarith only [he16]) (b0Par_c_pos n hn).ne'
  have hv0 := hvhi.trans_lt
    (vCurveEps_neg (b0c n) Lambda eps _ hLambda hce (Elem.uEps_neg he))
  have hUp := abs_pos.mpr hu0.ne
  have hU1 : |u| ≤ 1 := by
    rw [abs_of_neg hu0]
    linarith only [huIn.1, hu.1, hUB'.trans hUB1]
  have hWidth := HW eps u v he he16 hu.2 hv0 hvlo
  have hvr : |v| ≤ Zpow * |u| ^ (b0c n ^ 2 + 2) := by
    have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    have hpower := pow_le_pow_left₀ (abs_nonneg (b0Vchart n v)) hWidth (2*n)
    rw [(background_chart_nat_weights hn hv0).1, mul_pow,
      ← Real.rpow_mul_natCast (abs_nonneg u)] at hpower
    push_cast at hpower
    rw [show (b0c n ^ 2 + 2) / (2 * (n : ℝ)) * (2 * (n : ℝ)) =
      b0c n ^ 2 + 2 by field_simp] at hpower
    exact hpower
  have hg := ((HB eps uIn he (heE.trans hEB') (hCone hUB')).1 u v hu hvlo hvhi).2.2.2.2.2.2.1
  let a := b0c n ^ 2
  have hX : 0 < |u| ^ (a + 2) := Real.rpow_pos_of_pos hUp _
  have hCB' : CB ≤ C := by dsimp only [C]; linarith only [hCI,hZpow,hC0]
  constructor
  · have hs := HS eps uIn u v he (heE.trans hES') (hcut.trans hUS') hu hvlo hvhi
    rcases hs.1 with hpI | hpII
    · have hrEq : r p = bgSourceRadius hn hLambda uIn (u,v) := by
        change bgSourceRadius hn hLambda uIn (u,B0.b0vOfV n (B0.b0Vchart n v)) = _
        rw [(background_power_chart 2 hn).leftInvOn hv0]
      have hraw := (HI uIn huIn.2 (hcut.trans hUI') (u,v) (hs.2 hpI)).1
      have hc1 := (b0Par_c_sq_mem n hn).1.2.le
      have hpow : |u| ^ 3 ≤ |u| ^ (a + 2) := by
        rw [← Real.rpow_natCast]
        exact Real.rpow_le_rpow_of_exponent_ge hUp hU1 (by dsimp [a]; linarith only [hc1])
      have heq : bgSourceRadius hn hLambda uIn (u,v) - |u|/2 =
          (bgSourceRadius hn hLambda uIn (u,v) - (v-u)/2) + v/2 := by
        rw [abs_of_neg hu0]
        ring
      rw [hrEq, heq]
      have htri := abs_add_le (bgSourceRadius hn hLambda uIn (u,v) - (v-u)/2) (v/2)
      rw [abs_div, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)] at htri
      have h1 := hraw.trans (mul_le_mul_of_nonneg_left hpow hCI.le)
      have h2 := div_le_div_of_nonneg_right hvr (by norm_num : (0 : ℝ) ≤ 2)
      have h3 : CI + Zpow / 2 ≤ C := by dsimp only [C]; linarith only [hCB,hC0]
      exact htri.trans (by
        linarith only [h1,h2,mul_le_mul_of_nonneg_right h3 hX.le])
    · have huSource := hCone (hUB'.trans hUBS)
      have ha0 : 0 < a := sq_pos_of_pos (b0Par_c_pos n hn)
      have hExp : 1+alphaC (b0c n)/a = a+2 := by
        dsimp only [a] at *
        rw [alphaC,mul_div_cancel_left₀ _ ha0.ne']
        ring
      have hreg : B0.regionII n Lambda uIn = CriticalCollapse.regionII (b0c n) Lambda uIn := by
        simp only [B0.regionII,CriticalCollapse.regionII,b0vC,b0K,b0z,zC,hExp,neg_mul,a]
      have hp : p ∈ B0.toUV n '' B0.regionII n Lambda uIn :=
        ⟨(u,v),hreg.symm ▸ hpII,rfl⟩
      have hr := (bgCommon_regionII_eq hn hLambda uIn huSource).2.1 hp
      obtain ⟨_,_,_,_,_,_,_,_,herr,_⟩ :=
        (bgSource_spec hn hLambda uIn huSource).2.1.2.2.2.2.2.1 p hp
      change |bgCommonRadius hn hLambda uIn p - |u|/2| ≤ _
      rw [hr]
      have hc : bgSourceCoefficient hn hLambda ≤ C := by
        dsimp only [C]
        linarith only [hCB,hCI,hZpow]
      have herr' : |bgSourceOutgoingRadius hn hLambda uIn p - |u|/2| ≤
          bgSourceCoefficient hn hLambda * |u|^(a+2) := by
        simpa only [p,abs_of_neg hu0] using herr
      exact herr'.trans (mul_le_mul_of_nonneg_right hc hX.le)
  · calc
      g p ≤ CB * |u| ^ a / (|u| ^ (a+2) + |p.2| ^ (2*(n:ℝ)-1)) := hg
      _ ≤ CB * |u| ^ a / |u| ^ (a+2) :=
        div_le_div_of_nonneg_left (by positivity) hX (le_add_of_nonneg_right (by positivity))
      _ = CB * |u| ^ (-2:ℝ) := by
        rw [mul_div_assoc, ← Real.rpow_sub hUp]
        congr 2
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hCB' (by positivity)

/-- BG-CEPS-JQ, Step 2 (L.119–121). Both terms of the background J1
integrand lie on the same closed first strip. The background radius
and lapse estimates control its absolute integral, including the
zero-length characteristic at the moving matching curve. -/
theorem firstStrip_backgroundJ1 {n : ℕ} (hn : 4 ≤ n) {Λ : ℝ} (hΛ : Λ < 0) :
    ∃ U E C : ℝ, 0 < U ∧ 0 < E ∧ 0 < C ∧
      ∀ ε uIn : ℝ, 0 < ε → ε ≤ E → uIn ∈ Ico (-U) 0 →
      let D := toUV n '' b0D uIn
      let r := bgCommonRadius hn hΛ uIn
      let γ := bondiGamma D (bgCommonLapse hn hΛ uIn) r
      ∀ u v : ℝ, u ∈ Icc uIn (uEps ε) →
        vCurveEps (b0c n) Λ ε u ≤ v →
        v ≤ vCurveEps (b0c n) Λ ε (uEps ε) →
        let b := uCurve (cEps (b0c n) ε) Λ v
        let F := fun t w : ℝ => (|Λ| / 2) * γ (t,b0Vchart n w) *
          (r (t,b0Vchart n w) - |t| / 2)
        IntervalIntegrable (fun t => F t v - F t (vCurveEps (b0c n) Λ ε t)) volume u b ∧
        (∫ t in u..b, |F t v - F t (vCurveEps (b0c n) Λ ε t)|) ≤ C * |u| ^ (2 - b0alpha n) := by
  obtain ⟨UK, EK, K, hUK, hUK1, hUKS, hEK, hEK16, hK, HK⟩ :=
    firstStrip_bootstrap_background_K4 hn hΛ
  obtain ⟨UR, hUR, _, _, ER, hER, _, HR⟩ := iifBg_firstStrip_radial_positive hn hΛ
  let U := min UK UR
  let E := min EK ER
  let C := |Λ| * K ^ 2
  have hΛpos := abs_pos.mpr hΛ.ne
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨U, E, C, lt_min hUK hUR, lt_min hEK hER, hC, ?_⟩
  intro ε uIn he heE huIn D r γ u v hu hvlo hvhi b F
  have heK := heE.trans (min_le_left EK ER)
  have heR := heE.trans (min_le_right EK ER)
  have huK : uIn ∈ Ico (-UK) 0 :=
    ⟨(neg_le_neg (min_le_left UK UR)).trans huIn.1, huIn.2⟩
  have huR : uIn ∈ Ico (-UR) 0 :=
    ⟨(neg_le_neg (min_le_right UK UR)).trans huIn.1, huIn.2⟩
  have huS : uIn ∈ Ico (-bgSourceCutoff hn hΛ) 0 :=
    ⟨(neg_le_neg hUKS).trans huK.1, huK.2⟩
  have hce : cEps (b0c n) ε ≠ 0 :=
    mul_ne_zero (by have := heK.trans hEK16; linarith) (b0Par_c_pos n hn).ne'
  obtain ⟨hb, hb0, _, _, _⟩ := firstStrip_vertical_segment (n := n) hΛ he hce hu hvlo hvhi
  have hv0 := hvhi.trans_lt (vCurveEps_neg (b0c n) Λ ε _ hΛ hce (uEps_neg he))
  let a := b0c n ^ 2
  have ha : 0 ≤ a := sq_nonneg _
  have hu0 : u < 0 := hb.1.trans_lt hb0
  have hU1 : |u| ≤ 1 := by rw [abs_of_neg hu0]; linarith only [huK.1, hu.1, hUK1]
  have hsol := bgSource_common_chart_solution hn hΛ uIn huS 2 le_rfl
  let curve := vCurveEps (b0c n) Λ ε
  have htS (t : ℝ) (ht : t ∈ Icc u b) : t ∈ Icc uIn (uEps ε) :=
    ⟨hu.1.trans ht.1, ht.2.trans hb.2⟩
  have htV (t : ℝ) (ht : t ∈ Icc u b) : curve t ≤ v := by
    dsimp only [curve]
    rw [firstStrip_epsilon_curve_eq hce]
    exact (vCurve_le_iff_le_uCurve hce hΛ (ht.2.trans_lt hb0) hv0).2 ht.2
  have hrad (t w : ℝ) (ht : t ∈ Icc u b) (hlo : curve t ≤ w) (hhi : w ≤ v) :
      (t,b0Vchart n w) ∈ D ∧ 0 < partialV D r (t,b0Vchart n w) := by
    obtain ⟨hdom, hrv⟩ := HR ε uIn he heR huR t w (htS t ht) hlo (hhi.trans hvhi)
    exact ⟨⟨(t,w), hdom, rfl⟩, hrv⟩
  have hwChart : Continuous (b0Vchart n) := by
    unfold b0Vchart
    exact (continuous_abs.rpow_const (fun _ => Or.inr (by positivity))).neg
  have hcurve : Continuous curve := by
    change Continuous (fun t => vCurveEps (b0c n) Λ ε t)
    simp only [epsilon_curve_monomial hce]
    exact (continuous_abs.rpow_const (fun _ => Or.inr (by positivity))).const_mul _ |>.neg
  have hResid {w : ℝ → ℝ} (hw : Continuous w)
      (hwL : ∀ t ∈ Icc u b, curve t ≤ w t) (hwR : ∀ t ∈ Icc u b, w t ≤ v) :
      ContinuousOn (fun t => F t (w t)) (Icc u b) := by
    let z : ℝ → ℝ × ℝ := fun t => (t,b0Vchart n (w t))
    have hz : Continuous z := continuous_id.prodMk (hwChart.comp hw)
    have hMap : MapsTo z (Icc u b) D := fun t ht => (hrad t (w t) ht (hwL t ht) (hwR t ht)).1
    have hΩ := hsol.2.2.1.continuousOn.comp hz.continuousOn hMap
    have hr := hsol.2.2.2.1.continuousOn.comp hz.continuousOn hMap
    have hrv := ((contDiffOn_partialV (n := 2) hsol.2.2.2.1 hsol.2.1).continuousOn).comp
      hz.continuousOn hMap
    have hγ := hΩ.div hrv fun t ht => (hrad t (w t) ht (hwL t ht) (hwR t ht)).2.ne'
    exact (continuousOn_const.mul hγ).mul (hr.sub (continuousOn_id.abs.div_const 2))
  have hContinuous := (hResid continuous_const htV (fun _ _ => le_rfl)).sub
    (hResid hcurve (fun _ _ => le_rfl) htV)
  have hterm (t w : ℝ) (ht : t ∈ Icc u b)
      (hlo : vCurveEps (b0c n) Λ ε t ≤ w)
      (hhi : w ≤ v) :
      |F t w| ≤ (C / 2) * |u| ^ a := by
    have ht0 := ht.2.trans_lt hb0
    have htpos := abs_pos.mpr ht0.ne
    have htu : |t| ≤ |u| := by rw [abs_of_neg ht0, abs_of_neg hu0]; exact neg_le_neg ht.1
    obtain ⟨hp, hrv⟩ := hrad t w ht hlo hhi
    have hγ : 0 < γ (t,b0Vchart n w) := div_pos (hsol.2.2.2.2.2.1 _ hp) hrv
    obtain ⟨hR, hG⟩ := HK ε uIn he heK huK t w (htS t ht) hlo (hhi.trans hvhi)
    dsimp only [F]
    rw [abs_mul, abs_mul, abs_of_nonneg (by positivity : 0 ≤ |Λ| / 2), abs_of_pos hγ]
    calc
      _ ≤ (|Λ| / 2) * (K * |t| ^ (-2 : ℝ)) * (K * |t| ^ (a + 2)) := by gcongr
      _ = (C / 2) * |t| ^ a := by
        have hpow : |t| ^ (-2 : ℝ) * |t| ^ (a + 2) = |t| ^ a := by
          rw [← Real.rpow_add htpos, show (-2 : ℝ) + (a + 2) = a by ring]
        dsimp only [C]
        rw [show |Λ| / 2 * (K * |t| ^ (-2 : ℝ)) * (K * |t| ^ (a + 2)) =
          (|Λ| * K ^ 2 / 2) * (|t| ^ (-2 : ℝ) * |t| ^ (a + 2)) by ring, hpow]
      _ ≤ (C / 2) * |u| ^ a :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (abs_nonneg t) htu ha) (by positivity)
  have hbound (t : ℝ) (ht : t ∈ Icc u b) :
      |F t v - F t (vCurveEps (b0c n) Λ ε t)| ≤ C * |u| ^ a := by
    have hF := hterm t v ht (htV t ht) le_rfl
    have hC' := hterm t (curve t) ht le_rfl (htV t ht)
    exact (abs_sub_le (F t v) 0 (F t (vCurveEps (b0c n) Λ ε t))).trans
      (by rw [sub_zero, zero_sub, abs_neg]; linarith only [hF, hC'])
  have hInt := intervalIntegral.norm_integral_le_of_norm_le_const
    (a := u) (b := b) (C := C * |u| ^ a)
    (f := fun t => |F t v - F t (vCurveEps (b0c n) Λ ε t)|) (by
      intro t ht
      rw [Set.uIoc_of_le hb.1] at ht
      simpa only [Real.norm_eq_abs, abs_abs] using hbound t ⟨ht.1.le, ht.2⟩)
  have hLength : |b - u| ≤ |u| := by
    rw [abs_of_nonneg (sub_nonneg.mpr hb.1), abs_of_neg hu0]
    linarith only [hb0]
  have hPower : 2 - b0alpha n ≤ a + 1 := by
    have hs := (b0Par_c_sq_mem n hn).1.1
    change 2 - a * (a + 1) ≤ a + 1
    nlinarith only [hs, sq_nonneg a]
  refine ⟨hContinuous.intervalIntegrable_of_Icc hb.1, ?_⟩
  calc
    _ ≤ ‖∫ t in u..b, |F t v - F t (vCurveEps (b0c n) Λ ε t)|‖ := by
      rw [Real.norm_eq_abs]
      exact le_abs_self _
    _ ≤ |b - u| * (C * |u| ^ a) := by simpa only [mul_comm] using hInt
    _ ≤ |u| * (C * |u| ^ a) := mul_le_mul_of_nonneg_right hLength (by positivity)
    _ = C * |u| ^ (a + 1) := by rw [Real.rpow_add (abs_pos.mpr hu0.ne), Real.rpow_one]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_ge (abs_pos.mpr hu0.ne) hU1 hPower) hC.le

/-- BG-CEPS-JQ (BG-CEPS §3, Step 4): the background J3 source has a
summable absolute integral on the closed moving characteristic in the
background power chart. The common-chart IIF-BG estimates suffice:
the scalar term costs at most an incoming half-power. -/
theorem firstStrip_backgroundJ3 {n : ℕ} (hn : 4 ≤ n) {Λ : ℝ} (hΛ : Λ < 0) :
    ∃ U E C : ℝ, 0 < U ∧ 0 < E ∧ 0 < C ∧
      ∀ ε uIn : ℝ, 0 < ε → ε ≤ E → uIn ∈ Ico (-U) 0 →
      let D := toUV n '' b0D uIn
      let Ω := bgCommonLapse hn hΛ uIn
      let φ := bgCommonScalar hn hΛ uIn
      ∀ u v : ℝ, u ∈ Icc uIn (uEps ε) →
        vCurveEps (b0c n) Λ ε u ≤ v →
        v ≤ vCurveEps (b0c n) Λ ε (uEps ε) →
        let b := uCurve (cEps (b0c n) ε) Λ v
        let J := fun t : ℝ =>
          ∫ W in b0Vchart n (vCurveEps (b0c n) Λ ε t)..b0Vchart n v,
            printedSourceDensity D Ω φ Λ (t, W)
        IntervalIntegrable J volume u b ∧
        (∫ t in u..b, |J t|) ≤ C * |u| ^ (2 - b0alpha n) := by
  obtain ⟨UI, hUI, hUI1, hUIS, E, hE, hE16, K, hK, HI⟩ := iifBg hn hΛ
  obtain ⟨US, hUS, _, HS⟩ := epsilon_curve_sixth hn (b0Par_c_sq n hn) hΛ
  obtain ⟨M, hM, HM⟩ := epsilon_curve_coefficient_uniform hn (b0Par_c_sq n hn) hΛ
  let U := min UI US
  let B := |Λ| / 2 * K + K ^ 2 + K ^ 2 * M ^ (1/2 : ℝ)
  have hB : 0 < B := by dsimp [B]; positivity
  refine ⟨U, E, 2 * B, lt_min hUI hUS, hE, by positivity, ?_⟩
  intro ε uIn he heE huIn D Ω φ u v hu hlow hhigh b J
  have he16 := heE.trans hE16
  have hn1 : 1 ≤ n := by omega
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  have huI : uIn ∈ Ico (-UI) 0 := ⟨(neg_le_neg (min_le_left UI US)).trans huIn.1, huIn.2⟩
  have huS : uIn ∈ Ico (-bgSourceCutoff hn hΛ) 0 :=
    ⟨(neg_le_neg hUIS).trans huI.1, huI.2⟩
  have huUS : |uIn| ≤ US := by
    rw [abs_of_neg huIn.2]
    exact (neg_le.mp huIn.1).trans (min_le_right UI US)
  have hce : cEps (b0c n) ε ≠ 0 :=
    mul_ne_zero (by linarith) (b0Par_c_pos n hn).ne'
  obtain ⟨hb, hb0, _, _, _⟩ := firstStrip_vertical_segment (n := n) hΛ he hce hu hlow hhigh
  have hv0 := hhigh.trans_lt (vCurveEps_neg (b0c n) Λ ε _ hΛ hce (uEps_neg he))
  let curve := vCurveEps (b0c n) Λ ε
  let a := fun t => b0Vchart n (curve t)
  let z := b0Vchart n v
  have hz : z < 0 := b0Vchart_neg hv0
  have htS (t : ℝ) (ht : t ∈ Icc u b) : t ∈ Icc uIn (uEps ε) :=
    ⟨hu.1.trans ht.1, ht.2.trans hb.2⟩
  have hcurve (t : ℝ) (ht : t ∈ Icc u b) : curve t ≤ v := by
    dsimp only [curve]
    rw [firstStrip_epsilon_curve_eq hce]
    exact (vCurve_le_iff_le_uCurve hce hΛ (ht.2.trans_lt hb0) hv0).2 ht.2
  have ha (t : ℝ) (ht : t ∈ Icc u b) : a t ≤ z :=
    (b0Vchart_le_iff hn1 ((hcurve t ht).trans_lt hv0) hv0).2 (hcurve t ht)
  have hmem (t : ℝ) (ht : t ∈ Icc u b) (w : ℝ) (hw : w ∈ Icc (a t) z) :
      (t, b0vOfV n w) ∈ b0D uIn ∧
      curve t ≤ b0vOfV n w ∧ b0vOfV n w ≤ v := by
    have hw0 := hw.2.trans_lt hz
    have hr0 := b0vOfV_neg (n := n) hw0
    have hInv := b0Vchart_b0vOfV hn1 hw0
    have hlo := (b0Vchart_le_iff hn1 ((hcurve t ht).trans_lt hv0) hr0).1 (by rw [hInv]; exact hw.1)
    have hhi := (b0Vchart_le_iff hn1 hr0 hv0).1 (by rw [hInv]; exact hw.2)
    have ht0 := ht.2.trans_lt hb0
    have hwidth := HS ε uIn t he he16 huUS (htS t ht)
    rw [abs_of_neg ((hcurve t ht).trans_lt hv0), abs_of_neg ht0] at hwidth
    exact ⟨⟨(htS t ht).1, (show t ≤ curve t by linarith).trans hlo, hr0⟩, hlo, hhi⟩
  have hcont : Continuous a := by
    have hraw : Continuous curve := by
      change Continuous (fun t => vCurveEps (b0c n) Λ ε t)
      simp only [epsilon_curve_monomial hce]
      exact (continuous_abs.rpow_const (fun _ => Or.inr (by positivity))).const_mul _ |>.neg
    exact (continuous_abs.rpow_const (fun _ => Or.inr (by positivity))).neg.comp hraw
  have hsol := bgSource_common_chart_solution hn hΛ uIn huS 2 le_rfl
  have hJCont : ContinuousOn J (Icc u b) :=
    firstStrip_J3_continuous_integral (D := D) hcont.continuousOn ha
      (fun t ht w hw => ⟨(t,b0vOfV n w),(hmem t ht w hw).1,
        Prod.ext rfl (b0Vchart_b0vOfV hn1 (hw.2.trans_lt hz))⟩)
      (printedDensity_continuous hsol (Subset.rfl))
  have hslice (t : ℝ) (ht : t ∈ Icc u b) : |J t| ≤ B * |t| ^ (-1/2 : ℝ) := by
    have ht0 := ht.2.trans_lt hb0
    have htP := abs_pos.mpr ht0.ne
    have ht1 : |t| ≤ 1 := by
      rw [abs_of_neg ht0]
      linarith only [huI.1, (htS t ht).1, hUI1]
    let d := b0c n ^ 2
    let L := |a t|
    let A := |Λ| / 2 * K + K ^ 2
    have ha0 := (ha t ht).trans_lt hz
    have hL : 0 ≤ L := abs_nonneg _
    have hRaw : |curve t| ≤ M * |t| ^ (2 : ℝ) := by
      obtain ⟨hpos, hle⟩ := HM ε he.le he16
      change |vCurveEps (b0c n) Λ ε t| ≤ _
      rw [epsilon_curve_monomial hce, abs_neg, abs_of_nonneg (by positivity)]
      exact mul_le_mul hle (Real.rpow_le_rpow_of_exponent_ge htP ht1 (by nlinarith only [sq_nonneg (cEps (b0c n) ε)]))
        (by positivity) (by linarith)
    have hL1 : L ≤ 1 := by
      have hw := HS ε uIn t he he16 huUS (htS t ht)
      dsimp only [L, a, b0Vchart]
      rw [abs_neg, abs_of_nonneg (by positivity)]
      exact Real.rpow_le_one (abs_nonneg _) (by linarith only [ht1, hw]) (by positivity)
    have hLn : L ^ (n : ℝ) ≤ M ^ (1/2 : ℝ) * |t| := by
      dsimp only [L, a, b0Vchart]
      rw [abs_neg, abs_of_nonneg (by positivity), ← Real.rpow_mul (abs_nonneg _),
        show 1 / (2 * (n : ℝ)) * n = 1/2 by field_simp]
      have h := Real.rpow_le_rpow (abs_nonneg _) hRaw (by norm_num : 0 ≤ (1/2 : ℝ))
      rwa [Real.mul_rpow (by linarith) (by positivity), ← Real.rpow_mul (abs_nonneg t),
        show (2 : ℝ) * (1/2) = 1 by norm_num, Real.rpow_one] at h
    have hDensity (w : ℝ) (hw : w ∈ Icc (a t) z) :
        |printedSourceDensity D Ω φ Λ (t, w)| ≤
          A + K ^ 2 * L ^ ((n : ℝ) - 1) * |t| ^ (-3/2 : ℝ) := by
      have hw0 := hw.2.trans_lt hz
      have hwL : |w| ≤ L := by rw [show L = |a t| from rfl, abs_of_neg hw0, abs_of_neg ha0]; exact neg_le_neg hw.1
      obtain ⟨_, hlo, hhi⟩ := hmem t ht w hw
      have row := (HI ε uIn he heE huI).1 t (b0vOfV n w) (htS t ht) hlo (hhi.trans hhigh)
      dsimp only at row
      rw [b0Vchart_b0vOfV hn1 hw0] at row
      obtain ⟨_, _, _, _, hΩ, _, _, hUφ, hVφ⟩ := row
      have hΩ0 : 0 < Ω (t,w) := hsol.2.2.2.2.2.1 _
        ⟨(t,b0vOfV n w),(hmem t ht w hw).1,Prod.ext rfl (b0Vchart_b0vOfV hn1 hw0)⟩
      have hΩK : Ω (t,w) ≤ K := hΩ.trans
        (mul_le_of_le_one_right hK.le (Real.rpow_le_one htP.le ht1 (sq_nonneg _)))
      have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn1
      have hW := Real.rpow_le_rpow (abs_nonneg w) hwL (sub_nonneg.mpr hnR)
      have hVφ' := hVφ.trans (mul_le_mul_of_nonneg_left
        (add_le_add_left (mul_le_mul_of_nonneg_right hW (Real.rpow_nonneg htP.le _)) _) hK.le)
      have hprod := mul_le_mul hUφ hVφ' (abs_nonneg _) (by positivity :
        0 ≤ K * |t| ^ (-1 : ℝ))
      have hpow1 : |t| ^ (-1 : ℝ) * |t| ^ (-1/2 : ℝ) = |t| ^ (-3/2 : ℝ) := by
        rw [← Real.rpow_add htP]; norm_num
      have hpow2 : |t| ^ (-1 : ℝ) * |t| ^ (d + 1) = |t| ^ d := by
        rw [← Real.rpow_add htP, show -1 + (d + 1) = d by ring]
      change |partialU D φ (t,w)| * |partialV D φ (t,w)| ≤
        K * |t| ^ (-1 : ℝ) * (K * (L ^ ((n : ℝ) - 1) * |t| ^ (-1/2 : ℝ) + |t| ^ (d + 1))) at hprod
      have heq : K * |t| ^ (-1 : ℝ) *
          (K * (L ^ ((n : ℝ) - 1) * |t| ^ (-1/2 : ℝ) + |t| ^ (d + 1))) =
          K ^ 2 * L ^ ((n : ℝ) - 1) * |t| ^ (-3/2 : ℝ) + K ^ 2 * |t| ^ d := by
        rw [← hpow1, ← hpow2]; ring
      rw [heq] at hprod
      have hd1 : |t| ^ d ≤ 1 := Real.rpow_le_one htP.le ht1 (sq_nonneg _)
      calc
        _ ≤ |Λ| / 2 * Ω (t,w) + |partialU D φ (t,w)| * |partialV D φ (t,w)| := by
          unfold printedSourceDensity
          simpa only [abs_mul, abs_of_pos hΩ0, abs_div, abs_of_nonneg (by norm_num : 0 ≤ (2 : ℝ)),
            sub_zero, zero_sub, abs_neg] using
            (abs_sub_le (Λ / 2 * Ω (t,w)) 0 (partialU D φ (t,w) * partialV D φ (t,w)))
        _ ≤ _ := by
          dsimp only [A]
          linarith only [mul_le_mul_of_nonneg_left hΩK (show 0 ≤ |Λ| / 2 by positivity), hprod,
            mul_le_of_le_one_right (sq_nonneg K) hd1]
    have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const
      (a := a t) (b := z) (C := A + K ^ 2 * L ^ ((n : ℝ) - 1) * |t| ^ (-3/2 : ℝ))
      (f := fun w => printedSourceDensity D Ω φ Λ (t, w)) (by
        intro w hw
        rw [uIoc_of_le (ha t ht)] at hw
        simpa only [Real.norm_eq_abs] using hDensity w ⟨hw.1.le, hw.2⟩)
    have hlen : |z - a t| ≤ L := by
      rw [abs_of_nonneg (sub_nonneg.mpr (ha t ht)), show L = |a t| from rfl, abs_of_neg ha0]
      linarith
    have hLp : L * L ^ ((n : ℝ) - 1) = L ^ (n : ℝ) := by
      nth_rw 1 [← Real.rpow_one L]
      rw [← Real.rpow_add (show 0 < L by exact abs_pos.mpr ha0.ne),
        show 1 + ((n : ℝ) - 1) = n by ring]
    have htPow : |t| * |t| ^ (-3/2 : ℝ) = |t| ^ (-1/2 : ℝ) := by
      nth_rw 1 [← Real.rpow_one |t|]
      rw [← Real.rpow_add htP]; norm_num
    have htPow1 : 1 ≤ |t| ^ (-1/2 : ℝ) := by
      nth_rw 1 [← Real.rpow_zero |t|]
      exact Real.rpow_le_rpow_of_exponent_ge htP ht1 (by norm_num)
    calc
      _ ≤ |z - a t| * (A + K ^ 2 * L ^ ((n : ℝ) - 1) * |t| ^ (-3/2 : ℝ)) := by
        simpa only [J, a, z, Real.norm_eq_abs, mul_comm] using hnorm
      _ ≤ L * (A + K ^ 2 * L ^ ((n : ℝ) - 1) * |t| ^ (-3/2 : ℝ)) :=
        mul_le_mul_of_nonneg_right hlen (by dsimp only [A]; positivity)
      _ = A * L + K ^ 2 * L ^ (n : ℝ) * |t| ^ (-3/2 : ℝ) := by rw [← hLp]; ring
      _ ≤ A * |t| ^ (-1/2 : ℝ) +
          K ^ 2 * (M ^ (1/2 : ℝ) * |t|) * |t| ^ (-3/2 : ℝ) := by
        exact add_le_add (mul_le_mul_of_nonneg_left (hL1.trans htPow1) (by dsimp [A]; positivity))
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hLn (sq_nonneg K)) (by positivity))
      _ = B * |t| ^ (-1/2 : ℝ) := by rw [← htPow]; dsimp only [B, A]; ring
  have hInt : IntervalIntegrable J volume u b := hJCont.intervalIntegrable_of_Icc hb.1
  have hPt := bgCepsJq_negativePowerIntegral hb.1 hb0 (by norm_num : 0 < (1/2 : ℝ)) hB.le
    hInt.abs (fun t ht => by simpa only [abs_abs, show (1/2 : ℝ)-1 = -1/2 by norm_num] using hslice t ht)
  have hu1 : |u| ≤ 1 := by rw [abs_of_neg (hb.1.trans_lt hb0)]; linarith only [hu.1, huI.1, hUI1]
  have hExp : 2 - b0alpha n ≤ 1/2 := by
    have := (b0Par_c_sq_mem n hn).1.1
    change 2 - b0c n ^ 2 * (b0c n ^ 2 + 1) ≤ _
    nlinarith only [this, sq_nonneg (b0c n ^ 2 - 7/8)]
  refine ⟨hInt, (le_abs_self _).trans (hPt.trans ?_)⟩
  rw [div_eq_mul_inv, show (1/2 : ℝ)⁻¹ = 2 by norm_num, mul_comm _ (2 : ℝ), ← mul_assoc]
  exact mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_ge (abs_pos.mpr (hb.1.trans_lt hb0).ne) hu1 hExp) (by positivity)

/-- BG-CEPS-JQ, Step 4. The J3 density in the background chart pulls
back the raw density with the exact Jacobian. The equivalence of the
two closed-slice integrals includes the degenerate matching slice. -/
theorem firstStrip_backgroundJ3_changeChart {n : ℕ} (hn : 4 ≤ n) {Λ : ℝ}
    (hΛ : Λ < 0) {uIn : ℝ} (huIn : uIn ∈ Ico (-bgSourceCutoff hn hΛ) 0)
    {t l v : ℝ} (ht : uIn ≤ t) (htl : t ≤ l) (hlv : l ≤ v) (hv : v < 0) :
    let D := toUV n '' b0D uIn
    (∫ W in b0Vchart n l..b0Vchart n v,
        printedSourceDensity D (bgCommonLapse hn hΛ uIn)
          (bgCommonScalar hn hΛ uIn) Λ (t,W)) =
      ∫ w in l..v, printedSourceDensity (b0D uIn) (bgSourceLapse hn hΛ uIn)
        (bgSourceScalar hn hΛ uIn) Λ (t,w) := by
  intro D
  let raw := printedSourceDensity (b0D uIn) (bgSourceLapse hn hΛ uIn)
    (bgSourceScalar hn hΛ uIn) Λ
  let F := b0vOfV n
  let G := fun W : ℝ => 2 * (n : ℝ) * |W| ^ (2 * (n : ℝ) - 1)
  let a := b0Vchart n l
  let b := b0Vchart n v
  have hn1 : 1 ≤ n := by omega
  have hl := hlv.trans_lt hv
  have hb : b < 0 := b0Vchart_neg hv
  have hab : a ≤ b := (b0Vchart_le_iff hn1 hl hv).2 hlv
  have hc := background_power_chart 2 hn
  have hends : F a = l ∧ F b = v := ⟨hc.leftInvOn hl,hc.leftInvOn hv⟩
  have hmap (W : ℝ) (hW : W ∈ Icc a b) : F W ∈ Icc l v := by
    have hW0 := hW.2.trans_lt hb
    have hF := b0vOfV_neg (n := n) hW0
    have hinv := b0Vchart_b0vOfV hn1 hW0
    exact ⟨(b0Vchart_le_iff hn1 hl hF).1 (by rw [hinv]; exact hW.1),
      (b0Vchart_le_iff hn1 hF hv).1 (by rw [hinv]; exact hW.2)⟩
  have hSol := (bgSource_solution hn hΛ uIn huIn).1 2 le_rfl
  have hRawCont : ContinuousOn (fun w => raw (t,w)) (F '' uIcc a b) := by
    apply (printedDensity_continuous hSol (Subset.rfl)).comp
      (continuous_const.prodMk continuous_id).continuousOn
    rintro w ⟨W,hW,rfl⟩
    rw [uIcc_of_le hab] at hW
    exact ⟨ht, htl.trans (hmap W hW).1, (hmap W hW).2.trans_lt hv⟩
  have hDer (W : ℝ) (hW : W ∈ uIcc a b) : HasDerivAt F (G W) W := by
    rw [uIcc_of_le hab] at hW
    have hW0 := hW.2.trans_lt hb
    have hfd : DifferentiableWithinAt ℝ F (Iio 0) W :=
      hc.contDiffOn_inv.differentiableOn (by norm_num) W hW0
    have hder := (hfd.hasDerivWithinAt.hasDerivAt (Iio_mem_nhds hW0))
    rwa [background_inverse_power_jacobian n hW0] at hder
  have hCont : Continuous G := by
    have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn1
    exact (continuous_abs.rpow_const (fun _ => Or.inr (by linarith))).const_mul _
  have hChange := intervalIntegral.integral_comp_mul_deriv' hDer hCont.continuousOn hRawCont
  rw [hends.1,hends.2] at hChange
  refine Eq.trans (intervalIntegral.integral_congr ?_) hChange
  intro W hW
  rw [uIcc_of_le hab] at hW
  have hW0 := hW.2.trans_lt hb
  have hFW := hmap W hW
  have hp : (t,F W) ∈ b0D uIn := ⟨ht,htl.trans hFW.1,hFW.2.trans_lt hv⟩
  have hpChart : toUV n (t,F W) = (t,W) := Prod.ext rfl (b0Vchart_b0vOfV hn1 hW0)
  have hP := bgCommon_pullback_partials hn hΛ uIn huIn
    (hSol.2.2.2.2.1.of_le (by norm_num)) (t,F W) hp
  rw [hpChart] at hP
  obtain ⟨hU,hV⟩ := hP
  change partialU D (bgCommonScalar hn hΛ uIn) (t,W) = _ at hU
  change partialV D (bgCommonScalar hn hΛ uIn) (t,W) =
    G W * partialV (b0D uIn) (bgSourceScalar hn hΛ uIn) (t,F W) at hV
  have hΩ : bgCommonLapse hn hΛ uIn (t,W) =
      bgSourceLapse hn hΛ uIn (t,F W) * G W := by
    unfold bgCommonLapse
    rw [background_inverse_power_jacobian n hW0]
  dsimp only [raw, Function.comp_apply, printedSourceDensity]
  rw [hΩ,hU,hV]
  ring


/-- BG-CEPS-JQ, Step 2. The radius residual times the quotient lapse
has the same value in the raw and common charts. The nonzero
Jacobian cancels in the lapse-to-radius-derivative ratio. -/
theorem firstStrip_backgroundJ1_changeChart {n : ℕ} (hn : 4 ≤ n) {Λ : ℝ}
    (hΛ : Λ < 0) {uIn : ℝ} (huIn : uIn ∈ Ico (-bgSourceCutoff hn hΛ) 0)
    {p : ℝ × ℝ} (hp : p ∈ b0D uIn) :
    let D := toUV n '' b0D uIn
    let r := bgCommonRadius hn hΛ uIn
    let γ := bondiGamma D (bgCommonLapse hn hΛ uIn) r
    γ (toUV n p) * (r (toUV n p) - |p.1| / 2) =
      Model2.renormLapse (b0D uIn) (bgSourceLapse hn hΛ uIn)
        (bgSourceRadius hn hΛ uIn) p * (bgSourceRadius hn hΛ uIn p - |p.1| / 2) := by
  intro D r γ
  let W := b0Vchart n p.2
  let J := 2 * (n : ℝ) * |W| ^ (2 * (n : ℝ) - 1)
  have hv := hp.2.2
  have hW : W < 0 := b0Vchart_neg hv
  have hInv := (background_power_chart 2 hn).leftInvOn hv
  have hSol := (bgSource_solution hn hΛ uIn huIn).1 2 le_rfl
  have hrV := (bgCommon_pullback_partials hn hΛ uIn huIn
    (hSol.2.2.2.1.of_le (by norm_num)) p hp).2
  change partialV D r (toUV n p) = J * partialV (b0D uIn) (bgSourceRadius hn hΛ uIn) p at hrV
  have hR : r (toUV n p) = bgSourceRadius hn hΛ uIn p := by
    change bgSourceRadius hn hΛ uIn (p.1,b0vOfV n W) = _
    rw [hInv]
  have hO : bgCommonLapse hn hΛ uIn (toUV n p) = bgSourceLapse hn hΛ uIn p * J := by
    change bgSourceLapse hn hΛ uIn (p.1,b0vOfV n W) * derivWithin (b0vOfV n) (Iio 0) W = _
    rw [hInv, background_inverse_power_jacobian n hW]
  have hnR : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hJ : J ≠ 0 := (mul_pos (by positivity : 0 < 2 * (n : ℝ))
    (Real.rpow_pos_of_pos (abs_pos.mpr hW.ne) _)).ne'
  dsimp only [γ, bondiGamma, Model2.renormLapse]
  rw [hR,hO,hrV,mul_comm J, mul_div_mul_right _ _ hJ]

end CriticalCollapse.Cond.BgCepsJq
