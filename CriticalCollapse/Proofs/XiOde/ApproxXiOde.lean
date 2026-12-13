module

public import Mathlib
public import CriticalCollapse.Proofs.SideS3.LocalLeibniz

@[expose] public section

/-!
# The approximate xi ODE in Region II

Graph node `P:main-proposition-region-ii#approx-xi-ode`.
Source: `source/amendments/main-2026-12-04.tex` L.1221–1225 (domain),
L.1298–1302 (C), L.1336–1357 (approximate system and initial data),
L.1360–1369 (integration, moving-endpoint differentiation, and the ODE).

The full theorem is `approxXiOde`. Regularity is only `ContDiffOn` on the
source domain, and derivatives are the frozen `partialU`/`partialV`.
The moving-endpoint rule is proved by straightening the integration segment,
differentiating a fixed integral, and applying vertical FTC. Compact curved
strips and continuity handle boundary points and exhaust the half-open region.

The two fixed-slice/algebra lemmas from unlanded `NcFix/ApproxXiLeibniz.lean`
are copied below; that module is not imported.
-/

namespace CriticalCollapse
namespace XiOde

open Set Filter Topology MeasureTheory

/-- Graph node P:main-proposition-region-ii#approx-xi-ode (L.1361–1363):
differentiation of a fixed integral on a closed parameter rectangle. The
extension used in the proof is constructed from within-interval derivatives. -/
theorem hasDerivWithinAt_integral_rectangle
    {F F' : ℝ → ℝ → ℝ} {a b c d x : ℝ}
    (hab : a ≤ b) (hcd : c ≤ d) (hx : x ∈ Icc a b)
    (hc : ContinuousOn (Function.uncurry F) (Icc a b ×ˢ Icc c d))
    (hc' : ContinuousOn (Function.uncurry F') (Icc a b ×ˢ Icc c d))
    (hd : ∀ r ∈ Icc a b, ∀ s ∈ Icc c d,
      HasDerivWithinAt (fun r => F r s) (F' r s) (Icc a b) r) :
    HasDerivWithinAt (fun r => ∫ s in c..d, F r s)
      (∫ s in c..d, F' x s) (Icc a b) x := by
  let cr : ℝ → ℝ := fun r => max a (min r b)
  let cs : ℝ → ℝ := fun s => max c (min s d)
  have hcr : Continuous cr := continuous_const.max (continuous_id.min continuous_const)
  have hcs : Continuous cs := continuous_const.max (continuous_id.min continuous_const)
  have hcrm : ∀ r, cr r ∈ Icc a b := fun r => ⟨le_max_left _ _,max_le hab (min_le_right _ _)⟩
  have hcsm : ∀ s, cs s ∈ Icc c d := fun s => ⟨le_max_left _ _,max_le hcd (min_le_right _ _)⟩
  have hcre : ∀ r ∈ Icc a b, cr r = r := fun r hr => by
    simp only [cr,min_eq_left hr.2,max_eq_right hr.1]
  have hcse : ∀ s ∈ Icc c d, cs s = s := fun s hs => by
    simp only [cs,min_eq_left hs.2,max_eq_right hs.1]
  let E : ℝ → ℝ → ℝ := fun r s => Abel.arctanExt
    (fun r => F r (cs s)) (fun r => F' r (cs s)) a b r
  let E' : ℝ → ℝ → ℝ := fun r s => F' (cr r) (cs s)*(1/(1+(r-cr r)^2))
  have hFc : Continuous (fun q : ℝ × ℝ => F (cr q.1) (cs q.2)) :=
    hc.comp_continuous ((hcr.comp continuous_fst).prodMk (hcs.comp continuous_snd))
      (fun q => ⟨hcrm _,hcsm _⟩)
  have hF'c : Continuous (fun q : ℝ × ℝ => F' (cr q.1) (cs q.2)) :=
    hc'.comp_continuous ((hcr.comp continuous_fst).prodMk (hcs.comp continuous_snd))
      (fun q => ⟨hcrm _,hcsm _⟩)
  have hEc : Continuous (Function.uncurry E) := by
    change Continuous (fun q : ℝ × ℝ => F (cr q.1) (cs q.2)+
      F' (cr q.1) (cs q.2)*Real.arctan (q.1-cr q.1))
    exact hFc.add (hF'c.mul
      (Real.continuous_arctan.comp (continuous_fst.sub (hcr.comp continuous_fst))))
  have hE'c : Continuous (Function.uncurry E') := by
    change Continuous (fun q : ℝ × ℝ => F' (cr q.1) (cs q.2)*(1/(1+(q.1-cr q.1)^2)))
    exact hF'c.mul (continuous_const.div (by fun_prop) (fun q => by positivity))
  have hEd : ∀ r s, HasDerivAt (fun r => E r s) (E' r s) r := by
    intro r s
    exact Abel.hasDerivAt_arctanExt hab (fun y hy => hd y hy (cs s) (hcsm s)) r
  have hEeq : ∀ r ∈ Icc a b, ∀ s ∈ Icc c d, E r s = F r s := by
    intro r hr s hs
    dsimp [E,Abel.arctanExt]
    rw [show max a (min r b) = r from hcre r hr,hcse s hs]
    simp
  have hE'eq : ∀ s ∈ Icc c d, E' x s = F' x s := by
    intro s hs
    simp [E',hcre x hx,hcse s hs]
  have h := SideS2.hasDerivAt_movingIntegral hEc hE'c hEd
    (hasDerivAt_const x c) (hasDerivAt_const x d)
  simp only [mul_zero, add_zero, sub_zero] at h
  have he : ∀ r ∈ Icc a b, (∫ s in c..d, F r s) = ∫ s in c..d, E r s := by
    intro r hr
    exact intervalIntegral.integral_congr fun s hs =>
      (hEeq r hr s (by simpa [uIcc_of_le hcd] using hs)).symm
  have hi : (∫ s in c..d, E' x s) = ∫ s in c..d, F' x s :=
    intervalIntegral.integral_congr fun s hs => hE'eq s (by simpa [uIcc_of_le hcd] using hs)
  rw [hi] at h
  exact h.hasDerivWithinAt.congr_of_mem he hx

/-- Graph node P:main-proposition-region-ii#approx-xi-ode (L.1362):
a within-domain differential evaluated on a coordinate vector. -/
theorem differential_pair {D : Set (ℝ × ℝ)} {q : ℝ × ℝ → ℝ}
    (p : ℝ × ℝ) (r s : ℝ) :
    fderivWithin ℝ q D p (r,s) = r * partialU D q p + s * partialV D q p := by
  have he : (r,s) = r • ((1,0) : ℝ × ℝ) + s • ((0,1) : ℝ × ℝ) := by ext <;> simp
  rw [he, map_add, map_smul, map_smul]
  rfl

/-- Graph node P:main-proposition-region-ii#approx-xi-ode (L.1361–1363):
the moving-lower-endpoint Leibniz rule on a curved domain, including
one-sided parameter endpoints. All regularity is within the domain. -/
theorem hasDerivWithinAt_movingLower
    {D : Set (ℝ × ℝ)} {q : ℝ × ℝ → ℝ} {lo loD : ℝ → ℝ}
    {a b x v : ℝ} (hab : a ≤ b) (hx : x ∈ Icc a b)
    (hD : UniqueDiffOn ℝ D) (hq : ContDiffOn ℝ 1 q D)
    (hloc : ContinuousOn lo (Icc a b)) (hloDc : ContinuousOn loD (Icc a b))
    (hlo : ∀ t ∈ Icc a b, HasDerivWithinAt lo (loD t) (Icc a b) t)
    (hmap : ∀ t ∈ Icc a b, ∀ s ∈ Icc (0 : ℝ) 1,
      (t,lo t + (v-lo t)*s) ∈ D) :
    HasDerivWithinAt (fun t => ∫ y in lo t..v, q (t,y))
      ((∫ y in lo x..v, partialU D q (x,y)) - loD x * q (x,lo x)) (Icc a b) x := by
  let P : ℝ × ℝ → ℝ × ℝ := fun p => (p.1,lo p.1+(v-lo p.1)*p.2)
  let R : Set (ℝ × ℝ) := Icc a b ×ˢ Icc (0 : ℝ) 1
  have hP : ContinuousOn P R := continuousOn_fst.prodMk
    ((hloc.comp continuousOn_fst (fun _ hp => hp.1)).add
      ((continuousOn_const.sub (hloc.comp continuousOn_fst (fun _ hp => hp.1))).mul continuousOn_snd))
  have hPm : MapsTo P R D := fun p hp => hmap p.1 hp.1 p.2 hp.2
  have hqc : ContinuousOn (fun p => q (P p)) R := hq.continuousOn.comp hP hPm
  have hqUc : ContinuousOn (fun p => partialU D q (P p)) R :=
    ((hq.continuousOn_fderivWithin hD (by norm_num)).clm_apply continuousOn_const).comp hP hPm
  have hqVc : ContinuousOn (fun p => partialV D q (P p)) R :=
    ((hq.continuousOn_fderivWithin hD (by norm_num)).clm_apply continuousOn_const).comp hP hPm
  have hlc : ContinuousOn (fun p : ℝ × ℝ => lo p.1) R :=
    hloc.comp continuousOn_fst (fun _ hp => hp.1)
  have hldc : ContinuousOn (fun p : ℝ × ℝ => loD p.1) R :=
    hloDc.comp continuousOn_fst (fun _ hp => hp.1)
  let H : ℝ → ℝ → ℝ := fun t s => (v-lo t)*q (P (t,s))
  let K : ℝ → ℝ → ℝ := fun t s => -loD t*q (P (t,s)) +
    (v-lo t)*(partialU D q (P (t,s)) + loD t*(1-s)*partialV D q (P (t,s)))
  have hHc : ContinuousOn (Function.uncurry H) R := (continuousOn_const.sub hlc).mul hqc
  have hKc : ContinuousOn (Function.uncurry K) R :=
    (hldc.neg.mul hqc).add ((continuousOn_const.sub hlc).mul
      (hqUc.add ((hldc.mul (continuousOn_const.sub continuousOn_snd)).mul hqVc)))
  have hdq : ∀ t ∈ Icc a b, ∀ s ∈ Icc (0 : ℝ) 1,
      HasDerivWithinAt (fun t => q (P (t,s)))
        (partialU D q (P (t,s)) + loD t*(1-s)*partialV D q (P (t,s))) (Icc a b) t := by
    intro t ht s hs
    have hz : HasDerivWithinAt (fun t => lo t+(v-lo t)*s)
        (loD t*(1-s)) (Icc a b) t := by
      convert (hlo t ht).add (((hlo t ht).const_sub v).mul_const s) using 1
      ring
    have hp := (hasDerivWithinAt_id t (Icc a b)).prodMk hz
    have hh := ((hq.differentiableOn (by norm_num)) _ (hmap t ht s hs)).hasFDerivWithinAt
      |>.comp_hasDerivWithinAt t hp (fun r hr => hmap r hr s hs)
    simpa only [Function.comp_def, P, differential_pair, one_mul, id_eq] using hh
  have hdH : ∀ t ∈ Icc a b, ∀ s ∈ Icc (0 : ℝ) 1,
      HasDerivWithinAt (fun t => H t s) (K t s) (Icc a b) t := by
    intro t ht s hs
    exact ((hlo t ht).const_sub v).mul (hdq t ht s hs)
  have hi := hasDerivWithinAt_integral_rectangle hab (by norm_num) hx hHc hKc hdH
  have he : ∀ t, (∫ s in (0 : ℝ)..1, H t s) = ∫ y in lo t..v, q (t,y) := by
    intro t
    dsimp [H,P]
    rw [intervalIntegral.integral_const_mul]
    simpa using intervalIntegral.smul_integral_comp_add_mul
      (fun y => q (t,y)) (a := 0) (b := 1) (v-lo t) (lo t)
  have hsc : ContinuousOn (fun s => K x s) (Icc (0 : ℝ) 1) :=
    hKc.comp (continuousOn_const.prodMk continuousOn_id) (fun _ hs => ⟨hx,hs⟩)
  have hsu : ContinuousOn (fun s => (v-lo x)*partialU D q (P (x,s))) (Icc (0 : ℝ) 1) :=
    (hqUc.comp (continuousOn_const.prodMk continuousOn_id) (fun _ hs => ⟨hx,hs⟩)).const_mul _
  have hsJ : ContinuousOn (fun s => loD x*(1-s)*q (P (x,s))) (Icc (0 : ℝ) 1) :=
    (continuousOn_const.mul (continuousOn_const.sub continuousOn_id)).mul
      (hqc.comp (continuousOn_const.prodMk continuousOn_id) (fun _ hs => ⟨hx,hs⟩))
  have hsD : ∀ s ∈ Ioo (0 : ℝ) 1, HasDerivAt (fun s => loD x*(1-s)*q (P (x,s)))
      (K x s - (v-lo x)*partialU D q (P (x,s))) s := by
    intro s hs
    have hz : HasDerivWithinAt (fun s => (x,lo x+(v-lo x)*s))
        (0,v-lo x) (Icc (0 : ℝ) 1) s := by
      simpa only [id_eq, mul_one] using (hasDerivWithinAt_const s (Icc (0 : ℝ) 1) x).prodMk
        (((hasDerivWithinAt_id s (Icc (0 : ℝ) 1)).const_mul (v-lo x)).const_add (lo x))
    have hd := ((hq.differentiableOn (by norm_num)) _ (hmap x hx s ⟨hs.1.le,hs.2.le⟩)).hasFDerivWithinAt
      |>.comp_hasDerivWithinAt s hz (fun r hr => hmap x hx r hr)
    have hd' : HasDerivAt (fun s => q (P (x,s)))
        ((v-lo x)*partialV D q (P (x,s))) s := by
      simpa only [Function.comp_def, P, differential_pair, zero_mul, zero_add]
        using hd.hasDerivAt (Icc_mem_nhds hs.1 hs.2)
    convert ((((hasDerivAt_id s).const_sub 1).const_mul (loD x)).mul hd') using 1
    · funext r
      simp only [Pi.mul_apply, id_eq]
    · dsimp [K]
      ring
  have hj := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (by norm_num : (0 : ℝ) ≤ 1)
    hsJ hsD ((hsc.sub hsu).intervalIntegrable_of_Icc (by norm_num))
  rw [intervalIntegral.integral_sub (hsc.intervalIntegrable_of_Icc (by norm_num))
    (hsu.intervalIntegrable_of_Icc (by norm_num))] at hj
  have heu : (∫ s in (0 : ℝ)..1, (v-lo x)*partialU D q (P (x,s))) =
      ∫ y in lo x..v, partialU D q (x,y) := by
    dsimp [P]
    rw [intervalIntegral.integral_const_mul]
    simpa using intervalIntegral.smul_integral_comp_add_mul
      (fun y => partialU D q (x,y)) (a := 0) (b := 1) (v-lo x) (lo x)
  rw [heu] at hj
  simp only [P, mul_one, sub_self, mul_zero, add_zero, mul_zero, zero_mul, zero_sub] at hj
  rw [show (∫ s in (0 : ℝ)..1, K x s) =
    (∫ y in lo x..v, partialU D q (x,y)) - loD x*q (x,lo x) by linarith] at hi
  simpa only [he] using hi

/-- The compact curved strips used in the approximate system of
`main-2026-12-04.tex` L.1336–1369. The upper endpoint can be zero or any
smaller fixed value; compact u-subintervals exhaust the source region. -/
def curvedStrip (a b top : ℝ) (lo : ℝ → ℝ) : Set (ℝ × ℝ) :=
  {p | p.1 ∈ Icc a b ∧ p.2 ∈ Icc (lo p.1) top}

/-- Affine vertical parametrization of the curved strip from source
L.1336–1369 by the closed unit interval. -/
def stripParam (top : ℝ) (lo : ℝ → ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (p.1,lo p.1+(top-lo p.1)*p.2)

/-- Graph node P:main-proposition-region-ii#approx-xi-ode (L.1360):
the vertical parametrization covers exactly the curved strip. -/
theorem stripParam_image {a b top : ℝ} {lo : ℝ → ℝ}
    (hwidth : ∀ t ∈ Icc a b, lo t < top) :
    stripParam top lo '' (Icc a b ×ˢ Icc (0 : ℝ) 1) = curvedStrip a b top lo := by
  ext p
  constructor
  · rintro ⟨r,hr,rfl⟩
    refine ⟨hr.1,?_,?_⟩
    · dsimp [stripParam]
      nlinarith [hwidth r.1 hr.1,hr.2.1]
    · dsimp [stripParam]
      nlinarith [hwidth r.1 hr.1,hr.2.2]
  · intro hp
    have hw : 0 < top-lo p.1 := sub_pos.mpr (hwidth p.1 hp.1)
    refine ⟨(p.1,(p.2-lo p.1)/(top-lo p.1)),⟨hp.1,?_,?_⟩,?_⟩
    · exact div_nonneg (sub_nonneg.mpr hp.2.1) hw.le
    · exact (div_le_one hw).mpr (sub_le_sub_right hp.2.2 _)
    · ext <;> simp only [stripParam]
      field_simp
      ring

/-- Graph node P:main-proposition-region-ii#approx-xi-ode (L.1360–1369):
a C¹ lower boundary and positive width give unique within-domain derivatives,
including at corners. This is geometry, not a regularity premise on solutions. -/
theorem uniqueDiffOn_curvedStrip {a b top : ℝ} {lo loD : ℝ → ℝ}
    (hab : a < b) (hwidth : ∀ t ∈ Icc a b, lo t < top)
    (hlo : ∀ t ∈ Icc a b, HasDerivWithinAt lo (loD t) (Icc a b) t) :
    UniqueDiffOn ℝ (curvedStrip a b top lo) := by
  let R : Set (ℝ × ℝ) := Icc a b ×ˢ Icc (0 : ℝ) 1
  let L : ℝ × ℝ → (ℝ × ℝ →L[ℝ] ℝ × ℝ) := fun p =>
    (ContinuousLinearMap.fst ℝ ℝ ℝ).prod
      ((loD p.1*(1-p.2)) • ContinuousLinearMap.fst ℝ ℝ ℝ +
        (top-lo p.1) • ContinuousLinearMap.snd ℝ ℝ ℝ)
  have hd : ∀ p ∈ R, HasFDerivWithinAt (stripParam top lo) (L p) R p := by
    intro p hp
    have hf : HasFDerivWithinAt (fun r : ℝ × ℝ => r.1)
        (ContinuousLinearMap.fst ℝ ℝ ℝ) R p := hasFDerivWithinAt_fst
    have hs : HasFDerivWithinAt (fun r : ℝ × ℝ => r.2)
        (ContinuousLinearMap.snd ℝ ℝ ℝ) R p := hasFDerivWithinAt_snd
    have hl := (hlo p.1 hp.1).comp_hasFDerivWithinAt p hf (fun _ hr => hr.1)
    have hz := hl.add ((hl.const_sub top).mul hs)
    have heL : (ContinuousLinearMap.fst ℝ ℝ ℝ).prod
        (loD p.1 • ContinuousLinearMap.fst ℝ ℝ ℝ +
          ((top-lo p.1) • ContinuousLinearMap.snd ℝ ℝ ℝ +
            p.2 • -(loD p.1 • ContinuousLinearMap.fst ℝ ℝ ℝ))) = L p := by
      apply DFunLike.ext
      intro r
      apply Prod.ext
      · rfl
      · change loD p.1*r.1 + ((top-lo p.1)*r.2 + p.2*(-(loD p.1*r.1))) =
          loD p.1*(1-p.2)*r.1+(top-lo p.1)*r.2
        ring
    simpa only [Function.comp_def,Pi.add_apply,Pi.mul_apply,stripParam] using!
      (hf.prodMk hz).congr_fderiv heL
  have hs : ∀ p ∈ R, DenseRange (L p) := by
    intro p hp
    apply Function.Surjective.denseRange
    intro r
    have hw : top-lo p.1 ≠ 0 := (sub_pos.mpr (hwidth p.1 hp.1)).ne'
    refine ⟨(r.1,(r.2-loD p.1*(1-p.2)*r.1)/(top-lo p.1)),?_⟩
    ext
    · simp [L]
    · change loD p.1*(1-p.2)*r.1 + (top-lo p.1)*
        ((r.2-loD p.1*(1-p.2)*r.1)/(top-lo p.1)) = r.2
      field_simp
      ring
  have hu := ((uniqueDiffOn_Icc hab).prod uniqueDiffOn_Icc_zero_one).image hd hs
  rwa [stripParam_image hwidth] at hu

/-- Graph node P:main-proposition-region-ii#approx-xi-ode (L.1363–1366):
FTC on a vertical segment with the frozen within-domain derivative. -/
theorem integrate_partialV {D : Set (ℝ × ℝ)} {f : ℝ × ℝ → ℝ} {u a b : ℝ}
    (hab : a ≤ b) (hD : UniqueDiffOn ℝ D) (hf : ContDiffOn ℝ 1 f D)
    (hseg : ∀ y ∈ Icc a b, (u,y) ∈ D) :
    (∫ y in a..b, partialV D f (u,y)) = f (u,b)-f (u,a) := by
  have hc : ContinuousOn (fun y => f (u,y)) (Icc a b) :=
    hf.continuousOn.comp (continuousOn_const.prodMk continuousOn_id) hseg
  have hdc : ContinuousOn (fun y => partialV D f (u,y)) (Icc a b) :=
    ((hf.continuousOn_fderivWithin hD (by norm_num)).clm_apply continuousOn_const).comp
      (continuousOn_const.prodMk continuousOn_id) hseg
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab hc _
    (ContinuousOn.intervalIntegrable_of_Icc hab hdc)
  intro y hy
  have hd := ((hf.differentiableOn (by norm_num)) _ (hseg y ⟨hy.1.le,hy.2.le⟩)).hasFDerivWithinAt
    |>.comp_hasDerivWithinAt y
      ((hasDerivWithinAt_const y (Icc a b) u).prodMk (hasDerivWithinAt_id y (Icc a b))) hseg
  exact hd.hasDerivAt (Icc_mem_nhds hy.1 hy.2)

/-- Graph node P:main-proposition-region-ii#approx-xi-ode (L.1360–1361):
integrating the logarithmic approximate equation and using xi=1 on C
produces the exponential integral identity, without assuming it as data. -/
theorem exp_integral_of_dvLog {D : Set (ℝ × ℝ)} {xi q : ℝ × ℝ → ℝ} {u a b : ℝ}
    (hab : a ≤ b) (hD : UniqueDiffOn ℝ D)
    (hxi : ContDiffOn ℝ 1 xi D) (hpos : ∀ p ∈ D, 0 < xi p)
    (hdv : ∀ p ∈ D, partialV D (fun p => Real.log (xi p)) p = q p)
    (hseg : ∀ y ∈ Icc a b, (u,y) ∈ D) (hinit : xi (u,a) = 1) :
    xi (u,b) = Real.exp (∫ y in a..b, q (u,y)) := by
  have hlog := hxi.log (fun p hp => (hpos p hp).ne')
  have hi := integrate_partialV hab hD hlog hseg
  have he : (∫ y in a..b, q (u,y)) = ∫ y in a..b, partialV D (fun p => Real.log (xi p)) (u,y) :=
    intervalIntegral.integral_congr fun y hy => (hdv (u,y) (hseg y (by simpa [uIcc_of_le hab] using hy))).symm
  rw [← he, hinit,Real.log_one,sub_zero] at hi
  rw [hi,Real.exp_log (hpos _ (hseg b ⟨hab,le_rfl⟩))]

/-- Graph node P:main-proposition-region-ii#approx-xi-ode (L.1363–1368):
fundamental theorem step for the u-differentiated approximate system.
If the integrand on a fixed v-slice is `C` times the v derivative of xi,
then its interval integral is `C` times the endpoint difference of xi.
This is the fixed-slice integration used after the moving-endpoint Leibniz
rule in L.1363-L.1368. -/
theorem integrate_duTheta_of_vDerivative
    {a b C : ℝ} {duTheta xi : ℝ → ℝ}
    (hEq : ∀ x ∈ Set.uIcc a b, duTheta x = C * deriv xi x)
    (hXi : ∀ x ∈ Set.uIcc a b, HasDerivAt xi (deriv xi x) x)
    (hInt : IntervalIntegrable (deriv xi) MeasureTheory.volume a b) :
    ∫ x in a..b, duTheta x = C * (xi b - xi a) := by
  calc
    ∫ x in a..b, duTheta x = ∫ x in a..b, C * deriv xi x :=
      intervalIntegral.integral_congr hEq
    _ = C * ∫ x in a..b, deriv xi x := intervalIntegral.integral_const_mul C _
    _ = C * (xi b - xi a) := by
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hXi hInt]

/-- Graph node P:main-proposition-region-ii#approx-xi-ode (L.1366–1369):
the algebraic C-data reduction at the end of the approximate-xi
calculation.  The remaining analytic input is precisely the derivative of the
integrated identity with its moving lower endpoint; see the node proof at
L.1360-L.1369. -/
theorem approxXiOde_of_integrated_system
    {u xiVal : ℝ} {xiFun : ℝ → ℝ}
    {xiU qC vCPrime gammaC Lambda cSq alpha : ℝ}
    (hu : u < 0) (hLambda : Lambda < 0) (hvPrime : vCPrime ≠ 0)
    (hxiU : xiU = 1)
    (hqC : qC = (cSq + alpha) / (|u| * vCPrime))
    (hgammaC : gammaC = 4 / |Lambda| * |u| ^ (-alpha))
    (hint : HasDerivAt xiFun (xiVal * (-vCPrime * qC +
      Lambda / 4 * u * gammaC * (xiVal - xiU))) u) :
    HasDerivAt xiFun
      (|u|⁻¹ * xiVal * ((xiVal - 1) * |u| ^ (2 - alpha) - cSq - alpha)) u := by
  have huAbs : |u| = -u := abs_of_neg hu
  have hLambdaAbs : |Lambda| = -Lambda := abs_of_neg hLambda
  have huAbsPos : 0 < |u| := abs_pos.mpr hu.ne
  have hden : |u| * vCPrime ≠ 0 := mul_ne_zero (ne_of_gt huAbsPos) hvPrime
  have hterm : -vCPrime * qC = -(cSq + alpha) / |u| := by
    rw [hqC]
    field_simp
  have hpow : |u| ^ (-alpha) * |u| = |u| ^ (1 - alpha) := by
    calc
      |u| ^ (-alpha) * |u| = |u| ^ (-alpha) * |u| ^ (1 : ℝ) := by rw [Real.rpow_one]
      _ = |u| ^ (-alpha + 1) := (Real.rpow_add huAbsPos _ _).symm
      _ = |u| ^ (1 - alpha) := by congr 1; ring
  have hscale : Lambda / 4 * u * gammaC = |u| ^ (1 - alpha) := by
    calc
      Lambda / 4 * u * gammaC = |u| ^ (-alpha) * |u| := by
        rw [hgammaC, hLambdaAbs, huAbs]
        field_simp [ne_of_lt hLambda]
      _ = |u| ^ (1 - alpha) := hpow
  have hderiv : HasDerivAt xiFun
      (xiVal * (-vCPrime * qC + Lambda / 4 * u * gammaC * (xiVal - xiU))) u := hint
  convert hderiv using 1
  rw [hxiU, hterm, hscale]
  have hpow2 : |u|⁻¹ * |u| ^ (2 - alpha) = |u| ^ (1 - alpha) := by
    calc
      |u|⁻¹ * |u| ^ (2 - alpha) = |u| ^ (-1 : ℝ) * |u| ^ (2 - alpha) := by
        rw [Real.rpow_neg_one]
      _ = |u| ^ (-1 + (2 - alpha)) := (Real.rpow_add huAbsPos _ _).symm
      _ = |u| ^ (1 - alpha) := by congr 1; ring
  rw [← hpow2]
  rw [abs_of_neg hu]
  field_simp [ne_of_lt hu]
  ring

/-- Minimal unfrozen carrier for the approximate system and its C-data,
`main-2026-12-04.tex` L.1336–1357. The unknowns are xi and
q=(theta² d_v r)_a. The lapse normalization is inserted explicitly into the
u-equation. Classical C¹ means ContDiffOn on the curved strip. -/
structure ApproximateSystem (a b top Lambda cSq alpha : ℝ) (vC : ℝ → ℝ) where
  xi : ℝ × ℝ → ℝ
  q : ℝ × ℝ → ℝ
  xi_regular : ContDiffOn ℝ 1 xi (curvedStrip a b top vC)
  q_regular : ContDiffOn ℝ 1 q (curvedStrip a b top vC)
  xi_positive : ∀ p ∈ curvedStrip a b top vC, 0 < xi p
  v_equation : ∀ p ∈ curvedStrip a b top vC,
    partialV (curvedStrip a b top vC) (fun p => Real.log (xi p)) p = q p
  u_equation : ∀ p ∈ curvedStrip a b top vC,
    partialU (curvedStrip a b top vC) q p =
      Lambda/4*p.1*(4/ |Lambda| * |p.1|^(-alpha))*partialV (curvedStrip a b top vC) xi p
  xi_C : ∀ t ∈ Icc a b, xi (t,vC t) = 1
  q_C : ∀ t ∈ Icc a b, q (t,vC t) =
    (cSq+alpha)/(|t| * derivWithin vC (Icc a b) t)

/-- Graph node P:main-proposition-region-ii#approx-xi-ode (L.1361–1366):
the previously missing derivative, derived from the integrated identity,
the moving-endpoint rule, the approximate u-equation and vertical FTC. -/
theorem approxXiDerivative_of_integratedSystem
    {D : Set (ℝ × ℝ)} {q xi : ℝ × ℝ → ℝ} {lo loD : ℝ → ℝ}
    {a b u v C : ℝ} (hu : u ∈ Ioo a b)
    (hD : UniqueDiffOn ℝ D) (hq : ContDiffOn ℝ 1 q D) (hxi : ContDiffOn ℝ 1 xi D)
    (hloc : ContinuousOn lo (Icc a b)) (hloDc : ContinuousOn loD (Icc a b))
    (hlo : ∀ t ∈ Icc a b, HasDerivWithinAt lo (loD t) (Icc a b) t)
    (hmap : ∀ t ∈ Icc a b, ∀ s ∈ Icc (0 : ℝ) 1,
      (t,lo t+(v-lo t)*s) ∈ D)
    (hlov : lo u ≤ v)
    (hseg : ∀ y ∈ Icc (lo u) v, (u,y) ∈ D)
    (he : ∀ t ∈ Icc a b, xi (t,v) = Real.exp (∫ y in lo t..v, q (t,y)))
    (hpde : ∀ y ∈ Icc (lo u) v, partialU D q (u,y) = C*partialV D xi (u,y)) :
    HasDerivAt (fun t => xi (t,v))
      (xi (u,v)*(-loD u*q (u,lo u)+C*(xi (u,v)-xi (u,lo u)))) u := by
  have huI : u ∈ Icc a b := ⟨hu.1.le,hu.2.le⟩
  have hd := (hasDerivWithinAt_movingLower (hu.1.trans hu.2).le huI hD hq hloc hloDc hlo hmap)
    |>.hasDerivAt (Icc_mem_nhds hu.1 hu.2)
  have hint : (∫ y in lo u..v, partialU D q (u,y)) = C*(xi (u,v)-xi (u,lo u)) := by
    calc
      _ = ∫ y in lo u..v, C*partialV D xi (u,y) :=
        intervalIntegral.integral_congr fun y hy => hpde y (by simpa [uIcc_of_le hlov] using hy)
      _ = C*∫ y in lo u..v, partialV D xi (u,y) := intervalIntegral.integral_const_mul C _
      _ = _ := by rw [integrate_partialV hlov hD hxi hseg]
  have hevent : (fun t => xi (t,v)) =ᶠ[𝓝 u]
      (fun t => Real.exp (∫ y in lo t..v, q (t,y))) :=
    eventually_of_mem (Icc_mem_nhds hu.1 hu.2) he
  have h := hd.exp.congr_of_eventuallyEq hevent
  convert h using 1
  rw [← he u huI,hint]
  ring


/-- Graph node P:main-proposition-region-ii#approx-xi-ode (L.1360–1369):
the ODE in the interior u-range, derived from the system rather than
assuming the derivative of the integrated identity. -/
theorem approxXiOde_interior
    {a b top Lambda cSq alpha : ℝ} {vC : ℝ → ℝ}
    (hab : a < b) (hb : b < 0) (hLambda : Lambda < 0)
    (hvc : ContDiffOn ℝ 1 vC (Icc a b))
    (hwidth : ∀ t ∈ Icc a b, vC t < top)
    (hvcD : ∀ t ∈ Icc a b, derivWithin vC (Icc a b) t ≠ 0)
    (S : ApproximateSystem a b top Lambda cSq alpha vC)
    {u v : ℝ} (hu : u ∈ Ioo a b) (hv : vC u < v) (hvtop : v ≤ top) :
    partialU (curvedStrip a b top vC) S.xi (u,v) =
      |u|⁻¹ * S.xi (u,v) * ((S.xi (u,v)-1)* |u|^(2-alpha)-cSq-alpha) := by
  let D := curvedStrip a b top vC
  let vCD := derivWithin vC (Icc a b)
  have hvcder : ∀ t ∈ Icc a b, HasDerivWithinAt vC (vCD t) (Icc a b) t :=
    fun t ht => ((hvc.differentiableOn (by norm_num)) t ht).hasDerivWithinAt
  have hD : UniqueDiffOn ℝ D := uniqueDiffOn_curvedStrip hab hwidth hvcder
  have huI : u ∈ Icc a b := ⟨hu.1.le,hu.2.le⟩
  have hvcAt : ContinuousAt vC u :=
    (hvc.continuousOn u huI).continuousAt (Icc_mem_nhds hu.1 hu.2)
  have hnI : ∀ᶠ t in 𝓝 u, t ∈ Icc a b := Icc_mem_nhds hu.1 hu.2
  have hn : ∀ᶠ t in 𝓝 u, t ∈ Icc a b ∧ vC t < v :=
    hnI.and (hvcAt.eventually (Iio_mem_nhds hv))
  obtain ⟨r,hr,hball⟩ := Metric.eventually_nhds_iff_ball.mp hn
  let A := u-r/2
  let B := u+r/2
  have hAB : A < B := by dsimp [A,B]; linarith
  have huAB : u ∈ Ioo A B := by dsimp [A,B]; constructor <;> linarith
  have hpatch : ∀ t ∈ Icc A B, t ∈ Icc a b ∧ vC t < v := by
    intro t ht
    apply hball t
    rw [Metric.mem_ball,Real.dist_eq,abs_lt]
    dsimp [A,B] at ht
    constructor <;> linarith [ht.1,ht.2]
  have hsub : Icc A B ⊆ Icc a b := fun t ht => (hpatch t ht).1
  have hseg : ∀ t ∈ Icc A B, ∀ y ∈ Icc (vC t) v, (t,y) ∈ D :=
    fun t ht y hy => ⟨hsub ht,hy.1,hy.2.trans hvtop⟩
  have hmap : ∀ t ∈ Icc A B, ∀ s ∈ Icc (0 : ℝ) 1,
      (t,vC t+(v-vC t)*s) ∈ D := by
    intro t ht s hs
    apply hseg t ht
    constructor <;> nlinarith [(hpatch t ht).2,hs.1,hs.2]
  have he : ∀ t ∈ Icc A B, S.xi (t,v) = Real.exp (∫ y in vC t..v, S.q (t,y)) :=
    fun t ht => exp_integral_of_dvLog (hpatch t ht).2.le hD S.xi_regular S.xi_positive
      S.v_equation (hseg t ht) (S.xi_C t (hsub ht))
  have hraw := approxXiDerivative_of_integratedSystem
    (C := Lambda/4*u*(4/ |Lambda| * |u|^(-alpha))) huAB hD S.q_regular S.xi_regular
    (hvc.continuousOn.mono hsub)
    ((hvc.continuousOn_derivWithin (uniqueDiffOn_Icc hab) (by norm_num)).mono hsub)
    (fun t ht => (hvcder t (hsub ht)).mono hsub) hmap hv.le
    (hseg u ⟨huAB.1.le,huAB.2.le⟩) he
    (fun y hy => S.u_equation (u,y) (hseg u ⟨huAB.1.le,huAB.2.le⟩ y hy))
  have hfinal := approxXiOde_of_integrated_system (hu.2.trans hb) hLambda (hvcD u huI)
    (S.xi_C u huI) (S.q_C u huI) rfl hraw
  have hsl := ((S.xi_regular.differentiableOn (by norm_num)) (u,v)
    (hseg u ⟨huAB.1.le,huAB.2.le⟩ v ⟨hv.le,le_rfl⟩)).hasFDerivWithinAt
    |>.comp_hasDerivWithinAt u
      ((hasDerivWithinAt_id u (Icc A B)).prodMk (hasDerivWithinAt_const u (Icc A B) v))
      (fun t ht => hseg t ht v ⟨(hpatch t ht).2.le,le_rfl⟩)
  exact (hsl.hasDerivAt (Icc_mem_nhds huAB.1 huAB.2)).unique hfinal

/-- Graph node P:main-proposition-region-ii#approx-xi-ode (L.1369):
the complete ODE on every compact curved strip. Continuity extends the
interior calculation to C and all corners, using the frozen partialU. -/
theorem approxXiOde_curvedStrip
    {a b top Lambda cSq alpha : ℝ} {vC : ℝ → ℝ}
    (hab : a < b) (hb : b < 0) (hLambda : Lambda < 0)
    (hvc : ContDiffOn ℝ 1 vC (Icc a b))
    (hwidth : ∀ t ∈ Icc a b, vC t < top)
    (hvcD : ∀ t ∈ Icc a b, derivWithin vC (Icc a b) t ≠ 0)
    (S : ApproximateSystem a b top Lambda cSq alpha vC) :
    ∀ p ∈ curvedStrip a b top vC,
      partialU (curvedStrip a b top vC) S.xi p =
        |p.1|⁻¹ * S.xi p * ((S.xi p-1)* |p.1|^(2-alpha)-cSq-alpha) := by
  let D := curvedStrip a b top vC
  let R : Set (ℝ × ℝ) := Icc a b ×ˢ Icc (0 : ℝ) 1
  let R0 : Set (ℝ × ℝ) := Ioo a b ×ˢ Ioo (0 : ℝ) 1
  have hD : UniqueDiffOn ℝ D := uniqueDiffOn_curvedStrip hab hwidth
    (fun t ht => ((hvc.differentiableOn (by norm_num)) t ht).hasDerivWithinAt)
  have hP : ContinuousOn (stripParam top vC) R := continuousOn_fst.prodMk
    ((hvc.continuousOn.comp continuousOn_fst (fun _ hp => hp.1)).add
      ((continuousOn_const.sub (hvc.continuousOn.comp continuousOn_fst (fun _ hp => hp.1))).mul
        continuousOn_snd))
  have hPm : MapsTo (stripParam top vC) R D := by
    intro p hp
    change stripParam top vC p ∈ curvedStrip a b top vC
    rw [← stripParam_image hwidth]
    exact mem_image_of_mem _ hp
  have hFc : ContinuousOn (partialU D S.xi) D :=
    (S.xi_regular.continuousOn_fderivWithin hD (by norm_num)).clm_apply continuousOn_const
  have hAbs : ContinuousOn (fun p : ℝ × ℝ => |p.1|) D :=
    (continuous_abs.comp continuous_fst).continuousOn
  have hnz : ∀ p ∈ D, |p.1| ≠ 0 := fun p hp => abs_ne_zero.mpr (hp.1.2.trans_lt hb).ne
  have hPow : ContinuousOn (fun p : ℝ × ℝ => |p.1|^(2-alpha)) D :=
    hAbs.rpow_const (fun p hp => Or.inl (hnz p hp))
  have hGc : ContinuousOn (fun p : ℝ × ℝ =>
      |p.1|⁻¹ * S.xi p * ((S.xi p-1)* |p.1|^(2-alpha)-cSq-alpha)) D :=
    ((hAbs.inv₀ hnz).mul S.xi_regular.continuousOn).mul
      ((((S.xi_regular.continuousOn.sub continuousOn_const).mul hPow).sub continuousOn_const).sub
        continuousOn_const)
  have he : EqOn (fun p => partialU D S.xi (stripParam top vC p))
      (fun p => |p.1|⁻¹ * S.xi (stripParam top vC p) *
        ((S.xi (stripParam top vC p)-1)* |p.1|^(2-alpha)-cSq-alpha)) R0 := by
    intro p hp
    apply approxXiOde_interior hab hb hLambda hvc hwidth hvcD S hp.1 _ _
    · nlinarith [hwidth p.1 ⟨hp.1.1.le,hp.1.2.le⟩,hp.2.1]
    · nlinarith [hwidth p.1 ⟨hp.1.1.le,hp.1.2.le⟩,hp.2.2]
  have hsub : R0 ⊆ R := fun p hp => ⟨⟨hp.1.1.le,hp.1.2.le⟩,⟨hp.2.1.le,hp.2.2.le⟩⟩
  have hclosure : R ⊆ closure R0 := by
    simp only [R,R0,closure_prod_eq,closure_Ioo hab.ne,closure_Ioo (by norm_num : (0 : ℝ) ≠ 1)]
    exact Subset.rfl
  have heR := he.of_subset_closure (hFc.comp hP hPm) (hGc.comp hP hPm) hsub hclosure
  intro p hp
  rw [← stripParam_image hwidth] at hp
  obtain ⟨r,hr,rfl⟩ := hp
  exact heR hr


/-- The actual half-open Region II, `main-2026-12-04.tex` L.1221–1225.
The cone v=0 is excluded, as in the source. -/
def regionII (a : ℝ) (vC : ℝ → ℝ) : Set (ℝ × ℝ) :=
  {p | p.1 ∈ Ico a 0 ∧ p.2 ∈ Ico (vC p.1) 0}

/-- Minimal unfrozen approximate-system carrier on the entire source region,
`main-2026-12-04.tex` L.1336–1357. Curve derivatives are taken within u<0;
all solution derivatives are the frozen within-Region-II derivatives. -/
structure RegionApproximateSystem (a Lambda cSq alpha : ℝ) (vC : ℝ → ℝ) where
  xi : ℝ × ℝ → ℝ
  q : ℝ × ℝ → ℝ
  xi_regular : ContDiffOn ℝ 1 xi (regionII a vC)
  q_regular : ContDiffOn ℝ 1 q (regionII a vC)
  xi_positive : ∀ p ∈ regionII a vC, 0 < xi p
  v_equation : ∀ p ∈ regionII a vC,
    partialV (regionII a vC) (fun p => Real.log (xi p)) p = q p
  u_equation : ∀ p ∈ regionII a vC,
    partialU (regionII a vC) q p =
      Lambda/4*p.1*(4/ |Lambda| * |p.1|^(-alpha))*partialV (regionII a vC) xi p
  xi_C : ∀ t ∈ Ico a 0, xi (t,vC t) = 1
  q_C : ∀ t ∈ Ico a 0, q (t,vC t) =
    (cSq+alpha)/(|t| * derivWithin vC (Iio 0) t)

/-- Graph node P:main-proposition-region-ii#approx-xi-ode (L.1360–1369):
restricting a differential to a smaller domain with unique derivatives
preserves both frozen partials, also at boundary points. -/
theorem partials_restrict {D E : Set (ℝ × ℝ)} {f : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (hsub : E ⊆ D) (hE : UniqueDiffWithinAt ℝ E p)
    (hf : DifferentiableWithinAt ℝ f D p) :
    partialU E f p = partialU D f p ∧ partialV E f p = partialV D f p := by
  have he := fderivWithin_subset hsub hE hf
  exact ⟨congrArg (fun L : ℝ × ℝ →L[ℝ] ℝ => L (1,0)) he,
    congrArg (fun L : ℝ × ℝ →L[ℝ] ℝ => L (0,1)) he⟩

/-- Graph node P:main-proposition-region-ii#approx-xi-ode (L.1369):
compact-strip exhaustion gives the ODE everywhere in the half-open source
region, including the initial curve. Only domain regularity is assumed. -/
theorem approxXiOde_region
    {a Lambda cSq alpha : ℝ} {vC : ℝ → ℝ}
    (hLambda : Lambda < 0) (hvc : ContDiffOn ℝ 1 vC (Iio 0))
    (hmono : MonotoneOn vC (Iio 0))
    (hvcD : ∀ t < 0, derivWithin vC (Iio 0) t ≠ 0)
    (S : RegionApproximateSystem a Lambda cSq alpha vC) :
    ∀ p ∈ regionII a vC, partialU (regionII a vC) S.xi p =
      |p.1|⁻¹ * S.xi p * ((S.xi p-1)* |p.1|^(2-alpha)-cSq-alpha) := by
  intro p hp
  let top := p.2/2
  have hvtop : p.2 < top := by dsimp [top]; linarith [hp.2.2]
  have htop : top < 0 := by dsimp [top]; linarith [hp.2.2]
  have hvcAt : ContinuousAt vC p.1 :=
    (hvc.continuousOn p.1 hp.1.2).continuousAt (Iio_mem_nhds hp.1.2)
  have hn0 : ∀ᶠ t in 𝓝 p.1, t < 0 := Iio_mem_nhds hp.1.2
  have hn : ∀ᶠ t in 𝓝 p.1, t < 0 ∧ vC t < top :=
    hn0.and (hvcAt.eventually (Iio_mem_nhds (hp.2.1.trans_lt hvtop)))
  obtain ⟨r,hr,hball⟩ := Metric.eventually_nhds_iff_ball.mp hn
  let b := p.1+r/2
  have hpb : p.1 < b := by dsimp [b]; linarith
  have hbb : b ∈ Metric.ball p.1 r := by
    rw [Metric.mem_ball,Real.dist_eq,abs_lt]
    dsimp [b]
    constructor <;> linarith
  have hb : b < 0 := (hball b hbb).1
  have hbt : vC b < top := (hball b hbb).2
  have hab : a < b := hp.1.1.trans_lt hpb
  have hI0 : Icc a b ⊆ Iio (0 : ℝ) := fun t ht => ht.2.trans_lt hb
  have hwidth : ∀ t ∈ Icc a b, vC t < top :=
    fun t ht => (hmono (hI0 ht) hb ht.2).trans_lt hbt
  have hvcLocal := hvc.mono hI0
  have hdEq : ∀ t ∈ Icc a b, derivWithin vC (Icc a b) t = derivWithin vC (Iio 0) t :=
    fun t ht => derivWithin_subset hI0 (uniqueDiffOn_Icc hab t ht)
      ((hvc.differentiableOn (by norm_num)) t (hI0 ht))
  have hvcDLocal : ∀ t ∈ Icc a b, derivWithin vC (Icc a b) t ≠ 0 := by
    intro t ht
    rw [hdEq t ht]
    exact hvcD t (hI0 ht)
  let E := curvedStrip a b top vC
  have hsub : E ⊆ regionII a vC := fun q hq =>
    ⟨⟨hq.1.1,hq.1.2.trans_lt hb⟩,⟨hq.2.1,hq.2.2.trans_lt htop⟩⟩
  have hE : UniqueDiffOn ℝ E := uniqueDiffOn_curvedStrip hab hwidth
    (fun t ht => ((hvcLocal.differentiableOn (by norm_num)) t ht).hasDerivWithinAt)
  have hlog := S.xi_regular.log (fun q hq => (S.xi_positive q hq).ne')
  let T : ApproximateSystem a b top Lambda cSq alpha vC := {
    xi := S.xi
    q := S.q
    xi_regular := S.xi_regular.mono hsub
    q_regular := S.q_regular.mono hsub
    xi_positive := fun q hq => S.xi_positive q (hsub hq)
    v_equation := by
      intro q hq
      exact (partials_restrict hsub (hE q hq)
        ((hlog.differentiableOn (by norm_num)) q (hsub hq))).2.trans (S.v_equation q (hsub hq))
    u_equation := by
      intro q hq
      rw [(partials_restrict hsub (hE q hq)
        ((S.q_regular.differentiableOn (by norm_num)) q (hsub hq))).1,
        (partials_restrict hsub (hE q hq)
        ((S.xi_regular.differentiableOn (by norm_num)) q (hsub hq))).2]
      exact S.u_equation q (hsub hq)
    xi_C := fun t ht => S.xi_C t ⟨ht.1,hI0 ht⟩
    q_C := by
      intro t ht
      rw [S.q_C t ⟨ht.1,hI0 ht⟩,hdEq t ht]
  }
  have hpE : p ∈ E := ⟨⟨hp.1.1,hpb.le⟩,⟨hp.2.1,hvtop.le⟩⟩
  have h := approxXiOde_curvedStrip hab hb hLambda hvcLocal hwidth hvcDLocal T p hpE
  rw [(partials_restrict hsub (hE p hpE)
    ((S.xi_regular.differentiableOn (by norm_num)) p hp)).1] at h
  exact h

/-- The source curve C in the form -K|u|^(c²+2),
`main-2026-12-04.tex` L.1298–1302 and graph data-on-curve-C.
On u<0, -u=|u|. K is the positive source coefficient. -/
noncomputable def sourceCurve (K c : ℝ) (u : ℝ) : ℝ := -K*(-u)^(c^2+2)

/-- Graph node P:main-proposition-region-ii#approx-xi-ode (source C, L.1298):
the source curve is C¹ on its actual domain u<0. -/
theorem sourceCurve_C1 (K c : ℝ) : ContDiffOn ℝ 1 (sourceCurve K c) (Iio 0) := by
  exact contDiffOn_const.mul
    ((contDiffOn_id.neg).rpow_const_of_ne (fun u hu => (neg_pos.mpr hu).ne'))

/-- Graph node P:main-proposition-region-ii#approx-xi-ode (source C, L.1298):
the actual derivative of the source curve at a negative parameter. -/
theorem sourceCurve_hasDerivAt (K c : ℝ) {u : ℝ} (hu : u < 0) :
    HasDerivAt (sourceCurve K c) (K*(c^2+2)*(-u)^((c^2+2)-1)) u := by
  have hd := (((hasDerivAt_id u).neg).rpow_const
    (p := c^2+2) (Or.inl (neg_pos.mpr hu).ne')).const_mul (-K)
  convert hd using 1
  · rfl
  · simp only [Pi.neg_apply,id_eq]
    ring

/-- Graph node P:main-proposition-region-ii#approx-xi-ode (source C, L.1298):
the curve remains negative on u<0. -/
theorem sourceCurve_neg {K c u : ℝ} (hK : 0 < K) (hu : u < 0) : sourceCurve K c u < 0 := by
  have hp := Real.rpow_pos_of_pos (neg_pos.mpr hu) (c^2+2)
  dsimp [sourceCurve]
  nlinarith [mul_pos hK hp]

/-- Graph node P:main-proposition-region-ii#approx-xi-ode (source C, L.1298):
the curve has positive derivative; the source quotient is nondegenerate. -/
theorem sourceCurve_deriv_pos {K c u : ℝ} (hK : 0 < K) (hu : u < 0) :
    0 < deriv (sourceCurve K c) u := by
  rw [(sourceCurve_hasDerivAt K c hu).deriv]
  exact mul_pos (mul_pos hK (by nlinarith [sq_nonneg c]))
    (Real.rpow_pos_of_pos (neg_pos.mpr hu) _)

/-- Graph node P:main-proposition-region-ii#approx-xi-ode (source C, L.1298):
monotonicity of the lower boundary is derived from its explicit formula. -/
theorem sourceCurve_monotone {K c : ℝ} (hK : 0 < K) :
    MonotoneOn (sourceCurve K c) (Iio 0) := by
  apply (strictMonoOn_of_deriv_pos (convex_Iio (0 : ℝ)) (sourceCurve_C1 K c).continuousOn _).monotoneOn
  intro u hu
  rw [interior_Iio] at hu
  exact sourceCurve_deriv_pos hK hu

/-- Graph node P:main-proposition-region-ii#approx-xi-ode (L.1369):
the full source-region ODE for every positive curve coefficient K. All
geometric premises of compact-strip exhaustion are discharged explicitly. -/
theorem approxXiOde_powerCurve
    {a Lambda K c alpha : ℝ} (hLambda : Lambda < 0) (hK : 0 < K)
    (S : RegionApproximateSystem a Lambda (c^2) alpha (sourceCurve K c)) :
    ∀ p ∈ regionII a (sourceCurve K c),
      partialU (regionII a (sourceCurve K c)) S.xi p =
        |p.1|⁻¹ * S.xi p * ((S.xi p-1)* |p.1|^(2-alpha)-c^2-alpha) := by
  apply approxXiOde_region hLambda (sourceCurve_C1 K c)
    (sourceCurve_monotone hK) _ S
  intro t ht
  rw [derivWithin_of_isOpen isOpen_Iio ht]
  exact (sourceCurve_deriv_pos hK ht).ne'

/-- The paper's exact curve coefficient and power, source L.1221 and L.1298:
z=-2-1/(2c²), K=4^z |Lambda|^(1/c²). The power c²+2 is the equivalent form
of 1+alpha/c² with alpha=c²(c²+1). -/
noncomputable def paperCurve (Lambda c : ℝ) : ℝ → ℝ :=
  sourceCurve ((4 : ℝ)^(-2-1/(2*c^2))* |Lambda|^(1/c^2)) c

/-- Graph node P:main-proposition-region-ii#approx-xi-ode (L.1369):
the claimed ODE everywhere in Region II, with the actual source C-curve,
approximate equations and C-data. No integrated identity or derivative of
an integral is assumed. All solution regularity is ContDiffOn on Region II. -/
theorem approxXiOde
    {a Lambda c alpha : ℝ} (hLambda : Lambda < 0)
    (S : RegionApproximateSystem a Lambda (c^2) alpha (paperCurve Lambda c)) :
    ∀ p ∈ regionII a (paperCurve Lambda c),
      partialU (regionII a (paperCurve Lambda c)) S.xi p =
        |p.1|⁻¹ * S.xi p * ((S.xi p-1)* |p.1|^(2-alpha)-c^2-alpha) := by
  apply approxXiOde_powerCurve hLambda _ S
  exact mul_pos (Real.rpow_pos_of_pos (by norm_num) _)
    (Real.rpow_pos_of_pos (abs_pos.mpr hLambda.ne) _)


/-- Graph node P:main-proposition-region-ii#approx-xi-ode (source C, L.1298):
the carrier's curve equals the literal source formula under the source
relation alpha=c²(c²+1). -/
theorem paperCurve_eq_source {Lambda c alpha u : ℝ}
    (hc : c ≠ 0) (ha : alpha = c^2*(c^2+1)) (hu : u < 0) :
    paperCurve Lambda c u =
      -((4 : ℝ)^(-2-1/(2*c^2))) * |Lambda|^(1/c^2) * |u|^(1+alpha/c^2) := by
  have hc2 : c^2 ≠ 0 := pow_ne_zero 2 hc
  have he : 1+alpha/c^2 = c^2+2 := by
    rw [ha]
    field_simp
    ring
  rw [he,abs_of_neg hu]
  dsimp [paperCurve,sourceCurve]
  ring

/-- Graph node P:main-proposition-region-ii#approx-xi-ode (L.1369):
the source ODE as a derivative of the actual xi slice within its domain,
including one-sided edges and corners. -/
theorem approxXiOde_hasDerivWithinAt
    {a Lambda c alpha : ℝ} (hLambda : Lambda < 0)
    (S : RegionApproximateSystem a Lambda (c^2) alpha (paperCurve Lambda c))
    {p : ℝ × ℝ} (hp : p ∈ regionII a (paperCurve Lambda c)) :
    HasDerivWithinAt (fun t => S.xi (t,p.2))
      (|p.1|⁻¹ * S.xi p * ((S.xi p-1)* |p.1|^(2-alpha)-c^2-alpha))
      {t | (t,p.2) ∈ regionII a (paperCurve Lambda c)} p.1 := by
  have h := ((S.xi_regular.differentiableOn (by norm_num)) p hp).hasFDerivWithinAt
    |>.comp_hasDerivWithinAt p.1
      ((hasDerivWithinAt_id p.1 {t | (t,p.2) ∈ regionII a (paperCurve Lambda c)}).prodMk
        (hasDerivWithinAt_const p.1 {t | (t,p.2) ∈ regionII a (paperCurve Lambda c)} p.2))
      (fun _ ht => ht)
  have hraw : HasDerivWithinAt (fun t => S.xi (t,p.2))
      (partialU (regionII a (paperCurve Lambda c)) S.xi p)
      {t | (t,p.2) ∈ regionII a (paperCurve Lambda c)} p.1 := by
    simpa only [Function.comp_def,partialU,Prod.mk.eta,id_eq] using! h
  exact hraw.congr_deriv (approxXiOde hLambda S p hp)

/-- Graph node P:main-proposition-region-ii#approx-xi-ode (L.1369):
at interior points the within-domain statement is an ordinary derivative. -/
theorem approxXiOde_hasDerivAt
    {a Lambda c alpha : ℝ} (hLambda : Lambda < 0)
    (S : RegionApproximateSystem a Lambda (c^2) alpha (paperCurve Lambda c))
    {p : ℝ × ℝ} (hp : p ∈ interior (regionII a (paperCurve Lambda c))) :
    HasDerivAt (fun t => S.xi (t,p.2))
      (|p.1|⁻¹ * S.xi p * ((S.xi p-1)* |p.1|^(2-alpha)-c^2-alpha)) p.1 := by
  apply (approxXiOde_hasDerivWithinAt hLambda S (interior_subset hp)).hasDerivAt
  exact (continuous_id.prodMk continuous_const).continuousAt.preimage_mem_nhds
    (mem_interior_iff_mem_nhds.mp hp)


end XiOde
end CriticalCollapse
