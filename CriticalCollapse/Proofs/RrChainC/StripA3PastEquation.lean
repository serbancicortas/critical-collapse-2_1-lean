module

public import CriticalCollapse.Proofs.Rrx294.ApproximateWithin
public import CriticalCollapse.Proofs.GT03.ConstraintPropagation
public import CriticalCollapse.Model.IsDoubleNullSolution

@[expose] public section
namespace CriticalCollapse.RrChainC
open Set MeasureTheory Rrx294 DoubleNull Filter
open scoped Topology

/-- Graph node STRIP2-B (STRIP2-CLOSE §2.7): horizontal traces
of the source fields on a local characteristic rectangle use its
within-domain partial derivative, through both closed endpoints. -/
theorem strip2B_pastHorizontalTrace {uIn uEnd VEnd VTop u V : ℝ}
    {f : ℝ × ℝ → ℝ}
    (hp : uIn ≤ u ∧ u ≤ uEnd ∧ VEnd ≤ V ∧ V ≤ VTop)
    (hf : DifferentiableWithinAt ℝ f
      {p : ℝ × ℝ | uIn ≤ p.1 ∧ p.1 ≤ uEnd ∧ VEnd ≤ p.2 ∧ p.2 ≤ VTop} (u,V)) :
    HasDerivWithinAt (fun s => f (s,V))
      (partialU {p : ℝ × ℝ | uIn ≤ p.1 ∧ p.1 ≤ uEnd ∧ VEnd ≤ p.2 ∧ p.2 ≤ VTop} f (u,V))
      (Icc uIn uEnd) u := by
  have hpath := (hasDerivWithinAt_id u (Icc uIn uEnd)).prodMk
    (hasDerivWithinAt_const u (Icc uIn uEnd) V)
  have hmap : ∀ s ∈ Icc uIn uEnd,
      (s,V) ∈ {p : ℝ × ℝ | uIn ≤ p.1 ∧ p.1 ≤ uEnd ∧ VEnd ≤ p.2 ∧ p.2 ≤ VTop} :=
    fun s hs => ⟨hs.1,hs.2,hp.2.2.1,hp.2.2.2⟩
  exact hf.hasFDerivWithinAt.comp_hasDerivWithinAt u hpath hmap


/-- Graph node STRIP2-B (STRIP2-CLOSE §2.7): the incoming
logarithmic gamma error obeys its exact equation on the available closed
characteristic rectangle. The lapse and radius derivatives come from the solution and the
approximate gamma derivative from its literal source formula. -/
theorem strip2B_actualA3PastTraceODE {uIn uEnd VEnd VTop Λ a : ℝ}
    {Ω r φ : ℝ × ℝ → ℝ} {gEnd : ℝ → ℝ}
    (ha : 0 ≤ a) (hΛ : Λ ≤ 0) (huEnd : uEnd < 0)
    (hsol : IsDoubleNullSolution 2 Λ ({p : ℝ × ℝ | uIn ≤ p.1 ∧ p.1 ≤ uEnd ∧ VEnd ≤ p.2 ∧ p.2 ≤ VTop}) Ω r φ)
    (hrV : ∀ p ∈ {p : ℝ × ℝ | uIn ≤ p.1 ∧ p.1 ≤ uEnd ∧ VEnd ≤ p.2 ∧ p.2 ≤ VTop},
      0 < partialV ({p : ℝ × ℝ | uIn ≤ p.1 ∧ p.1 ≤ uEnd ∧ VEnd ≤ p.2 ∧ p.2 ≤ VTop}) r p)
    (hGp : ∀ V ∈ Icc VEnd VTop, 0 < gEnd V) :
    ∀ p ∈ {p : ℝ × ℝ | uIn ≤ p.1 ∧ p.1 ≤ uEnd ∧ VEnd ≤ p.2 ∧ p.2 ≤ VTop},
      HasDerivWithinAt
        (fun s => Real.log ((Ω (s,p.2)/partialV ({p : ℝ × ℝ | uIn ≤ p.1 ∧ p.1 ≤ uEnd ∧ VEnd ≤ p.2 ∧ p.2 ≤ VTop}) r (s,p.2))/
          stripGammaA Λ a uEnd gEnd (s,p.2)))
        (partialU ({p : ℝ × ℝ | uIn ≤ p.1 ∧ p.1 ≤ uEnd ∧ VEnd ≤ p.2 ∧ p.2 ≤ VTop}) (fun q => Real.log (Ω q)) p +
          (|Λ|/2)*((Ω p/partialV ({p : ℝ × ℝ | uIn ≤ p.1 ∧ p.1 ≤ uEnd ∧ VEnd ≤ p.2 ∧ p.2 ≤ VTop}) r p)*r p-
            stripGammaA Λ a uEnd gEnd p*|p.1|/2) + a/|p.1|)
        (Icc uIn uEnd) p.1 := by
  let D := {p : ℝ × ℝ | uIn ≤ p.1 ∧ p.1 ≤ uEnd ∧ VEnd ≤ p.2 ∧ p.2 ≤ VTop}
  have hrv : ContDiffOn ℝ 1 (partialV D r) D :=
    contDiffOn_partialV (hsol.2.2.2.1.of_le (by norm_num)) hsol.2.1
  have hΩ : ContDiffOn ℝ 2 (fun q => Real.log (Ω q)) D :=
    hsol.2.2.1.log (fun q hq => (hsol.2.2.2.2.2.1 q hq).ne')
  intro p hp
  have hv : p.2 ∈ Icc VEnd VTop := ⟨hp.2.2.1,hp.2.2.2⟩
  have hAp := (approximateSolutionStrip_gamma_pos (Λ := Λ) ha hp.2.1 huEnd
    (hGp p.2 hv)).2
  have hA := ((approximateSolutionStrip_gammaODE (Λ := Λ) ha hp.2.1 huEnd
    (hGp p.2 hv)).log hAp.ne').mono
      (show Icc uIn uEnd ⊆ Iio (0 : ℝ) from fun _ hs => hs.2.trans_lt huEnd)
  have hO := strip2B_pastHorizontalTrace hp ((hΩ p hp).differentiableWithinAt (by norm_num))
  have hR := (strip2B_pastHorizontalTrace hp
    ((hrv p hp).differentiableWithinAt (by norm_num))).log (hrV p hp).ne'
  have hwave := (hsol.2.2.2.2.2.2 p hp).2.1
  have hder : partialU D (partialV D r) p = Λ/2*Ω p*r p := by linarith
  have heq : (fun s => Real.log ((Ω (s,p.2)/partialV D r (s,p.2))/
      stripGammaA Λ a uEnd gEnd (s,p.2))) =ᶠ[𝓝[Icc uIn uEnd] p.1]
      (fun s => Real.log (Ω (s,p.2))-Real.log (partialV D r (s,p.2))-
        Real.log (stripGammaA Λ a uEnd gEnd (s,p.2))) := by
    filter_upwards [self_mem_nhdsWithin] with s hs
    have hsp : (s,p.2) ∈ D := ⟨hs.1,hs.2,hv⟩
    rw [Real.log_div (div_pos (hsol.2.2.2.2.2.1 _ hsp) (hrV _ hsp)).ne'
      (approximateSolutionStrip_gamma_pos (Λ := Λ) ha hs.2 huEnd (hGp p.2 hv)).2.ne',
      Real.log_div (hsol.2.2.2.2.2.1 _ hsp).ne' (hrV _ hsp).ne']
  have heqp := heq.eq_of_nhdsWithin ⟨hp.1,hp.2.1⟩
  apply HasDerivWithinAt.congr_of_eventuallyEq (f := fun s => Real.log (Ω (s,p.2))-
    Real.log (partialV D r (s,p.2))-Real.log (stripGammaA Λ a uEnd gEnd (s,p.2)))
    ?_ heq heqp
  convert (hO.sub hR).sub hA using 1
  rw [hder,abs_of_nonpos hΛ]
  have hU : |p.1| ≠ 0 := (abs_pos.mpr (hp.2.1.trans_lt huEnd).ne).ne'
  dsimp only [D]
  field_simp [hAp.ne',(hrV p hp).ne',hU]
  ring

/-- Graph node STRIP2-B (STRIP2-CLOSE §2.7): integrate the
actual mixed lapse equation across the available closed outgoing
segment. Within-domain Schwarz is justified by the rectangle geometry,
including its boundary; no mixed equation or integral premise is added. -/
theorem strip2B_actualLapsePastDifference {uIn uEnd VEnd VTop Λ : ℝ}
    {Ω r φ : ℝ × ℝ → ℝ} (huIn : uIn < uEnd) (hVEnd : VEnd < VTop)
    (hsol : IsDoubleNullSolution 2 Λ ({p : ℝ × ℝ | uIn ≤ p.1 ∧ p.1 ≤ uEnd ∧ VEnd ≤ p.2 ∧ p.2 ≤ VTop}) Ω r φ) :
    ∀ p ∈ {p : ℝ × ℝ | uIn ≤ p.1 ∧ p.1 ≤ uEnd ∧ VEnd ≤ p.2 ∧ p.2 ≤ VTop},
      partialU ({p : ℝ × ℝ | uIn ≤ p.1 ∧ p.1 ≤ uEnd ∧ VEnd ≤ p.2 ∧ p.2 ≤ VTop}) (fun q => Real.log (Ω q)) p -
        partialU ({p : ℝ × ℝ | uIn ≤ p.1 ∧ p.1 ≤ uEnd ∧ VEnd ≤ p.2 ∧ p.2 ≤ VTop}) (fun q => Real.log (Ω q)) (p.1,VEnd) =
      ∫ t in VEnd..p.2, Λ/2*Ω (p.1,t)-
        partialU ({p : ℝ × ℝ | uIn ≤ p.1 ∧ p.1 ≤ uEnd ∧ VEnd ≤ p.2 ∧ p.2 ≤ VTop}) φ (p.1,t)*
          partialV ({p : ℝ × ℝ | uIn ≤ p.1 ∧ p.1 ≤ uEnd ∧ VEnd ≤ p.2 ∧ p.2 ≤ VTop}) φ (p.1,t) := by
  let D := {p : ℝ × ℝ | uIn ≤ p.1 ∧ p.1 ≤ uEnd ∧ VEnd ≤ p.2 ∧ p.2 ≤ VTop}
  have hcl : closure (interior D) = D := by
    have hchart : D = Icc uIn uEnd ×ˢ Icc VEnd VTop := by
      ext p
      simp only [D,mem_ofPred_eq,mem_prod,mem_Icc]
      tauto
    rw [hchart,interior_prod_eq,closure_prod_eq,
      closure_interior_Icc huIn.ne,closure_interior_Icc hVEnd.ne]
  have hlog : ContDiffOn ℝ 2 (fun q => Real.log (Ω q)) D :=
    hsol.2.2.1.log (fun q hq => (hsol.2.2.2.2.2.1 q hq).ne')
  have hlogU : ContDiffOn ℝ 1 (partialU D (fun q => Real.log (Ω q))) D :=
    contDiffOn_partialU hlog hsol.2.1
  have hφU : ContDiffOn ℝ 1 (partialU D φ) D :=
    contDiffOn_partialU hsol.2.2.2.2.1 hsol.2.1
  have hφV : ContDiffOn ℝ 1 (partialV D φ) D :=
    contDiffOn_partialV hsol.2.2.2.2.1 hsol.2.1
  intro p hp
  have hmap : ∀ t ∈ Icc VEnd p.2, (p.1,t) ∈ D :=
    fun t ht => ⟨hp.1,hp.2.1,ht.1,ht.2.trans hp.2.2.2⟩
  have hode : ∀ t ∈ Icc VEnd p.2,
      HasDerivWithinAt (fun x => partialU D (fun q => Real.log (Ω q)) (p.1,x))
        (Λ/2*Ω (p.1,t)-partialU D φ (p.1,t)*partialV D φ (p.1,t))
        (Icc VEnd p.2) t := by
    intro t ht
    have hpt := hmap t ht
    have hpath : HasDerivWithinAt (fun x : ℝ => ((p.1,x) : ℝ × ℝ))
        (0,1) (Icc VEnd p.2) t := by
      simpa using (hasDerivWithinAt_const t (Icc VEnd p.2) p.1).prodMk
        (hasDerivWithinAt_id t (Icc VEnd p.2))
    have hh := ((hlogU (p.1,t) hpt).differentiableWithinAt (by norm_num)).hasFDerivWithinAt.comp_hasDerivWithinAt t hpath hmap
    have hcomm := partialU_partialV_comm hlog hsol.2.1 hpt (by rwa [hcl])
    have hwave := (hsol.2.2.2.2.2.2 (p.1,t) hpt).2.2.1
    have hder : partialV D (partialU D (fun q => Real.log (Ω q))) (p.1,t) =
        Λ/2*Ω (p.1,t)-partialU D φ (p.1,t)*partialV D φ (p.1,t) := by
      rw [← hcomm]
      linarith
    change HasDerivWithinAt _ (partialV D (partialU D (fun q => Real.log (Ω q))) (p.1,t)) _ _ at hh
    rwa [hder] at hh
  have hF := hlogU.continuousOn.comp
    (continuous_const.prodMk continuous_id).continuousOn hmap
  have hG := ((hsol.2.2.1.continuousOn.const_mul (Λ/2)).sub (hφU.continuousOn.mul hφV.continuousOn)).comp
    (continuous_const.prodMk continuous_id).continuousOn hmap
  exact (intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hp.2.2.1 hF
    (fun t ht => (hode t ⟨ht.1.le,ht.2.le⟩).hasDerivAt (Icc_mem_nhds ht.1 ht.2))
    (hG.intervalIntegrable_of_Icc hp.2.2.1)).symm

/-- Graph node STRIP2-B (STRIP2-CLOSE §2.7): the exact
edge-subtracted A3 equation has the nonnegative integrating-factor
coefficient k, the improved incoming datum multiplied by k-k_N,
the radius error, the quadratic exponential remainder and the full
mixed-lapse integral. All terms are derived from the actual solution. -/
theorem strip2B_actualA3PastDifferenceODE {uIn uEnd VEnd VTop Λ a : ℝ}
    {Ω r φ : ℝ × ℝ → ℝ} {gEnd : ℝ → ℝ}
    (ha : 0 ≤ a) (hΛ : Λ ≤ 0) (huIn : uIn < uEnd) (huEnd : uEnd < 0)
    (hVEnd : VEnd < VTop)
    (hsol : IsDoubleNullSolution 2 Λ ({p : ℝ × ℝ | uIn ≤ p.1 ∧ p.1 ≤ uEnd ∧ VEnd ≤ p.2 ∧ p.2 ≤ VTop}) Ω r φ)
    (hrV : ∀ p ∈ {p : ℝ × ℝ | uIn ≤ p.1 ∧ p.1 ≤ uEnd ∧ VEnd ≤ p.2 ∧ p.2 ≤ VTop},
      0 < partialV ({p : ℝ × ℝ | uIn ≤ p.1 ∧ p.1 ≤ uEnd ∧ VEnd ≤ p.2 ∧ p.2 ≤ VTop}) r p)
    (hGp : ∀ V ∈ Icc VEnd VTop, 0 < gEnd V) :
    let D := {p : ℝ × ℝ | uIn ≤ p.1 ∧ p.1 ≤ uEnd ∧ VEnd ≤ p.2 ∧ p.2 ≤ VTop}
    let γ := fun p => Ω p/partialV D r p
    let γa := stripGammaA Λ a uEnd gEnd
    let e := fun p => Real.log (γ p/γa p)
    let k := fun p : ℝ × ℝ => (|Λ|/4)*|p.1| *γa p
    ∀ p ∈ D, HasDerivWithinAt (fun s => e (s,p.2)-e (s,VEnd))
      (k p*(e p-e (p.1,VEnd))+(k p-k (p.1,VEnd))*e (p.1,VEnd) +
        (|Λ|/2)*(γ p*(r p-|p.1|/2)-γ (p.1,VEnd)*(r (p.1,VEnd)-|p.1|/2)) +
        (|Λ|/4)*|p.1| *(γa p*(Real.exp (e p)-1-e p)-
          γa (p.1,VEnd)*(Real.exp (e (p.1,VEnd))-1-e (p.1,VEnd))) +
        (∫ t in VEnd..p.2, Λ/2*Ω (p.1,t)-partialU D φ (p.1,t)*partialV D φ (p.1,t)))
      (Icc uIn uEnd) p.1 := by
  dsimp only
  let D := {p : ℝ × ℝ | uIn ≤ p.1 ∧ p.1 ≤ uEnd ∧ VEnd ≤ p.2 ∧ p.2 ≤ VTop}
  let γ := fun p => Ω p/partialV D r p
  let γa := stripGammaA Λ a uEnd gEnd
  let e := fun p => Real.log (γ p/γa p)
  intro p hp
  have hpN : (p.1,VEnd) ∈ {p : ℝ × ℝ | uIn ≤ p.1 ∧ p.1 ≤ uEnd ∧ VEnd ≤ p.2 ∧ p.2 ≤ VTop} :=
    ⟨hp.1,hp.2.1,le_rfl,hVEnd.le⟩
  have hV := strip2B_actualA3PastTraceODE ha hΛ huEnd hsol hrV hGp p hp
  have hN := strip2B_actualA3PastTraceODE ha hΛ huEnd hsol hrV hGp (p.1,VEnd) hpN
  have hL := strip2B_actualLapsePastDifference huIn hVEnd hsol p hp
  have hexp : ∀ q ∈ D, Real.exp (e q) = γ q/γa q := by
    intro q hq
    exact Real.exp_log (div_pos (div_pos (hsol.2.2.2.2.2.1 q hq) (hrV q hq))
      (approximateSolutionStrip_gamma_pos (Λ := Λ) ha hq.2.1 huEnd
        (hGp q.2 ⟨hq.2.2.1,hq.2.2.2⟩)).2)
  have hA : γa p ≠ 0 := (approximateSolutionStrip_gamma_pos (Λ := Λ) ha hp.2.1 huEnd
    (hGp p.2 ⟨hp.2.2.1,hp.2.2.2⟩)).2.ne'
  have hAN : γa (p.1,VEnd) ≠ 0 := (approximateSolutionStrip_gamma_pos (Λ := Λ) ha hp.2.1 huEnd
    (hGp VEnd ⟨le_rfl,hVEnd.le⟩)).2.ne'
  convert hV.sub hN using 1
  change partialU D (fun q => Real.log (Ω q)) p -
    partialU D (fun q => Real.log (Ω q)) (p.1,VEnd) = _ at hL
  change _ = (partialU D (fun q => Real.log (Ω q)) p +
    (|Λ|/2)*(γ p*r p-γa p*|p.1|/2)+a/|p.1|)-
    (partialU D (fun q => Real.log (Ω q)) (p.1,VEnd)+
    (|Λ|/2)*(γ (p.1,VEnd)*r (p.1,VEnd)-γa (p.1,VEnd)*|p.1|/2)+a/|p.1|)
  change (|Λ|/4*|p.1| *γa p*(e p-e (p.1,VEnd)) +
    (|Λ|/4*|p.1| *γa p-|Λ|/4*|p.1| *γa (p.1,VEnd))*e (p.1,VEnd) +
    (|Λ|/2)*(γ p*(r p-|p.1|/2)-γ (p.1,VEnd)*(r (p.1,VEnd)-|p.1|/2)) +
    (|Λ|/4)*|p.1| *(γa p*(Real.exp (e p)-1-e p)-
      γa (p.1,VEnd)*(Real.exp (e (p.1,VEnd))-1-e (p.1,VEnd))) + _) = _
  rw [hexp p hp,hexp (p.1,VEnd) hpN]
  have hcancel (G A E : ℝ) (hA : A ≠ 0) :
      A*(G/A-1-E) = G-A-A*E := by
    field_simp
  rw [hcancel _ _ _ hA,hcancel _ _ _ hAN]
  linear_combination -hL

/-- Graph node STRIP2-B (STRIP2-CLOSE §2.7): the actual
gamma matching datum makes the edge-subtracted A3 error exactly zero
on the full closed outgoing edge. This is an identity of source data. -/
theorem strip2B_actualA3PastOutgoingZero {uIn uEnd VEnd VTop Λ a : ℝ}
    {Ω r : ℝ × ℝ → ℝ} {gEnd : ℝ → ℝ} (huEnd : uEnd < 0)
    (hGp : ∀ V ∈ Icc VEnd VTop, 0 < gEnd V)
    (hdata : ∀ V ∈ Icc VEnd VTop,
      Ω (uEnd,V)/partialV ({p : ℝ × ℝ | uIn ≤ p.1 ∧ p.1 ≤ uEnd ∧ VEnd ≤ p.2 ∧ p.2 ≤ VTop}) r (uEnd,V) = gEnd V) :
    ∀ V ∈ Icc VEnd VTop, Real.log
      ((Ω (uEnd,V)/partialV ({p : ℝ × ℝ | uIn ≤ p.1 ∧ p.1 ≤ uEnd ∧ VEnd ≤ p.2 ∧ p.2 ≤ VTop}) r (uEnd,V))/
        stripGammaA Λ a uEnd gEnd (uEnd,V)) = 0 := by
  intro V hV
  rw [hdata V hV,(approximateSolutionStrip_geometricData (Λ := Λ) (a := a)
    (rVEnd := fun _ => 1) huEnd (hGp V hV)).1,div_self (hGp V hV).ne',Real.log_one]

end CriticalCollapse.RrChainC
