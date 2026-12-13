module

public import CriticalCollapse.Proofs.RrChainD.Transport
public import Mathlib.Analysis.Calculus.ParametricIntegral

@[expose] public section
namespace CriticalCollapse.RrChainD
open Set Filter MeasureTheory DoubleNull Rrx294
open scoped Topology

/-- Graph node STRIP2-J (STRIP2J-CLOSE section 2.2): one outgoing
derivative can be passed through the horizontal source integral on the
interior of the outgoing interval. A compact bound is derived from C1
regularity; no extra domination hypothesis is assumed. -/
theorem strip2_integralHasDerivAt {uIn uEnd wEnd u w : ℝ}
    {f : ℝ × ℝ → ℝ} (hu : uIn < uEnd) (hw : wEnd < 0)
    (huI : u ∈ Icc uIn uEnd) (hwI : w ∈ Ioo wEnd 0)
    (hf : ContDiffOn ℝ 1 f (strip2 uIn uEnd wEnd)) :
    HasDerivAt (fun t => ∫ s in u..uEnd, f (s,t))
      (∫ s in u..uEnd, partialV (strip2 uIn uEnd wEnd) f (s,w)) w := by
  let D := strip2 uIn uEnd wEnd
  have hD : UniqueDiffOn ℝ D := strip2_uniqueDiffOn hu hw
  have hV : ContinuousOn (partialV D f) D :=
    (contDiffOn_partialV (n := 0) hf hD).continuousOn
  have hcomp : IsCompact D := by
    dsimp only [D]
    rw [strip2_eq_prod]
    exact isCompact_Icc.prod isCompact_Icc
  obtain ⟨B, hB⟩ := hcomp.exists_bound_of_continuousOn hV
  have hmap (t : ℝ) (ht : t ∈ Icc wEnd 0) :
      MapsTo (fun s => (s,t)) (Icc u uEnd) D := by
    intro s hs
    exact ⟨huI.1.trans hs.1,hs.2,ht⟩
  have htrace (F : ℝ × ℝ → ℝ) (hF : ContinuousOn F D)
      (t : ℝ) (ht : t ∈ Icc wEnd 0) :
      ContinuousOn (fun s => F (s,t)) (Icc u uEnd) :=
    hF.comp (continuousOn_id.prodMk continuousOn_const) (hmap t ht)
  have hmeas (t : ℝ) (ht : t ∈ Icc wEnd 0) :
      AEStronglyMeasurable (fun s => f (s,t)) (volume.restrict (Ioc u uEnd)) :=
    ((htrace f hf.continuousOn t ht).mono Ioc_subset_Icc_self).aestronglyMeasurable
      measurableSet_Ioc
  have hder (s : ℝ) (hs : s ∈ Ioc u uEnd) (t : ℝ) (ht : t ∈ Ioo wEnd 0) :
      HasDerivAt (fun t => f (s,t)) (partialV D f (s,t)) t := by
    have hp : (s,t) ∈ D := hmap t ⟨ht.1.le,ht.2.le⟩ ⟨hs.1.le,hs.2⟩
    have hpath : HasDerivWithinAt (fun t : ℝ => ((s,t) : ℝ × ℝ))
        (0,1) (Icc wEnd 0) t := by
      simpa using (hasDerivWithinAt_const t (Icc wEnd 0) s).prodMk
        (hasDerivWithinAt_id t (Icc wEnd 0))
    have H := (hf.differentiableOn (by norm_num) (s,t) hp).hasFDerivWithinAt.comp_hasDerivWithinAt
      t hpath (fun z hz => hmap z hz ⟨hs.1.le,hs.2⟩)
    exact H.hasDerivAt (Icc_mem_nhds ht.1 ht.2)
  have H := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume.restrict (Ioc u uEnd)) (F := fun t s => f (s,t))
    (F' := fun t s => partialV D f (s,t)) (bound := fun _ => B)
    (Ioo_mem_nhds hwI.1 hwI.2)
    (by filter_upwards [Ioo_mem_nhds hwI.1 hwI.2] with t ht
        exact hmeas t ⟨ht.1.le,ht.2.le⟩)
    ((htrace f hf.continuousOn w ⟨hwI.1.le,hwI.2.le⟩).integrableOn_Icc.mono_set Ioc_subset_Icc_self)
    (((htrace (partialV D f) hV w ⟨hwI.1.le,hwI.2.le⟩).mono Ioc_subset_Icc_self).aestronglyMeasurable
      measurableSet_Ioc)
    (by filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
        intro t ht
        exact hB (s,t) (hmap t ⟨ht.1.le,ht.2.le⟩ ⟨hs.1.le,hs.2⟩))
    (integrable_const B)
    (by filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
        exact fun t ht => hder s hs t ht)
  simpa only [intervalIntegral.integral_of_le huI.2] using H.2

/-- Graph node STRIP2-J (STRIP2J-CLOSE section 2.2): horizontal
integration preserves continuity on the entire closed outgoing interval.
The domination bound is obtained from compactness of the source rectangle. -/
theorem strip2_integralContinuousOn {uIn uEnd wEnd u : ℝ}
    {f : ℝ × ℝ → ℝ} (huI : u ∈ Icc uIn uEnd)
    (hf : ContinuousOn f (strip2 uIn uEnd wEnd)) :
    ContinuousOn (fun t => ∫ s in u..uEnd, f (s,t)) (Icc wEnd 0) := by
  let D := strip2 uIn uEnd wEnd
  have hcomp : IsCompact D := by
    dsimp only [D]
    rw [strip2_eq_prod]
    exact isCompact_Icc.prod isCompact_Icc
  obtain ⟨B, hB⟩ := hcomp.exists_bound_of_continuousOn hf
  have hmap (t : ℝ) (ht : t ∈ Icc wEnd 0) :
      MapsTo (fun s => (s,t)) (Icc u uEnd) D := by
    intro s hs
    exact ⟨huI.1.trans hs.1,hs.2,ht⟩
  have htrace (t : ℝ) (ht : t ∈ Icc wEnd 0) :
      ContinuousOn (fun s => f (s,t)) (Icc u uEnd) :=
    hf.comp (continuousOn_id.prodMk continuousOn_const) (hmap t ht)
  intro w hwI
  apply intervalIntegral.continuousWithinAt_of_dominated_interval
    (bound := fun _ => B) (μ := volume)
  · filter_upwards [self_mem_nhdsWithin] with t ht
    rw [uIoc_of_le huI.2]
    exact ((htrace t ht).mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
  · filter_upwards [self_mem_nhdsWithin] with t ht
    filter_upwards with s hs
    rw [uIoc_of_le huI.2] at hs
    exact hB (s,t) (hmap t ht ⟨hs.1.le,hs.2⟩)
  · exact intervalIntegrable_const
  · filter_upwards with s hs
    rw [uIoc_of_le huI.2] at hs
    have hvertical : MapsTo (fun t => (s,t)) (Icc wEnd 0) D := by
      intro t ht
      exact hmap t ht ⟨hs.1.le,hs.2⟩
    exact (hf.comp (continuousOn_const.prodMk continuousOn_id) hvertical).continuousWithinAt hwI

/-- Graph node STRIP2-J (STRIP2J-CLOSE section 2.2): an interior
vertical trace has the frozen outgoing derivative, although the fixed u
coordinate may lie on a horizontal boundary of the source rectangle. -/
theorem strip2_verticalHasDerivAt {uIn uEnd wEnd u w : ℝ}
    {f : ℝ × ℝ → ℝ} (huI : u ∈ Icc uIn uEnd) (hwI : w ∈ Ioo wEnd 0)
    (hf : DifferentiableWithinAt ℝ f (strip2 uIn uEnd wEnd) (u,w)) :
    HasDerivAt (fun t => f (u,t)) (partialV (strip2 uIn uEnd wEnd) f (u,w)) w := by
  have hpath : HasDerivWithinAt (fun t : ℝ => ((u,t) : ℝ × ℝ))
      (0,1) (Icc wEnd 0) w := by
    simpa using (hasDerivWithinAt_const w (Icc wEnd 0) u).prodMk
      (hasDerivWithinAt_id w (Icc wEnd 0))
  have H := hf.hasFDerivWithinAt.comp_hasDerivWithinAt w hpath
    (fun t ht => (show (u,t) ∈ strip2 uIn uEnd wEnd from ⟨huI.1,huI.2,ht⟩))
  exact H.hasDerivAt (Icc_mem_nhds hwI.1 hwI.2)

/-- Graph node STRIP2-J (STRIP2J-CLOSE section 2.2): twice differentiate
the integrated transport equation, then extend the resulting identity to
both closed outgoing edges by continuity. Only C2 of the transported jet
and its actual source are required, without a fourth joint derivative. -/
theorem strip2_horizontalIntegralTwice {uIn uEnd wEnd u w : ℝ}
    {f g : ℝ × ℝ → ℝ} (hu : uIn < uEnd) (hw : wEnd < 0)
    (hp : (u,w) ∈ strip2 uIn uEnd wEnd)
    (hf : ContDiffOn ℝ 2 f (strip2 uIn uEnd wEnd))
    (hg : ContDiffOn ℝ 2 g (strip2 uIn uEnd wEnd))
    (hder : ∀ q ∈ strip2 uIn uEnd wEnd, partialU (strip2 uIn uEnd wEnd) f q = g q) :
    let D := strip2 uIn uEnd wEnd
    partialV D (partialV D f) (u,w) = partialV D (partialV D f) (uEnd,w) -
      ∫ s in u..uEnd, partialV D (partialV D g) (s,w) := by
  let D := strip2 uIn uEnd wEnd
  let V := partialV D
  have hD : UniqueDiffOn ℝ D := strip2_uniqueDiffOn hu hw
  have huI : u ∈ Icc uIn uEnd := ⟨hp.1,hp.2.1⟩
  have hEnd : uEnd ∈ Icc uIn uEnd := ⟨hu.le,le_rfl⟩
  have hfV : ContDiffOn ℝ 1 (V f) D := contDiffOn_partialV (n := 1) hf hD
  have hfVV : ContinuousOn (V (V f)) D :=
    (contDiffOn_partialV (n := 0) hfV hD).continuousOn
  have hgV : ContDiffOn ℝ 1 (V g) D := contDiffOn_partialV (n := 1) hg hD
  have hgVV : ContinuousOn (V (V g)) D :=
    (contDiffOn_partialV (n := 0) hgV hD).continuousOn
  have E0 : ∀ t ∈ Icc wEnd 0, f (u,t) = f (uEnd,t) - ∫ s in u..uEnd, g (s,t) := by
    intro t ht
    exact strip2_horizontalIntegral ⟨huI.1,huI.2,ht⟩
      (hf.differentiableOn (by norm_num)) hg.continuousOn hder
  have E1 : ∀ t ∈ Ioo wEnd 0, V f (u,t) = V f (uEnd,t) - ∫ s in u..uEnd, V g (s,t) := by
    intro t ht
    have Hf := strip2_verticalHasDerivAt huI ht (hf.differentiableOn (by norm_num) _ ⟨huI.1,huI.2,ht.1.le,ht.2.le⟩)
    have He := strip2_verticalHasDerivAt hEnd ht (hf.differentiableOn (by norm_num) _ ⟨hEnd.1,hEnd.2,ht.1.le,ht.2.le⟩)
    have Hi := strip2_integralHasDerivAt hu hw huI ht (hg.of_le (by norm_num))
    have H := (He.sub Hi).congr_of_eventuallyEq (by
      filter_upwards [Ioo_mem_nhds ht.1 ht.2] with t' ht'
      exact E0 t' ⟨ht'.1.le,ht'.2.le⟩)
    exact Hf.unique H
  have E2 : EqOn (fun t => V (V f) (u,t))
      (fun t => V (V f) (uEnd,t) - ∫ s in u..uEnd, V (V g) (s,t)) (Ioo wEnd 0) := by
    intro t ht
    have Hf := strip2_verticalHasDerivAt huI ht (hfV.differentiableOn (by norm_num) _ ⟨huI.1,huI.2,ht.1.le,ht.2.le⟩)
    have He := strip2_verticalHasDerivAt hEnd ht (hfV.differentiableOn (by norm_num) _ ⟨hEnd.1,hEnd.2,ht.1.le,ht.2.le⟩)
    have Hi := strip2_integralHasDerivAt hu hw huI ht hgV
    have H := (He.sub Hi).congr_of_eventuallyEq (by
      filter_upwards [Ioo_mem_nhds ht.1 ht.2] with t' ht'
      exact E1 t' ht')
    exact Hf.unique H
  have hc1 : ContinuousOn (fun t => V (V f) (u,t)) (Icc wEnd 0) :=
    hfVV.comp (continuousOn_const.prodMk continuousOn_id) (fun t ht => ⟨huI.1,huI.2,ht⟩)
  have hc2 : ContinuousOn (fun t => V (V f) (uEnd,t) - ∫ s in u..uEnd, V (V g) (s,t)) (Icc wEnd 0) :=
    (hfVV.comp (continuousOn_const.prodMk continuousOn_id) (fun t ht => ⟨hEnd.1,hEnd.2,ht⟩)).sub
      (strip2_integralContinuousOn huI hgVV)
  exact E2.of_subset_closure hc1 hc2 Ioo_subset_Icc_self
    (by rw [closure_Ioo hw.ne]) ⟨hp.2.2.1,hp.2.2.2⟩

/-- Graph node STRIP2-J (STRIP2J-CLOSE section 2.2; STRIP2-CLOSE
section 5.2): the actual integrated third-lapse transport, including its
outgoing datum and every third-order scalar/lapse source. Twice outgoing
differentiation under the integral is proved using compact domination;
only C3 scalar/log-lapse and C4 radius regularity are used. The identity
holds at all four edges and corners of the source strip. -/
theorem strip2J_lapseIntegral {Λ uIn uEnd wEnd u w : ℝ}
    {Ω r φ : ℝ × ℝ → ℝ} (hu : uIn < uEnd) (hw : wEnd < 0)
    (hsol : IsDoubleNullSolution 3 Λ (strip2 uIn uEnd wEnd) Ω r φ)
    (hp : (u,w) ∈ strip2 uIn uEnd wEnd) :
    let D := strip2 uIn uEnd wEnd
    let U := partialU D
    let V := partialV D
    let lΩ := fun q => Real.log (Ω q)
    V (V (V lΩ)) (u,w) = V (V (V lΩ)) (uEnd,w) -
      ∫ s in u..uEnd,
        (-(U (V (V φ)) (s,w) * V φ (s,w)) - 2*U (V φ) (s,w)*V (V φ) (s,w)-
          U φ (s,w)*V (V (V φ)) (s,w)+
          (Λ/2)*Ω (s,w)*(V (V lΩ) (s,w)+(V lΩ (s,w))^2)) := by
  let D := strip2 uIn uEnd wEnd
  let U := partialU D
  let V := partialV D
  let lΩ := fun q => Real.log (Ω q)
  let g := fun q => -(U φ q*V φ q)+(Λ/2)*Ω q
  have hD := hsol.2.1
  obtain ⟨hf, hl, _⟩ := strip2G_regularity hsol
  have hfU : ContDiffOn ℝ 2 (U φ) D := contDiffOn_partialU (n := 2) hf hD
  have hfV : ContDiffOn ℝ 2 (V φ) D := contDiffOn_partialV (n := 2) hf hD
  have hlV : ContDiffOn ℝ 2 (V lΩ) D := contDiffOn_partialV (n := 2) hl hD
  have hO2 : ContDiffOn ℝ 2 Ω D := hsol.2.2.1.of_le (by norm_num)
  have hg : ContDiffOn ℝ 2 g D := (hfU.mul hfV).neg.add (contDiffOn_const.mul hO2)
  have E : EqOn (U (V lΩ)) g D := by
    intro q hq
    simpa only [g, neg_mul] using strip2G_lapseTransport hsol hq
  have H := strip2_horizontalIntegralTwice hu hw hp hlV hg E
  have EI : (∫ s in u..uEnd, V (V g) (s,w)) =
      ∫ s in u..uEnd,
        (-(U (V (V φ)) (s,w) * V φ (s,w)) - 2*U (V φ) (s,w)*V (V φ) (s,w)-
          U φ (s,w)*V (V (V φ)) (s,w)+
          (Λ/2)*Ω (s,w)*(V (V lΩ) (s,w)+(V lΩ (s,w))^2)) := by
    apply intervalIntegral.integral_congr
    intro s hs
    rw [uIcc_of_le hp.2.1] at hs
    have hq : (s,w) ∈ D := ⟨hp.1.trans hs.1,hs.2,hp.2.2⟩
    have H' := (partialV_congr (fun q hq => partialV_congr E hq) hq).symm
    exact H'.trans (strip2J_lapseSource hu hw hsol hq)
  dsimp only at H ⊢
  exact H.trans (congrArg (fun t => V (V (V lΩ)) (uEnd,w)-t) EI)

end CriticalCollapse.RrChainD
