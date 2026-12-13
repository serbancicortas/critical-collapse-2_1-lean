module

public import CriticalCollapse.Proofs.RrChainC.FirstStripObjects
public import CriticalCollapse.Proofs.RiEps.ScalarPureThird
public import CriticalCollapse.Proofs.RiEps.LapsePureThird
public import CriticalCollapse.Proofs.NonColl.FullWidth
public import Mathlib.Analysis.Calculus.MeanValue

@[expose] public section

namespace CriticalCollapse.NonColl

open Set Filter NCData Elem Rrx294 RrChainC DoubleNull
open scoped Topology

private theorem continuous_matchingCurve {c Λ ε : ℝ} (hc : cEps c ε ≠ 0) :
    Continuous (vCurveEps c Λ ε) := by
  rw [show vCurveEps c Λ ε = fun u =>
    -(curveCoeffEps c Λ ε * |u| ^ ((cEps c ε)^2 + 2)) from
      funext (RrChainA.rrP_curveFormula hc)]
  exact (continuous_const.mul
    ((Real.continuous_rpow_const (by positivity)).comp continuous_abs)).neg

private theorem upperStrip_interior {c Λ uIn ε h : ℝ} (hc : cEps c ε ≠ 0)
    (hh₂ : h ≤ epsilonSeam c Λ ε) (htopNeg : epsilonSeam c Λ ε < 0)
    {q : ℝ × ℝ} (hu : q.1 ∈ Ioo uIn (uEps ε)) (hv : q.2 ∈ Ioo (uEps ε) h)
    (hcurve : vCurveEps c Λ ε q.1 < q.2) :
    q ∈ interior (firstStrip c Λ uIn ε ∩ Prod.snd ⁻¹' Ioo (uEps ε) h) := by
  let W : Set (ℝ × ℝ) := {z | z.1 ∈ Ioo uIn (uEps ε) ∧
    z.2 ∈ Ioo (uEps ε) h ∧ vCurveEps c Λ ε z.1 < z.2}
  have hW : IsOpen W := (isOpen_Ioo.preimage continuous_fst).inter
    ((isOpen_Ioo.preimage continuous_snd).inter
      (isOpen_lt ((continuous_matchingCurve hc).comp continuous_fst) continuous_snd))
  apply interior_maximal _ hW (show q ∈ W from ⟨hu,hv,hcurve⟩)
  intro z hz
  exact ⟨⟨⟨hz.1.1.le, hz.1.2.le, hz.2.2.le,
    (hz.2.1.2.trans_le hh₂).le.trans htopNeg.le⟩, hz.2.1.2.le.trans hh₂⟩, hz.2.1⟩

private theorem upperStrip_inverseCurve {c Λ uIn ε t : ℝ}
    (hΛ : Λ < 0) (hc : cEps c ε ≠ 0) (hε : 0 < ε)
    (hlow : vCurveEps c Λ ε uIn < t) (htop : t < epsilonSeam c Λ ε)
    (hIn : uIn ≤ uEps ε) :
    let e := inverseEpsilonCurve c Λ ε t
    uIn < e ∧ e < uEps ε ∧ e < 0 ∧ vCurveEps c Λ ε e = t := by
  intro e
  have hv := uEps_neg hε
  have htopNeg := vCurveEps_neg c Λ ε (uEps ε) hΛ hc hv
  obtain ⟨hen, heq⟩ := rr64bW_inverseCurve hΛ hc (htop.trans htopNeg)
  have hmono := rr64bW_curveStrictMono hΛ hc
  refine ⟨?_, ?_, hen, heq⟩
  · by_contra! hle
    have hh := hmono.monotoneOn hen.le (hIn.trans hv.le) hle
    rw [heq] at hh
    exact hlow.not_ge hh
  · by_contra! hle
    have hh := hmono.monotoneOn hv.le hen.le hle
    change epsilonSeam c Λ ε ≤ vCurveEps c Λ ε e at hh
    rw [heq] at hh
    exact htop.not_ge hh

private theorem upperStrip_subset_closureInterior {c Λ uIn ε h : ℝ}
    (hΛ : Λ < 0) (hc : cEps c ε ≠ 0) (hε : 0 < ε)
    (hlow : vCurveEps c Λ ε uIn < uEps ε)
    (hh₂ : h ≤ epsilonSeam c Λ ε) (hIn : uIn ≤ uEps ε) :
    let S := firstStrip c Λ uIn ε ∩ Prod.snd ⁻¹' Ioo (uEps ε) h
    S ⊆ closure (interior S) := by
  intro S q hq
  have hv : uEps ε < 0 := uEps_neg hε
  have htopNeg := vCurveEps_neg c Λ ε (uEps ε) hΛ hc hv
  have ht : q.2 ∈ Ioo (uEps ε) h := hq.2
  have htop := ht.2.trans_le hh₂
  let e := inverseEpsilonCurve c Λ ε q.2
  obtain ⟨hmin, hmax, hen, heq⟩ := upperStrip_inverseCurve hΛ hc hε (hlow.trans ht.1) htop hIn
  have hmono := rr64bW_curveStrictMono hΛ hc
  have hqe : q.1 ≤ e := by
    by_contra! hlt
    have hh := hmono hen.le (hq.1.1.2.1.trans hv.le) hlt
    rw [heq] at hh
    exact hh.not_ge hq.1.1.2.2.1
  let H : ℝ → ℝ × ℝ := fun x => (x,q.2)
  have hH : Continuous H := continuous_id.prodMk continuous_const
  have hmap : MapsTo H (Ioo uIn e) (interior S) := by
    intro x hx
    have hh := hmono (hx.2.trans hen).le hen.le hx.2
    rw [heq] at hh
    exact upperStrip_interior hc hh₂ htopNeg ⟨hx.1,hx.2.trans hmax⟩ ht hh
  have hqcl : q.1 ∈ closure (Ioo uIn e) := by
    rw [closure_Ioo hmin.ne]
    exact ⟨hq.1.1.1,hqe⟩
  exact closure_mono hmap.image_subset (image_closure_subset_closure_image hH
    (show q ∈ H '' closure (Ioo uIn e) from ⟨q.1,hqcl,Prod.eta q⟩))

/-- Graph node SEAM-C3-S1 (RR64B-CLOSE §2.4, upper crossing geometry).
A horizontal level just above the crossing gives interior reference
points for vertical transport. The open segment from a nearby upper
strip point to this level lies in the interior of the upper side. -/
theorem seamC3S1_upperTransverseSlicesAtCurveCrossing
    {c Λ uIn ε h : ℝ}
    (hΛ : Λ < 0) (hc : cEps c ε ≠ 0) (hε : 0 < ε)
    (hlow : vCurveEps c Λ ε uIn < uEps ε)
    (hh₁ : uEps ε < h) (hh₂ : h ≤ epsilonSeam c Λ ε)
    (hIn : uIn ≤ uEps ε) :
    let v := uEps ε
    let p := (inverseEpsilonCurve c Λ ε v, v)
    let S := firstStrip c Λ uIn ε ∩ Prod.snd ⁻¹' Ioo v h
    ∀ t ∈ Ioo v h, (p.1,t) ∈ interior S ∧
      ∀ᶠ q in 𝓝[S] p, q.2 < t ∧
        MapsTo (fun w => (q.1,w)) (Icc q.2 t) S ∧
        MapsTo (fun w => (q.1,w)) (Ioo q.2 t) (interior S) := by
  intro v p S t ht
  have hv : v < 0 := uEps_neg hε
  have htop : v < epsilonSeam c Λ ε := hh₁.trans_le hh₂
  have htopNeg : epsilonSeam c Λ ε < 0 := vCurveEps_neg c Λ ε v hΛ hc hv
  obtain ⟨hmin, hmax, _, hcross⟩ := upperStrip_inverseCurve hΛ hc hε hlow htop hIn
  change vCurveEps c Λ ε p.1 = v at hcross
  have hu : ∀ᶠ q : ℝ × ℝ in 𝓝[S] p, q.1 ∈ Ioo uIn v :=
    (continuous_fst.continuousAt.eventually_mem (Ioo_mem_nhds hmin hmax)).filter_mono
      nhdsWithin_le_nhds
  have hw : ∀ᶠ q : ℝ × ℝ in 𝓝[S] p, q.2 < t :=
    (continuous_snd.continuousAt.eventually_mem (Iio_mem_nhds ht.1)).filter_mono
      nhdsWithin_le_nhds
  refine ⟨upperStrip_interior hc hh₂ htopNeg ⟨hmin,hmax⟩ ht (hcross.trans_lt ht.1), ?_⟩
  filter_upwards [self_mem_nhdsWithin (a := p) (s := S), hu, hw] with q hq hqu hwq
  refine ⟨hwq, ?_, ?_⟩
  · intro w hw
    have hwh := hw.2.trans_lt ht.2
    exact ⟨⟨⟨hqu.1.le, hqu.2.le, hq.1.1.2.2.1.trans hw.1,
      hwh.le.trans (hh₂.trans htopNeg.le)⟩, hwh.le.trans hh₂⟩,
      hq.2.1.trans_le hw.1, hwh⟩
  · intro w hw
    exact upperStrip_interior hc hh₂ htopNeg hqu
      ⟨hq.2.1.trans hw.1, hw.2.trans ht.2⟩ (hq.1.1.2.2.1.trans_lt hw.1)

/-- Graph node SEAM-C3-S1 (RR64B-CLOSE §2.4, anchored transverse limit).
Uniform transverse derivative control, a family of interior levels
approaching the crossing, and one curve trace identify the full side
limit. The segments on the side may reach the reference level even at
incoming coordinates where the matching curve is below the seam. -/
theorem seamC3S1_traceFromUpperReferenceLevels
    {α : Type*} {l : Filter α} [l.NeBot] {S : Set (ℝ × ℝ)} {p : ℝ × ℝ}
    {h M A : ℝ} {f g : ℝ × ℝ → ℝ} {seed : α → ℝ × ℝ}
    (hp : p.2 < h) (hM : 0 ≤ M)
    (hf : ContinuousOn f S)
    (hderiv : ∀ q ∈ interior S, HasDerivAt (fun w => f (q.1,w)) (g q) q.2)
    (hbound : ∃ δ > 0, ∀ q ∈ interior S, dist q p < δ → |g q| ≤ M)
    (hlevels : ∀ t ∈ Ioo p.2 h, (p.1,t) ∈ interior S ∧
      ∀ᶠ q in 𝓝[S] p, q.2 < t ∧
        MapsTo (fun w => (q.1,w)) (Icc q.2 t) S ∧
        MapsTo (fun w => (q.1,w)) (Ioo q.2 t) (interior S))
    (hseed : Tendsto seed l (𝓝[S] p))
    (hseedf : Tendsto (f ∘ seed) l (𝓝 A)) :
    Tendsto f (𝓝[S] p) (𝓝 A) := by
  rw [Metric.tendsto_nhds]
  intro d hd
  obtain ⟨δ, hδ, hb⟩ := hbound
  let t := p.2 + min ((h - p.2) / 2) (min (δ / 2) (d / (8 * (M + 1))))
  have hgap : 0 < t - p.2 := by
    dsimp only [t]
    rw [add_sub_cancel_left]
    exact lt_min (by linarith) (lt_min (by positivity) (div_pos hd (by positivity)))
  have ht : t ∈ Ioo p.2 h := by
    refine ⟨by linarith, ?_⟩
    dsimp only [t]
    linarith [min_le_left ((h - p.2) / 2) (min (δ / 2) (d / (8 * (M + 1))))]
  have htδ : t - p.2 ≤ δ / 2 := by
    dsimp only [t]
    rw [add_sub_cancel_left]
    exact (min_le_right _ _).trans (min_le_left _ _)
  have hsmall : M * (t - p.2) < d / 4 := by
    have he : t - p.2 ≤ d / (8 * (M + 1)) := by
      dsimp only [t]
      rw [add_sub_cancel_left]
      exact (min_le_right _ _).trans (min_le_right _ _)
    have he' := (le_div_iff₀ (show 0 < 8 * (M + 1) by positivity)).mp he
    nlinarith
  obtain ⟨ha, hslice⟩ := hlevels t ht
  have hAt : ContinuousAt f (p.1,t) :=
    (hf _ (interior_subset ha)).continuousAt (mem_interior_iff_mem_nhds.mp ha)
  have hAtRef : ContinuousAt (fun q : ℝ × ℝ => (q.1,t)) p :=
    (continuous_fst.prodMk continuous_const).continuousAt
  have hRef : Tendsto (fun q : ℝ × ℝ => f (q.1,t)) (𝓝[S] p) (𝓝 (f (p.1,t))) :=
    (hAt.comp (f := fun q : ℝ × ℝ => (q.1,t)) hAtRef).tendsto.mono_left
      nhdsWithin_le_nhds
  have hCmp : ∀ᶠ q in 𝓝[S] p, dist (f (q.1,t)) (f q) ≤ M * (t - q.2) := by
    filter_upwards [hslice, nhdsWithin_le_nhds (Metric.ball_mem_nhds p (half_pos hδ))]
      with q hq hnear
    have hcont := hf.comp (continuous_const.prodMk continuous_id).continuousOn hq.2.1
    obtain ⟨w, hw, hw'⟩ := exists_deriv_eq_slope (fun w => f (q.1,w)) hq.1 hcont
      (fun w hw => (hderiv _ (hq.2.2 hw)).differentiableAt.differentiableWithinAt)
    have hdist : dist (q.1,w) p < δ := by
      have hqdist := Metric.mem_ball.mp hnear
      rw [Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq] at hqdist
      rw [Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq]
      refine ⟨hqdist.1.trans (half_lt_self hδ), abs_lt.mpr ⟨?_, ?_⟩⟩
      · linarith [(abs_lt.mp hqdist.2).1, hw.1]
      · linarith [hw.2]
    have hderBound := hb _ (hq.2.2 hw) hdist
    rw [← (hderiv _ (hq.2.2 hw)).deriv, hw', abs_div,
      abs_of_pos (sub_pos.mpr hq.1)] at hderBound
    rw [Real.dist_eq]
    exact (div_le_iff₀ (sub_pos.mpr hq.1)).mp hderBound
  have hy : Tendsto (fun q : ℝ × ℝ => M * (t - q.2)) (𝓝[S] p) (𝓝 (M * (t - p.2))) :=
    (continuous_const.mul (continuous_const.sub continuous_snd)).continuousAt.tendsto.mono_left
      nhdsWithin_le_nhds
  have hanchor : dist (f (p.1,t)) A ≤ M * (t - p.2) :=
    le_of_tendsto_of_tendsto ((hRef.comp hseed).dist hseedf) (hy.comp hseed)
      (hseed.eventually hCmp)
  filter_upwards [hCmp, (Metric.tendsto_nhds.mp hRef) (d / 4) (by positivity),
    hy.eventually (Iio_mem_nhds hsmall)] with q hq hqt hqy
  calc
    dist (f q) A ≤ dist (f q) (f (q.1,t)) + dist (f (q.1,t)) A := dist_triangle _ _ _
    _ ≤ dist (f q) (f (q.1,t)) +
        (dist (f (q.1,t)) (f (p.1,t)) + dist (f (p.1,t)) A) :=
      add_le_add_right (dist_triangle _ _ _) _
    _ < d := by rw [dist_comm (f q) (f (q.1,t))]; linarith

private theorem upperStrip_curveSeed {c Λ uIn ε h : ℝ}
    (hΛ : Λ < 0) (hc : cEps c ε ≠ 0) (hε : 0 < ε)
    (hlow : vCurveEps c Λ ε uIn < uEps ε)
    (hh₂ : h ≤ epsilonSeam c Λ ε) (hIn : uIn ≤ uEps ε) :
    let v := uEps ε
    let E := inverseEpsilonCurve c Λ ε
    let p := (E v,v)
    let S := firstStrip c Λ uIn ε ∩ Prod.snd ⁻¹' Ioo v h
    Tendsto (fun t => (E t,t)) (𝓝[Ioo v h] v) (𝓝[S] p) := by
  intro v E p S
  have hv : v < 0 := uEps_neg hε
  have htopNeg : epsilonSeam c Λ ε < 0 := vCurveEps_neg c Λ ε v hΛ hc hv
  have hE : Continuous E := by
    unfold E inverseEpsilonCurve
    exact ((Real.continuous_rpow_const (by positivity)).comp
      (continuous_id.neg.div_const _)).neg
  apply tendsto_nhdsWithin_iff.mpr
  refine ⟨(hE.prodMk continuous_id).continuousAt.tendsto.mono_left nhdsWithin_le_nhds, ?_⟩
  filter_upwards [self_mem_nhdsWithin (a := v) (s := Ioo v h)] with t ht
  have htop : t < epsilonSeam c Λ ε := ht.2.trans_le hh₂
  have htneg := htop.trans htopNeg
  obtain ⟨hlo, hhi, _, heq⟩ := upperStrip_inverseCurve hΛ hc hε
    (hlow.trans ht.1) htop hIn
  exact ⟨⟨⟨hlo.le, hhi.le, heq.le, htneg.le⟩, htop.le⟩, ht⟩

/-- Graph node SEAM-C3-S1 (RR64B-CLOSE §2.4, upper curve seed).
The actual matching curve approaches the crossing through the upper
strip. A curve trace and a bound for the transverse derivative determine
the full upper-side trace. -/
theorem seamC3S1_traceFromUpperMatchingCurve
    {c Λ uIn ε h A M : ℝ} {f g : ℝ × ℝ → ℝ}
    (hΛ : Λ < 0) (hc : cEps c ε ≠ 0) (hε : 0 < ε)
    (hlow : vCurveEps c Λ ε uIn < uEps ε)
    (hh₁ : uEps ε < h) (hh₂ : h ≤ epsilonSeam c Λ ε)
    (hIn : uIn ≤ uEps ε) (hM : 0 ≤ M) :
    let v := uEps ε
    let E := inverseEpsilonCurve c Λ ε
    let p := (E v,v)
    let S := firstStrip c Λ uIn ε ∩ Prod.snd ⁻¹' Ioo v h
    ContinuousOn f S →
    (∀ q ∈ interior S, HasDerivAt (fun w => f (q.1,w)) (g q) q.2) →
    (∃ δ > 0, ∀ q ∈ interior S, dist q p < δ → |g q| ≤ M) →
    Tendsto (fun t => f (E t,t)) (𝓝[Ioo v h] v) (𝓝 A) →
    Tendsto f (𝓝[S] p) (𝓝 A) := by
  intro v E p S hf hder hbound htrace
  have hseed : Tendsto (fun t => (E t,t)) (𝓝[Ioo v h] v) (𝓝[S] p) :=
    upperStrip_curveSeed hΛ hc hε hlow hh₂ hIn
  have : NeBot (𝓝[Ioo v h] v) := by
    apply mem_closure_iff_nhdsWithin_neBot.mp
    rw [closure_Ioo hh₁.ne]
    exact left_mem_Icc.mpr hh₁.le
  exact seamC3S1_traceFromUpperReferenceLevels hh₁ hM hf hder hbound
    (seamC3S1_upperTransverseSlicesAtCurveCrossing hΛ hc hε hlow hh₁ hh₂ hIn) hseed htrace

/-- Graph node SEAM-C3-S1 (RR64B-CLOSE §2.4, physical upper-side traces).
The weighted scalar transport eliminates the pure incoming scalar cubic
from its forcing. The resulting scalar trace supplies the bound for this
cubic in the lapse transport. Both limits are determined by their
matching-curve values. -/
theorem seamC3S1_incomingTracesFromUpperMatchingCurve
    {c Λ uIn ε h P Q M : ℝ} {Ω r φ : ℝ × ℝ → ℝ}
    (hΛ : Λ < 0) (hc : cEps c ε ≠ 0) (hε : 0 < ε)
    (hlow : vCurveEps c Λ ε uIn < uEps ε)
    (hh₁ : uEps ε < h) (hh₂ : h ≤ epsilonSeam c Λ ε)
    (hIn : uIn ≤ uEps ε) (hM : 0 ≤ M) :
    let v := uEps ε
    let E := inverseEpsilonCurve c Λ ε
    let p := (E v,v)
    let S := firstStrip c Λ uIn ε ∩ Prod.snd ⁻¹' Ioo v h
    let U := partialU S
    let V := partialV S
    let L := fun q => Real.log (Ω q)
    let X := U (U (U φ))
    let Y := U (U (U L))
    let F := fun q => (-4 * U (U r) q * U (V φ) q - 5 * U r q * U (U (V φ)) q -
      U (U (U r)) q * V φ q - U (U (V r)) q * U φ q -
      2 * U (V r) q * U (U φ) q) / (2 * Real.sqrt (r q))
    let H := fun q => -2 * U (U φ) q * U (V φ) q -
      U φ q * U (U (V φ)) q + (Λ / 2) * U (U Ω) q
    IsDoubleNullSolution 3 Λ S Ω r φ →
    (∀ q ∈ interior S, 0 < r q) → 0 < r p →
    ContinuousWithinAt r S p →
    (∃ δ > 0, ∀ q ∈ interior S, dist q p < δ →
      |F q| ≤ M ∧ |V φ q| ≤ M ∧ |H q| ≤ M) →
    Tendsto (fun t => X (E t,t)) (𝓝[Ioo v h] v) (𝓝 P) →
    Tendsto (fun t => Y (E t,t)) (𝓝[Ioo v h] v) (𝓝 Q) →
    Tendsto X (𝓝[S] p) (𝓝 P) ∧ Tendsto Y (𝓝[S] p) (𝓝 Q) := by
  intro v E p S U V L X Y F H hsol hrpos hrp hrcont hb hX hY
  let W := fun q => Real.sqrt (r q) * X q
  have hclosure : S ⊆ closure (interior S) :=
    upperStrip_subset_closureInterior hΛ hc hε hlow hh₂ hIn
  have hS := hsol.2.1
  have hφ := hsol.2.2.2.2.1
  have hL := hsol.2.2.1.log (fun q hq => (hsol.2.2.2.2.2.1 q hq).ne')
  have hThird (f : ℝ × ℝ → ℝ) (hf : ContDiffOn ℝ 3 f S) :
      ContinuousOn (U (U (U f))) S :=
    (contDiffOn_partialU (n := 0)
      (contDiffOn_partialU (n := 1) (contDiffOn_partialU (n := 2) hf hS) hS) hS).continuousOn
  have hr : ContDiffOn ℝ 3 r S := hsol.2.2.2.1.of_le (by norm_num)
  have hWave : ∀ q ∈ S, 2 * r q * U (V φ) q + U r q * V φ q + V r q * U φ q = 0 := by
    intro q hq
    dsimp only [U, V]
    linarith only [(hsol.2.2.2.2.2.2 q hq).1]
  have hF (q : ℝ × ℝ) (hq : q ∈ interior S) :
      HasDerivAt (fun w => W (q.1,w)) (F q) q.2 := by
    have hDr := RiEps.interior_partialV_slice
      (hr.differentiableOn (by norm_num) q (interior_subset hq)) hq
    have hD := RiEps.scalarWave_thirdU_slice hS hclosure hr hφ hWave
      (fun x hx => (hrpos x hx).ne') hq
    have he := RiEps.scalarWave_thirdU_equation hS hclosure hr hφ hWave
      (interior_subset hq) (hrpos q hq).ne'
    have hEq : V r q / (2 * Real.sqrt (r q)) * X q +
        Real.sqrt (r q) * U (U (U (V φ))) q = F q := by
      dsimp only [F, X]
      field_simp [(Real.sqrt_pos.mpr (hrpos q hq)).ne']
      rw [Real.sq_sqrt (hrpos q hq).le]
      linarith only [he]
    exact hEq ▸ (hDr.sqrt (hrpos q hq).ne').mul hD
  have hSeed : Tendsto (fun t => (E t,t)) (𝓝[Ioo v h] v) (𝓝[S] p) :=
    upperStrip_curveSeed hΛ hc hε hlow hh₂ hIn
  have hWseed : Tendsto (fun t => W (E t,t)) (𝓝[Ioo v h] v) (𝓝 (Real.sqrt (r p) * P)) :=
    (hrcont.tendsto.comp hSeed).sqrt.mul hX
  obtain ⟨δ,hδ,hb⟩ := hb
  have hWlim := seamC3S1_traceFromUpperMatchingCurve hΛ hc hε hlow hh₁ hh₂ hIn hM
    (hsol.2.2.2.1.continuousOn.sqrt.mul (hThird φ hφ)) hF
    ⟨δ,hδ,fun q hq hd => (hb q hq hd).1⟩ hWseed
  have hrS := hrcont.tendsto
  have hden := (Real.sqrt_pos.mpr hrp).ne'
  have hXlim : Tendsto X (𝓝[S] p) (𝓝 P) := by
    have hquot := hWlim.div hrS.sqrt hden
    rw [mul_div_cancel_left₀ P hden] at hquot
    apply hquot.congr'
    filter_upwards [hrS.eventually (Ioi_mem_nhds hrp)] with q hq
    exact mul_div_cancel_left₀ (X q) (Real.sqrt_pos.mpr hq).ne'
  let G := fun q => -X q * V φ q + H q
  have hG (q : ℝ × ℝ) (hq : q ∈ interior S) :
      HasDerivAt (fun w => Y (q.1,w)) (G q) q.2 := by
    have hD := RiEps.thirdU_slice_of_mixed_regular hS hclosure hL
      (fun x hx => RiEps.lapseMixed_contDiffOn hsol x (interior_subset hx)) hq
    rw [RiEps.lapse_thirdU_equation hsol (interior_subset hq)] at hD
    convert hD using 1
    dsimp only [G, H, X, U, V]
    ring
  let B := (|P| + 1) * M + M
  have hB : 0 ≤ B := by dsimp only [B]; positivity
  have hnear : ∀ᶠ q in 𝓝[S] p, |X q| < |P| + 1 :=
    hXlim.abs.eventually (Iio_mem_nhds (by linarith))
  obtain ⟨ρ,hρ,hnear⟩ := Metric.mem_nhdsWithin_iff.mp hnear
  have hGb : ∃ d > 0, ∀ q ∈ interior S, dist q p < d → |G q| ≤ B := by
    refine ⟨min δ ρ, lt_min hδ hρ, ?_⟩
    intro q hq hd
    have hx := hnear ⟨Metric.mem_ball.mpr (hd.trans_le (min_le_right _ _)),interior_subset hq⟩
    obtain ⟨_,hvq,hhq⟩ := hb q hq (hd.trans_le (min_le_left _ _))
    dsimp only [G, B]
    exact (abs_add_le _ _).trans (by
      rw [abs_mul, abs_neg]
      exact add_le_add (mul_le_mul hx.le hvq (abs_nonneg _) (by positivity)) hhq)
  exact ⟨hXlim, seamC3S1_traceFromUpperMatchingCurve hΛ hc hε hlow hh₁ hh₂ hIn hB
    (hThird L hL) hG hGb hY⟩

/-- Graph node SEAM-C3-S1 (RR64B-CLOSE §2.4, upper closure).
The common positive-radius C² solution supplies the local forcing
bounds for the incoming scalar and log-lapse traces. Differentiating
the scalar wave source supplies the mixed cubic used by both equations. -/
theorem seamC3S1_incomingTracesFromCommonUpperSolution
    {c Λ uIn ε h P Q : ℝ} {D : Set (ℝ × ℝ)} {Ω r φ : ℝ × ℝ → ℝ}
    (hΛ : Λ < 0) (hc : cEps c ε ≠ 0) (hε : 0 < ε)
    (hlow : vCurveEps c Λ ε uIn < uEps ε)
    (hh₁ : uEps ε < h) (hh₂ : h ≤ epsilonSeam c Λ ε)
    (hIn : uIn ≤ uEps ε) (hcommon : IsDoubleNullSolution 2 Λ D Ω r φ)
    (hpos : ∀ q ∈ D, 0 < r q) :
    let v := uEps ε
    let E := inverseEpsilonCurve c Λ ε
    let p := (E v,v)
    let S := firstStrip c Λ uIn ε ∩ Prod.snd ⁻¹' Ioo v h
    let U := partialU S
    let L := fun q => Real.log (Ω q)
    let X := U (U (U φ))
    let Y := U (U (U L))
    S ⊆ D → p ∈ D → IsDoubleNullSolution 3 Λ S Ω r φ →
    Tendsto (fun t => X (E t,t)) (𝓝[Ioo v h] v) (𝓝 P) →
    Tendsto (fun t => Y (E t,t)) (𝓝[Ioo v h] v) (𝓝 Q) →
    Tendsto X (𝓝[S] p) (𝓝 P) ∧ Tendsto Y (𝓝[S] p) (𝓝 Q) := by
  intro v E p S U L X Y hSD hp hsol hX hY
  let V := partialV S
  let U₀ := partialU D
  let V₀ := partialV D
  have hD := hcommon.2.1
  have hφ := hcommon.2.2.2.2.1
  have hr := hcommon.2.2.2.1
  have hΩ := hcommon.2.2.1
  have hS := hsol.2.1
  have hjet {f : ℝ × ℝ → ℝ} (i j : ℕ) (hf : ContDiffOn ℝ (i + j : ℕ) f D) :=
    mainNoncollapsing_mixedJetRestrict hSD hS hD i j hf
  have htrace {f : ℝ × ℝ → ℝ} (i j : ℕ) (hf : ContDiffOn ℝ (i + j : ℕ) f D) :
      Tendsto ((partialU S)^[i] ((partialV S)^[j] f)) (𝓝[S] p)
        (𝓝 (((partialU D)^[i] ((partialV D)^[j] f)) p)) := by
    have hV := Calc.contDiffOn_iterate_partialV hD j i hf
    have hUV := GGGou2.contDiffOn_iterate_partialU hD i 0 (by simpa using hV)
    apply ((hUV.continuousOn p hp).mono hSD).congr'
    filter_upwards [self_mem_nhdsWithin (a := p) (s := S)] with q hq
    exact (hjet i j hf hq).symm
  let m := fun q => -(U₀ r q * V₀ φ q + V₀ r q * U₀ φ q) / (2 * r q)
  have hm : ContDiffOn ℝ 1 m D := by
    have ru : ContDiffOn ℝ 1 (U₀ r) D := contDiffOn_partialU (hr.of_le (by norm_num)) hD
    have rv : ContDiffOn ℝ 1 (V₀ r) D := contDiffOn_partialV (hr.of_le (by norm_num)) hD
    have fu : ContDiffOn ℝ 1 (U₀ φ) D := contDiffOn_partialU hφ hD
    have fv : ContDiffOn ℝ 1 (V₀ φ) D := contDiffOn_partialV hφ hD
    exact ((ru.mul fv).add (rv.mul fu)).neg.div
      (contDiffOn_const.mul (hr.of_le (by norm_num)))
      (fun q hq => mul_ne_zero two_ne_zero (hpos q hq).ne')
  have hmEq : EqOn (U (V φ)) m S := by
    intro q hq
    have hEq : U (V φ) q = U₀ (V₀ φ) q := by simpa using hjet 1 1 (by simpa using hφ) hq
    rw [hEq]
    apply (eq_div_iff (mul_ne_zero two_ne_zero (hpos q (hSD hq)).ne')).mpr
    linear_combination (hcommon.2.2.2.2.2.2 q (hSD hq)).1
  have hmtrace : Tendsto (U (U (V φ))) (𝓝[S] p) (𝓝 (U₀ m p)) := by
    have hbase : Tendsto (U m) (𝓝[S] p) (𝓝 (U₀ m p)) := by
      simpa using htrace 1 0 hm
    apply hbase.congr'
    filter_upwards [self_mem_nhdsWithin (a := p) (s := S)] with q hq
    exact (partialU_congr hmEq hq).symm
  have hrcont := (hr.continuousOn p hp).mono hSD
  have hu := htrace 1 0 (hr.of_le (by norm_num))
  have huu := htrace 2 0 (hr.of_le (by norm_num))
  have huuu := htrace 3 0 (by simpa using hr)
  have huuv := htrace 2 1 (by simpa using hr)
  have huv := htrace 1 1 (hr.of_le (by norm_num))
  have hfu := htrace 1 0 (hφ.of_le (by norm_num))
  have hfv := htrace 0 1 (hφ.of_le (by norm_num))
  have hfuu := htrace 2 0 (by simpa using hφ)
  have hfuv := htrace 1 1 (by simpa using hφ)
  have hΩuu := htrace 2 0 (by simpa using hΩ)
  simp only [Function.iterate_zero, Function.id_def, Function.iterate_succ_apply'] at hu huu huuu huuv huv
  simp only [Function.iterate_zero, Function.id_def, Function.iterate_succ_apply'] at hfu hfv hfuu hfuv hΩuu
  have hcst (a : ℝ) : Tendsto (fun _ : ℝ × ℝ => a) (𝓝[S] p) (𝓝 a) := tendsto_const_nhds
  have hF := ((((((hcst (-4)).mul huu).mul hfuv).sub (((hcst 5).mul hu).mul hmtrace)).sub
    (huuu.mul hfv)).sub (huuv.mul hfu)).sub (((hcst 2).mul huv).mul hfuu)
  have hF := hF.div ((hcst 2).mul hrcont.tendsto.sqrt)
    (mul_ne_zero two_ne_zero (Real.sqrt_pos.mpr (hpos p hp)).ne')
  have hH := (((((hcst (-2)).mul hfuu).mul hfuv).sub (hfu.mul hmtrace)).add
    ((hcst (Λ / 2)).mul hΩuu))
  have bounded {f : ℝ × ℝ → ℝ} {a : ℝ} (hf : Tendsto f (𝓝[S] p) (𝓝 a)) :
      ∃ B > 0, ∀ᶠ q in 𝓝[S] p, |f q| ≤ B :=
    ⟨|a| + 1, by positivity, (hf.abs.eventually (Iio_mem_nhds (by linarith))).mono
      (fun _ hq => le_of_lt hq)⟩
  obtain ⟨M₁,hM₁,hb₁⟩ := bounded hF
  obtain ⟨M₂,hM₂,hb₂⟩ := bounded hfv
  obtain ⟨M₃,hM₃,hb₃⟩ := bounded hH
  have hM : 0 ≤ M₁ + M₂ + M₃ := by positivity
  apply seamC3S1_incomingTracesFromUpperMatchingCurve hΛ hc hε hlow hh₁ hh₂ hIn hM
    hsol (fun q hq => hpos q (hSD (interior_subset hq))) (hpos p hp) hrcont _ hX hY
  have hb := hb₁.and (hb₂.and hb₃)
  obtain ⟨δ,hδ,hb⟩ := Metric.mem_nhdsWithin_iff.mp hb
  refine ⟨δ,hδ,?_⟩
  intro q hq hd
  obtain ⟨h₁,h₂,h₃⟩ := hb ⟨Metric.mem_ball.mpr hd,interior_subset hq⟩
  exact ⟨h₁.trans (by linarith), h₂.trans (by linarith), h₃.trans (by linarith)⟩

end CriticalCollapse.NonColl
