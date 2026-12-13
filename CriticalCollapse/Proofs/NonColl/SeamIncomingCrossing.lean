module

public import CriticalCollapse.Proofs.RiEps.ScalarPureThird
public import CriticalCollapse.Proofs.RiEps.LapsePureThird
public import CriticalCollapse.Proofs.RrChainC.FirstStripObjects
public import CriticalCollapse.Proofs.NonColl.FullWidth
public import Mathlib.Analysis.Calculus.Deriv.MeanValue

@[expose] public section

namespace CriticalCollapse.NonColl

open Set Filter DoubleNull
open scoped Topology Interval

private theorem abs_sub_le_mul_of_sliceDeriv
    {f g : ℝ → ℝ} {a b M : ℝ}
    (hcont : ContinuousOn f (uIcc a b))
    (hderiv : ∀ t ∈ Ioo (min a b) (max a b), HasDerivAt f (g t) t)
    (hbound : ∀ t ∈ Ioo (min a b) (max a b), |g t| ≤ M) :
    |f b - f a| ≤ M * |b - a| := by
  wlog hab : a ≤ b generalizing a b
  · rw [abs_sub_comm (f b) (f a), abs_sub_comm b a]
    exact this (by simpa only [uIcc_comm] using hcont)
      (by simpa only [min_comm, max_comm] using hderiv)
      (by simpa only [min_comm, max_comm] using hbound) (le_of_not_ge hab)
  rcases hab.eq_or_lt with rfl | hab
  · simp
  rw [uIcc_of_le hab.le] at hcont
  simp only [min_eq_left hab.le, max_eq_right hab.le] at hderiv hbound
  obtain ⟨t, ht, ht'⟩ := exists_deriv_eq_slope f hab hcont
    (fun x hx => (hderiv x hx).differentiableAt.differentiableWithinAt)
  have h := hbound t ht
  rw [← (hderiv t ht).deriv, ht', abs_div, abs_of_pos (sub_pos.mpr hab)] at h
  rw [abs_of_pos (sub_pos.mpr hab)]
  exact (div_le_iff₀ (sub_pos.mpr hab)).mp h

/-- Graph node SEAM-C3-S1 (RR64B-CLOSE §2.4, matching-curve endpoint).
When the transverse distance to the seed tends to zero, a bounded
transport derivative makes the transported value converge to the seed
trace. The derivative is needed only in the interior of each segment. -/
theorem seamC3S1_traceOfShrinkingTransverseSlices
    {α : Type*} {l : Filter α} {a b : α → ℝ} {e A M : ℝ}
    {f g : α → ℝ → ℝ}
    (ha : Tendsto a l (𝓝 e)) (hb : Tendsto b l (𝓝 e))
    (hseed : Tendsto (fun z => f z (a z)) l (𝓝 A))
    (htransport : ∀ᶠ z in l, ContinuousOn (f z) (uIcc (a z) (b z)) ∧
      ∀ t ∈ Ioo (min (a z) (b z)) (max (a z) (b z)),
        HasDerivAt (f z) (g z t) t ∧ |g z t| ≤ M) :
    Tendsto (fun z => f z (b z)) l (𝓝 A) := by
  have hzero : Tendsto (fun z => f z (b z) - f z (a z)) l (𝓝 0) := by
    rw [tendsto_iff_dist_tendsto_zero]
    have hwidth : Tendsto (fun z => M * |b z - a z|) l (𝓝 0) := by
      simpa using tendsto_const_nhds.mul (hb.sub ha).abs
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hwidth
    · exact Eventually.of_forall fun _ => dist_nonneg
    · filter_upwards [htransport] with z hz
      simpa only [Real.dist_eq, sub_zero] using
        abs_sub_le_mul_of_sliceDeriv hz.1 (fun t ht => (hz.2 t ht).1)
          (fun t ht => (hz.2 t ht).2)
  simpa only [sub_add_cancel, zero_add] using hzero.add hseed

/-- Graph node SEAM-C3-S1 (RR64B-CLOSE §2.4, incoming scalar and lapse
at the matching curve). The classical side equations transport the
weighted third incoming scalar derivative and the third incoming
log-lapse derivative. On shrinking slices their limits are fixed
by the two traces at the seed. -/
theorem seamC3S1_incomingTracesAtCurveCrossing
    {Λ : ℝ} {D S : Set (ℝ × ℝ)} {Ω r φ : ℝ × ℝ → ℝ}
    {p : ℝ × ℝ} {endpoint : ℝ → ℝ} {P Q M : ℝ}
    (hsol : IsDoubleNullSolution 3 Λ S Ω r φ)
    (hclosure : S ⊆ closure (interior S))
    (hrS : ∀ q ∈ S, 0 < r q) (hrp : 0 < r p)
    (hr : ContinuousWithinAt r D p) (hSD : S ⊆ D)
    (he : Tendsto (fun q : ℝ × ℝ => endpoint q.1) (𝓝[S] p) (𝓝 p.2))
    (hSlice : ∀ᶠ q in 𝓝[S] p,
      MapsTo (fun t => (q.1,t)) (uIcc (endpoint q.1) q.2) S ∧
      MapsTo (fun t => (q.1,t)) (Ioo (min (endpoint q.1) q.2) (max (endpoint q.1) q.2))
        (interior S)) :
    let U := partialU S
    let V := partialV S
    let L := fun q => Real.log (Ω q)
    let X := U (U (U φ))
    let Y := U (U (U L))
    let F := fun q => (-4 * U (U r) q * U (V φ) q - 5 * U r q * U (U (V φ)) q -
      U (U (U r)) q * V φ q - U (U (V r)) q * U φ q -
      2 * U (V r) q * U (U φ) q) / (2 * Real.sqrt (r q))
    let G := fun q => -X q * V φ q - 2 * U (U φ) q * U (V φ) q -
      U φ q * U (U (V φ)) q + (Λ / 2) * U (U Ω) q
    Tendsto (fun q : ℝ × ℝ => X (q.1,endpoint q.1)) (𝓝[S] p) (𝓝 P) →
    Tendsto (fun q : ℝ × ℝ => Y (q.1,endpoint q.1)) (𝓝[S] p) (𝓝 Q) →
    (∀ᶠ q in 𝓝[S] p, ∀ t ∈ Ioo (min (endpoint q.1) q.2) (max (endpoint q.1) q.2),
      |F (q.1,t)| ≤ M ∧ |G (q.1,t)| ≤ M) →
    Tendsto X (𝓝[S] p) (𝓝 P) ∧ Tendsto Y (𝓝[S] p) (𝓝 Q) := by
  intro U V L X Y F G hX hY hbound
  have hS := hsol.2.1
  have hφ := hsol.2.2.2.2.1
  have hL := hsol.2.2.1.log (fun q hq => (hsol.2.2.2.2.2.1 q hq).ne')
  have hThird (f : ℝ × ℝ → ℝ) (hf : ContDiffOn ℝ 3 f S) :
      ContinuousOn (U (U (U f))) S :=
    (contDiffOn_partialU (n := 0)
      (contDiffOn_partialU (n := 1) (contDiffOn_partialU (n := 2) hf hS) hS) hS).continuousOn
  have hXcont : ContinuousOn X S := hThird φ hφ
  have hYcont : ContinuousOn Y S := hThird L hL
  have hWeighted := hsol.2.2.2.1.continuousOn.sqrt.mul hXcont
  have hv : Tendsto Prod.snd (𝓝[S] p) (𝓝 p.2) :=
    continuous_snd.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hSeedMap : Tendsto (fun q : ℝ × ℝ => (q.1, endpoint q.1)) (𝓝[S] p) (𝓝[D] p) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨?_, ?_⟩
    · exact (continuous_fst.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).prodMk_nhds he
    · filter_upwards [hSlice] with q hq
      exact hSD (hq.1 left_mem_uIcc)
  have hWeightedSeed := ((hr.tendsto.comp hSeedMap).sqrt.mul hX)
  have hTransport (q : ℝ × ℝ) (hq : q ∈ interior S) :
      HasDerivAt (fun t => Real.sqrt (r (q.1,t)) * X (q.1,t)) (F q) q.2 ∧
      HasDerivAt (fun t => Y (q.1,t)) (G q) q.2 := by
    have hqS := interior_subset hq
    have hWave : ∀ z ∈ S, 2 * r z * U (V φ) z + U r z * V φ z + V r z * U φ z = 0 := by
      intro z hz
      dsimp only [U, V]
      linarith only [(hsol.2.2.2.2.2.2 z hz).1]
    have hr₃ : ContDiffOn ℝ 3 r S := hsol.2.2.2.1.of_le (by norm_num)
    have hPr := RiEps.interior_partialV_slice (hr₃.differentiableOn (by norm_num) q hqS) hq
    have hPx := RiEps.scalarWave_thirdU_slice hS hclosure hr₃ hφ hWave
      (fun z hz => (hrS z (interior_subset hz)).ne') hq
    have hEq := RiEps.scalarWave_thirdU_equation hS hclosure hr₃ hφ hWave hqS (hrS q hqS).ne'
    have hCoeff : V r q / (2 * Real.sqrt (r q)) * X q +
        Real.sqrt (r q) * U (U (U (V φ))) q = F q := by
      dsimp only [F, X]
      field_simp [(Real.sqrt_pos.mpr (hrS q hqS)).ne']
      rw [Real.sq_sqrt (hrS q hqS).le]
      linarith only [hEq]
    refine ⟨hCoeff ▸ (hPr.sqrt (hrS q hqS).ne').mul hPx, ?_⟩
    have hPy := RiEps.thirdU_slice_of_mixed_regular hS hclosure hL
      (fun z hz => RiEps.lapseMixed_contDiffOn hsol z (interior_subset hz)) hq
    rw [RiEps.lapse_thirdU_equation hsol hqS] at hPy
    exact hPy
  have hXlim := seamC3S1_traceOfShrinkingTransverseSlices he hv hWeightedSeed
    (g := fun q t => F (q.1,t)) (M := M) (by
      filter_upwards [hSlice, hbound] with q hq hb
      refine ⟨hWeighted.comp (continuous_const.prodMk continuous_id).continuousOn hq.1, ?_⟩
      exact fun t ht => ⟨(hTransport (q.1,t) (hq.2 ht)).1, (hb t ht).1⟩)
  have hYlim := seamC3S1_traceOfShrinkingTransverseSlices he hv hY
    (g := fun q t => G (q.1,t)) (M := M) (by
      filter_upwards [hSlice, hbound] with q hq hb
      refine ⟨hYcont.comp (continuous_const.prodMk continuous_id).continuousOn hq.1, ?_⟩
      exact fun t ht => ⟨(hTransport (q.1,t) (hq.2 ht)).2, (hb t ht).2⟩)
  have hrLim := (hr.mono hSD).tendsto.sqrt
  have hden := (Real.sqrt_pos.mpr hrp).ne'
  refine ⟨?_, hYlim⟩
  have hquot := hXlim.div hrLim hden
  rw [mul_div_cancel_left₀ P hden] at hquot
  apply hquot.congr'
  filter_upwards [self_mem_nhdsWithin (a := p) (s := S)] with q hq
  exact mul_div_cancel_left₀ (X q) (Real.sqrt_pos.mpr (hrS q hq)).ne'

open NCData Elem RrChainC Rrx294 in
/-- Graph node SEAM-C3-S1 (RR64B-CLOSE §2.4, lower side at the curve).
The original-coordinate transverse segment from the matching curve to
a nearby lower-side point stays on that side, with its open segment in
the side interior. The seed is on the physical Region I matching curve. -/
theorem seamC3S1_lowerTransverseSlicesAtCurveCrossing
    {c Λ uIn ε l : ℝ}
    (hΛ : Λ < 0) (hc : cEps c ε ≠ 0) (hε : 0 < ε)
    (hlow : vCurveEps c Λ ε uIn < uEps ε) (hl : l < uEps ε)
    (htop : uEps ε < epsilonSeam c Λ ε) (hIn : uIn ≤ uEps ε) :
    let v := uEps ε
    let endpoint := vCurveEps c Λ ε
    let p := (inverseEpsilonCurve c Λ ε v, v)
    let S := firstStrip c Λ uIn ε ∩ Prod.snd ⁻¹' Ioo l v
    Tendsto (fun q : ℝ × ℝ => endpoint q.1) (𝓝[S] p) (𝓝 p.2) ∧
    ∀ᶠ q in 𝓝[S] p,
      (q.1, endpoint q.1) ∈ curveEps uIn v c Λ ε ∧
      MapsTo (fun t => (q.1,t)) (uIcc (endpoint q.1) q.2) S ∧
      MapsTo (fun t => (q.1,t)) (Ioo (min (endpoint q.1) q.2) (max (endpoint q.1) q.2))
        (interior S) := by
  intro v endpoint p S
  have hv : v < 0 := uEps_neg hε
  obtain ⟨hneg, hcross⟩ := rr64bW_inverseCurve hΛ hc hv
  change endpoint p.1 = p.2 at hcross
  have hmono := rr64bW_curveStrictMono hΛ hc
  have hmin : uIn < p.1 := by
    by_contra! hp
    have h := hmono.monotoneOn hneg.le (hIn.trans hv.le) hp
    change endpoint p.1 ≤ endpoint uIn at h
    rw [hcross] at h
    exact hlow.not_ge h
  have hmax : p.1 < v := by
    by_contra! hp
    have h := hmono.monotoneOn hv.le hneg.le hp
    change epsilonSeam c Λ ε ≤ endpoint p.1 at h
    rw [hcross] at h
    exact htop.not_ge h
  have hcont : Continuous endpoint := by
    unfold endpoint vCurveEps
    have ha : 0 ≤ alphaEps c ε := by unfold alphaEps; positivity
    exact continuous_const.mul ((Real.continuous_rpow_const
      (add_nonneg zero_le_one (div_nonneg ha (sq_nonneg _)))).comp continuous_abs)
  have he : Tendsto (fun q : ℝ × ℝ => endpoint q.1) (𝓝[S] p) (𝓝 (endpoint p.1)) :=
    (hcont.comp continuous_fst).continuousAt.tendsto.mono_left
    (nhdsWithin_le_nhds (a := p) (s := S))
  have hfirst : Tendsto Prod.fst (𝓝[S] p) (𝓝 p.1) :=
    continuous_fst.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  rw [hcross] at he
  refine ⟨he, ?_⟩
  filter_upwards [self_mem_nhdsWithin (a := p) (s := S),
    hfirst.eventually (Ioo_mem_nhds hmin hmax), he.eventually (Ioi_mem_nhds hl)] with q hq hu hseed
  have hle : endpoint q.1 ≤ q.2 := hq.1.1.2.2.1
  have hqv : q.2 ∈ Ioo l v := hq.2
  refine ⟨⟨hu.1.le, hu.2.le, rfl⟩, ?_, ?_⟩
  · intro t ht
    rw [uIcc_of_le hle] at ht
    exact ⟨⟨⟨hu.1.le, hu.2.le, ht.1, (ht.2.trans hqv.2.le).trans hv.le⟩,
      (ht.2.trans hqv.2.le).trans htop.le⟩, ⟨hseed.trans_le ht.1, ht.2.trans_lt hqv.2⟩⟩
  · intro t ht
    simp only [min_eq_left hle, max_eq_right hle] at ht
    let W : Set (ℝ × ℝ) := {z | z.1 ∈ Ioo uIn v ∧ z.2 ∈ Ioo l v ∧ endpoint z.1 < z.2}
    have hW : IsOpen W := (isOpen_Ioo.preimage continuous_fst).inter
      ((isOpen_Ioo.preimage continuous_snd).inter
        (isOpen_lt (hcont.comp continuous_fst) continuous_snd))
    have hWS : W ⊆ S := fun z hz =>
      ⟨⟨⟨hz.1.1.le, hz.1.2.le, hz.2.2.le, hz.2.1.2.le.trans hv.le⟩,
        hz.2.1.2.le.trans htop.le⟩, hz.2.1⟩
    apply interior_mono hWS
    rw [hW.interior_eq]
    exact ⟨hu, ⟨hseed.trans ht.1, ht.2.trans hqv.2⟩, ht.1⟩

private theorem matchingCurveDerivative
    {S T : Set (ℝ × ℝ)} {J : Set ℝ} {h : ℝ → ℝ}
    {F G : ℝ × ℝ → ℝ} {u s : ℝ}
    (hu : u ∈ J) (hJ : UniqueDiffWithinAt ℝ J u)
    (hcurve : HasDerivWithinAt h s J u)
    (hmapS : MapsTo (fun x => (x,h x)) J S) (hmapT : MapsTo (fun x => (x,h x)) J T)
    (hF : DifferentiableWithinAt ℝ F S (u,h u))
    (hG : DifferentiableWithinAt ℝ G T (u,h u))
    (heq : ∀ x ∈ J, F (x,h x) = G (x,h x)) :
    partialU S F (u,h u) + s * partialV S F (u,h u) =
      partialU T G (u,h u) + s * partialV T G (u,h u) := by
  have hparam := (hasDerivWithinAt_id u J).prodMk hcurve
  have hFD := hF.hasFDerivWithinAt.comp_hasDerivWithinAt u hparam hmapS
  have hGD := hG.hasFDerivWithinAt.comp_hasDerivWithinAt u hparam hmapT
  have he := (hFD.derivWithin hJ).symm.trans
    ((hGD.congr heq (heq u hu)).derivWithin hJ)
  have hsplit : ((1 : ℝ),s) = (1,0) + s • ((0 : ℝ),1) := by simp
  rw [hsplit, map_add, map_add, map_smul, map_smul] at he
  exact he

/-- Graph node SEAM-C3-S1 (RR64B-CLOSE §2.4, matching curve terms).
On an actual common C2 field, the pure incoming cubic trace is fixed
by the derivative of the shared second incoming trace along the curve
and the common mixed cubic. For a nonzero curve slope the same
argument fixes the pure outgoing cubic trace. -/
theorem seamC3S1_pureThirdJetsAgreeOnMatchingCurve
    {D S T : Set (ℝ × ℝ)} {J : Set ℝ} {h : ℝ → ℝ} {f : ℝ × ℝ → ℝ}
    {u s : ℝ}
    (hu : u ∈ J) (hJ : UniqueDiffWithinAt ℝ J u)
    (hD : UniqueDiffOn ℝ D) (hS : UniqueDiffOn ℝ S) (hT : UniqueDiffOn ℝ T)
    (hSD : S ⊆ D) (hTD : T ⊆ D)
    (hcurve : HasDerivWithinAt h s J u)
    (hmapS : MapsTo (fun x => (x,h x)) J S) (hmapT : MapsTo (fun x => (x,h x)) J T)
    (hf : ContDiffOn ℝ 2 f D) (hfS : ContDiffOn ℝ 3 f S) (hfT : ContDiffOn ℝ 3 f T) :
    let p := (u,h u)
    let U := partialU S
    let V := partialV S
    let U' := partialU T
    let V' := partialV T
    (V (U (U f)) p = V' (U' (U' f)) p → U (U (U f)) p = U' (U' (U' f)) p) ∧
    (s ≠ 0 → U (V (V f)) p = U' (V' (V' f)) p → V (V (V f)) p = V' (V' (V' f)) p) := by
  intro p U V U' V'
  have hUU {A : Set (ℝ × ℝ)} (hAD : A ⊆ D) (hA : UniqueDiffOn ℝ A) :
      EqOn (partialU A (partialU A f)) (partialU D (partialU D f)) A := by
    simpa [Function.iterate_succ_apply'] using
      mainNoncollapsing_mixedJetRestrict hAD hA hD 2 0 hf
  have hVV {A : Set (ℝ × ℝ)} (hAD : A ⊆ D) (hA : UniqueDiffOn ℝ A) :
      EqOn (partialV A (partialV A f)) (partialV D (partialV D f)) A := by
    simpa [Function.iterate_succ_apply'] using
      mainNoncollapsing_mixedJetRestrict hAD hA hD 0 2 hf
  have huS := hmapS hu
  have huT := hmapT hu
  have hdUU {A : Set (ℝ × ℝ)} (hA : UniqueDiffOn ℝ A) (hfA : ContDiffOn ℝ 3 f A)
      (hp : p ∈ A) : DifferentiableWithinAt ℝ (partialU A (partialU A f)) A p :=
    ((contDiffOn_partialU (n := 1) (contDiffOn_partialU (n := 2) hfA hA) hA).differentiableOn
      (by norm_num)) p hp
  have hdVV {A : Set (ℝ × ℝ)} (hA : UniqueDiffOn ℝ A) (hfA : ContDiffOn ℝ 3 f A)
      (hp : p ∈ A) : DifferentiableWithinAt ℝ (partialV A (partialV A f)) A p :=
    ((contDiffOn_partialV (n := 1) (contDiffOn_partialV (n := 2) hfA hA) hA).differentiableOn
      (by norm_num)) p hp
  constructor
  · intro hmix
    have heq := matchingCurveDerivative hu hJ hcurve hmapS hmapT
      (hdUU hS hfS huS) (hdUU hT hfT huT)
      (fun x hx => (hUU hSD hS (hmapS hx)).trans (hUU hTD hT (hmapT hx)).symm)
    change U (U (U f)) p + s * V (U (U f)) p =
      U' (U' (U' f)) p + s * V' (U' (U' f)) p at heq
    rwa [hmix, add_left_inj] at heq
  · intro hs hmix
    have heq := matchingCurveDerivative hu hJ hcurve hmapS hmapT
      (hdVV hS hfS huS) (hdVV hT hfT huT)
      (fun x hx => (hVV hSD hS (hmapS hx)).trans (hVV hTD hT (hmapT hx)).symm)
    change U (V (V f)) p + s * V (V (V f)) p =
      U' (V' (V' f)) p + s * V' (V' (V' f)) p at heq
    rw [hmix, add_right_inj] at heq
    exact mul_left_cancel₀ hs heq

/-- Graph node SEAM-C3-S1 (RR64B-CLOSE §2.4, matching curve terms
from the mixed equation). A C1 mixed source on the common C2 domain
identifies the mixed cubics on the two classical sides. The side
equations then fix both pure cubic curve data when the curve slope
is nonzero. -/
theorem seamC3S1_pureThirdCurveTermsOfCommonMixedSource
    {D S T : Set (ℝ × ℝ)} {J : Set ℝ} {h : ℝ → ℝ} {f : ℝ × ℝ → ℝ}
    {u s : ℝ}
    (hu : u ∈ J) (hJ : UniqueDiffWithinAt ℝ J u)
    (hD : UniqueDiffOn ℝ D) (hS : UniqueDiffOn ℝ S) (hT : UniqueDiffOn ℝ T)
    (hSD : S ⊆ D) (hTD : T ⊆ D)
    (hclS : S ⊆ closure (interior S)) (hclT : T ⊆ closure (interior T))
    (hcurve : HasDerivWithinAt h s J u)
    (hmapS : MapsTo (fun x => (x,h x)) J S) (hmapT : MapsTo (fun x => (x,h x)) J T)
    (hf : ContDiffOn ℝ 2 f D) (hfS : ContDiffOn ℝ 3 f S) (hfT : ContDiffOn ℝ 3 f T)
    (hsource : ContDiffOn ℝ 1 (partialU D (partialV D f)) D) :
    let p := (u,h u)
    let U := partialU S
    let V := partialV S
    let U' := partialU T
    let V' := partialV T
    U (U (U f)) p = U' (U' (U' f)) p ∧
      (s ≠ 0 → V (V (V f)) p = V' (V' (V' f)) p) := by
  intro p U V U' V'
  let F := partialU D (partialV D f)
  have hmix {A : Set (ℝ × ℝ)} (hAD : A ⊆ D) (hA : UniqueDiffOn ℝ A)
      (hcl : A ⊆ closure (interior A)) (hreg : ContDiffOn ℝ 3 f A) (hp : p ∈ A) :
      partialV A (partialU A (partialU A f)) p = partialU D F p ∧
        partialU A (partialV A (partialV A f)) p = partialV D F p := by
    have hbase : EqOn (partialU A (partialV A f)) F A := by
      simpa [F] using mainNoncollapsing_mixedJetRestrict hAD hA hD 1 1 hf
    have hswap : EqOn (partialV A (partialU A f)) F A :=
      fun q hq => (partialU_partialV_comm (hreg.of_le (by norm_num)) hA hq (hcl hq)).symm.trans
        (hbase hq)
    have hUD : partialU A F p = partialU D F p := by
      unfold partialU
      rw [fderivWithin_subset hAD (hA p hp) (hsource.differentiableOn (by norm_num) p (hAD hp))]
    have hVD : partialV A F p = partialV D F p := by
      unfold partialV
      rw [fderivWithin_subset hAD (hA p hp) (hsource.differentiableOn (by norm_num) p (hAD hp))]
    constructor
    · rw [← partialU_partialV_comm (contDiffOn_partialU (n := 2) hreg hA) hA hp (hcl hp),
        partialU_congr hswap hp, hUD]
    · rw [partialU_partialV_comm (contDiffOn_partialV (n := 2) hreg hA) hA hp (hcl hp),
        partialV_congr hbase hp, hVD]
  have hmS := hmix hSD hS hclS hfS (hmapS hu)
  have hmT := hmix hTD hT hclT hfT (hmapT hu)
  have hpure := seamC3S1_pureThirdJetsAgreeOnMatchingCurve hu hJ hD hS hT hSD hTD
    hcurve hmapS hmapT hf hfS hfT
  exact ⟨hpure.1 (hmS.1.trans hmT.1.symm), fun hs => hpure.2 hs (hmS.2.trans hmT.2.symm)⟩

/-- Graph node SEAM-C3-S1 (RR64B-CLOSE §2.4, scalar and lapse curve terms).
For restrictions of the common C2 solution that are classical up to
the matching curve, the scalar and lapse equations identify the pure
third curve terms. The outgoing identification uses the nonzero
slope of the matching curve. -/
theorem seamC3S1_scalarLapseCurveTerms
    {Λ : ℝ} {D S T : Set (ℝ × ℝ)} {Ω r φ : ℝ × ℝ → ℝ}
    {J : Set ℝ} {h : ℝ → ℝ} {u s : ℝ}
    (hu : u ∈ J) (hJ : UniqueDiffWithinAt ℝ J u)
    (hsol : IsDoubleNullSolution 2 Λ D Ω r φ)
    (hsolS : IsDoubleNullSolution 3 Λ S Ω r φ)
    (hsolT : IsDoubleNullSolution 3 Λ T Ω r φ)
    (hSD : S ⊆ D) (hTD : T ⊆ D)
    (hclS : S ⊆ closure (interior S)) (hclT : T ⊆ closure (interior T))
    (hr : ∀ q ∈ D, 0 < r q)
    (hcurve : HasDerivWithinAt h s J u)
    (hmapS : MapsTo (fun x => (x,h x)) J S) (hmapT : MapsTo (fun x => (x,h x)) J T) :
    let p := (u,h u)
    let L := fun q => Real.log (Ω q)
    ∀ f ∈ ({φ,L} : Set (ℝ × ℝ → ℝ)),
      partialU S (partialU S (partialU S f)) p = partialU T (partialU T (partialU T f)) p ∧
      (s ≠ 0 →
        partialV S (partialV S (partialV S f)) p = partialV T (partialV T (partialV T f)) p) := by
  intro p L f hf
  obtain ⟨_, hD, hΩ, hr₃, hφ, hpos, hEq⟩ := hsol
  have hr₂ : ContDiffOn ℝ 2 r D := hr₃.of_le (by norm_num)
  have hp := contDiffOn_partialU (n := 1) hφ hD
  have hq := contDiffOn_partialV (n := 1) hφ hD
  have ha := contDiffOn_partialU (n := 1) hr₂ hD
  have hb := contDiffOn_partialV (n := 1) hr₂ hD
  have hφmixed : ContDiffOn ℝ 1 (partialU D (partialV D φ)) D := by
    have H := ((ha.mul hq).add (hb.mul hp)).neg.div
      (contDiffOn_const.mul (hr₂.of_le (by norm_num) : ContDiffOn ℝ 1 r D))
      (fun z hz => mul_ne_zero (by norm_num : (2 : ℝ) ≠ 0) (hr z hz).ne')
    apply H.congr
    intro z hz
    change partialU D (partialV D φ) z =
      -(partialU D r z * partialV D φ z + partialV D r z * partialU D φ z) / (2 * r z)
    apply (eq_div_iff (mul_ne_zero (by norm_num : (2 : ℝ) ≠ 0) (hr z hz).ne')).mpr
    linear_combination (hEq z hz).1
  have hLmixed : ContDiffOn ℝ 1 (partialU D (partialV D L)) D := by
    have H := (hp.neg.mul hq).add
      (contDiffOn_const.mul (hΩ.of_le (by norm_num) : ContDiffOn ℝ 1 Ω D) :
        ContDiffOn ℝ 1 (fun z => (Λ / 2) * Ω z) D)
    apply H.congr
    intro z hz
    change partialU D (partialV D (fun q => Real.log (Ω q))) z =
      -partialU D φ z * partialV D φ z + (Λ / 2) * Ω z
    linarith only [(hEq z hz).2.2.1]
  have hTransfer {g : ℝ × ℝ → ℝ} (hg : ContDiffOn ℝ 2 g D)
      (hgS : ContDiffOn ℝ 3 g S) (hgT : ContDiffOn ℝ 3 g T)
      (hm : ContDiffOn ℝ 1 (partialU D (partialV D g)) D) :=
    seamC3S1_pureThirdCurveTermsOfCommonMixedSource hu hJ hD hsolS.2.1 hsolT.2.1
      hSD hTD hclS hclT hcurve hmapS hmapT hg hgS hgT hm
  rcases (mem_insert_iff.mp hf) with rfl | hLf
  · exact hTransfer hφ hsolS.2.2.2.2.1 hsolT.2.2.2.2.1 hφmixed
  · rw [mem_singleton_iff.mp hLf]
    exact hTransfer (hΩ.log fun z hz => (hpos z hz).ne')
      (hsolS.2.2.1.log fun z hz => (hpos z (hSD hz)).ne')
      (hsolT.2.2.1.log fun z hz => (hpos z (hTD hz)).ne') hLmixed

end CriticalCollapse.NonColl
