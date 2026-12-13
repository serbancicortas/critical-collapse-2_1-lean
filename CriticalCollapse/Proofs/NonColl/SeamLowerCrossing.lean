module

public import CriticalCollapse.Proofs.NonColl.SeamIncomingCrossing
public import CriticalCollapse.Proofs.NonColl.SeamUpperCrossing

@[expose] public section

namespace CriticalCollapse.NonColl

open Set Filter NCData Elem Rrx294 RrChainC DoubleNull
open scoped Topology

private theorem stripBand_subset_closureInterior {c Λ uIn ε l b : ℝ}
    (hc : cEps c ε ≠ 0)
    (htop : b ≤ epsilonSeam c Λ ε) (hb : b ≤ 0) :
    let S := firstStrip c Λ uIn ε ∩ Prod.snd ⁻¹' Ioo l b
    S ⊆ closure (interior S) := by
  intro S q hq
  have hu : q.1 < uEps ε := by
    refine hq.1.1.2.1.lt_of_ne ?_
    intro he
    have hs := hq.1.1.2.2.1
    rw [he] at hs
    exact (lt_irrefl q.2) (hq.2.2.trans_le (htop.trans hs))
  have hcont : Continuous (vCurveEps c Λ ε) := by
    rw [show vCurveEps c Λ ε = fun x =>
      -(curveCoeffEps c Λ ε * |x| ^ ((cEps c ε)^2 + 2)) from
      funext (RrChainA.rrP_curveFormula hc)]
    exact (continuous_const.mul
      ((Real.continuous_rpow_const (by positivity)).comp continuous_abs)).neg
  let W : Set (ℝ × ℝ) := {z | z.1 ∈ Ioo uIn (uEps ε) ∧
    z.2 ∈ Ioo l b ∧ vCurveEps c Λ ε z.1 < z.2}
  have hW : IsOpen W := (isOpen_Ioo.preimage continuous_fst).inter
    ((isOpen_Ioo.preimage continuous_snd).inter
      (isOpen_lt (hcont.comp continuous_fst) continuous_snd))
  have hWS : W ⊆ S := fun z hz =>
    ⟨⟨⟨hz.1.1.le, hz.1.2.le, hz.2.2.le, hz.2.1.2.le.trans hb⟩,
      hz.2.1.2.le.trans htop⟩, hz.2.1⟩
  apply Metric.mem_closure_iff.mpr
  intro δ hδ
  obtain ⟨y,hy₁,hy₂⟩ := exists_between (lt_min hq.2.2 (lt_add_of_pos_right q.2 hδ))
  have hyCurve := hq.1.1.2.2.1.trans_lt hy₁
  have hNear : {x | vCurveEps c Λ ε x < y} ∩ Metric.ball q.1 δ ∈ 𝓝 q.1 :=
    inter_mem (hcont.continuousAt (Iio_mem_nhds hyCurve)) (Metric.ball_mem_nhds _ hδ)
  have hqClosure : q.1 ∈ closure (Ioo uIn (uEps ε)) := by
    rw [closure_Ioo (hq.1.1.1.trans_lt hu).ne]
    exact ⟨hq.1.1.1, hu.le⟩
  obtain ⟨x,hxNear,hx⟩ := mem_closure_iff_nhds.mp hqClosure _ hNear
  refine ⟨(x,y), interior_maximal hWS hW
    ⟨hx, ⟨hq.2.1.trans hy₁, hy₂.trans_le (min_le_left _ _)⟩, hxNear.1⟩, ?_⟩
  rw [dist_comm, Prod.dist_eq, max_lt_iff]
  exact ⟨hxNear.2, by
    rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hy₁)]
    linarith only [hy₂.trans_le (min_le_right _ _)]⟩

private theorem eventually_onShrinkingSlices
    {S : Set (ℝ × ℝ)} {p : ℝ × ℝ} {endpoint : ℝ → ℝ}
    {P : ℝ × ℝ → Prop}
    (he : Tendsto (fun q : ℝ × ℝ => endpoint q.1) (𝓝[S] p) (𝓝 p.2))
    (hSlice : ∀ᶠ q in 𝓝[S] p, MapsTo (fun t => (q.1,t)) (uIcc (endpoint q.1) q.2) S)
    (hP : ∀ᶠ q in 𝓝[S] p, P q) :
    ∀ᶠ q in 𝓝[S] p, ∀ t ∈ uIcc (endpoint q.1) q.2, P (q.1,t) := by
  obtain ⟨δ,hδ,hP⟩ := Metric.mem_nhdsWithin_iff.mp hP
  have hq : ∀ᶠ q in 𝓝[S] p, q ∈ Metric.ball p δ :=
    nhdsWithin_le_nhds (Metric.ball_mem_nhds p hδ)
  filter_upwards [hSlice, hq, he.eventually (Metric.ball_mem_nhds p.2 hδ)] with q hs hq he t ht
  have hdist := max_lt_iff.mp (show max (dist q.1 p.1) (dist q.2 p.2) < δ from hq)
  refine hP ⟨?_, hs ht⟩
  change max (dist q.1 p.1) (dist t p.2) < δ
  refine max_lt_iff.mpr ⟨hdist.1, ?_⟩
  have hinterval : t ∈ Ioo (p.2 - δ) (p.2 + δ) := by
    have hl : endpoint q.1 ∈ Ioo (p.2 - δ) (p.2 + δ) := by
      change dist (endpoint q.1) p.2 < δ at he
      rw [Real.dist_eq, abs_lt] at he
      exact ⟨by linarith [he.1], by linarith [he.2]⟩
    have hr : q.2 ∈ Ioo (p.2 - δ) (p.2 + δ) := by
      have hh := hdist.2
      rw [Real.dist_eq, abs_lt] at hh
      exact ⟨by linarith [hh.1], by linarith [hh.2]⟩
    rcases mem_uIcc.mp ht with h | h
    · exact ⟨hl.1.trans_le h.1, h.2.trans_lt hr.2⟩
    · exact ⟨hr.1.trans_le h.1, h.2.trans_lt hl.2⟩
  rcases hinterval with ⟨ha,hb⟩
  rw [Real.dist_eq, abs_lt]
  exact ⟨by linarith, by linarith⟩

/-- Graph node SEAM-C3-S1 (RR64B-CLOSE §2.4, lower closure).
The common positive-radius C² solution supplies the local forcing
bounds for the incoming scalar and log-lapse traces. Differentiating
the scalar wave source supplies the mixed cubic used by both equations. -/
theorem seamC3S1_incomingTracesFromCommonLowerSolution
    {c Λ uIn ε l P Q : ℝ} {D : Set (ℝ × ℝ)} {Ω r φ : ℝ × ℝ → ℝ}
    (hΛ : Λ < 0) (hc : cEps c ε ≠ 0) (hε : 0 < ε)
    (hlow : vCurveEps c Λ ε uIn < uEps ε)
    (hl : l < uEps ε) (htop : uEps ε < epsilonSeam c Λ ε)
    (hIn : uIn ≤ uEps ε) (hcommon : IsDoubleNullSolution 2 Λ D Ω r φ)
    (hpos : ∀ q ∈ D, 0 < r q) :
    let v := uEps ε
    let E := inverseEpsilonCurve c Λ ε
    let p := (E v,v)
    let S := firstStrip c Λ uIn ε ∩ Prod.snd ⁻¹' Ioo l v
    let U := partialU S
    let L := fun q => Real.log (Ω q)
    let X := U (U (U φ))
    let Y := U (U (U L))
    S ⊆ D → p ∈ D → IsDoubleNullSolution 3 Λ S Ω r φ →
    Tendsto (fun t => X (E t,t)) (𝓝[Ioo l v] v) (𝓝 P) →
    Tendsto (fun t => Y (E t,t)) (𝓝[Ioo l v] v) (𝓝 Q) →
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
  let endpoint := vCurveEps c Λ ε
  obtain ⟨he, hslice⟩ := seamC3S1_lowerTransverseSlicesAtCurveCrossing
    hΛ hc hε hlow hl htop hIn
  have hclosed := hslice.mono (fun _ hq => hq.2.1)
  have hseed : Tendsto (fun q : ℝ × ℝ => endpoint q.1) (𝓝[S] p) (𝓝[Ioo l v] v) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨he, ?_⟩
    filter_upwards [hclosed] with q hq
    exact (hq left_mem_uIcc).2
  have hi : ∀ᶠ q in 𝓝[S] p, E (endpoint q.1) = q.1 := by
    filter_upwards [hslice] with q hq
    have hu := hq.1.2.1.trans_lt (uEps_neg hε)
    have hv := vCurveEps_neg c Λ ε q.1 hΛ hc hu
    obtain ⟨hneg, heq⟩ := rr64bW_inverseCurve hΛ hc hv
    exact (rr64bW_curveStrictMono hΛ hc).injOn hneg.le hu.le heq
  have hX' : Tendsto (fun q : ℝ × ℝ => X (q.1,endpoint q.1)) (𝓝[S] p) (𝓝 P) := by
    apply (hX.comp hseed).congr'
    filter_upwards [hi] with q hq
    rw [Function.comp_apply, hq]
  have hY' : Tendsto (fun q : ℝ × ℝ => Y (q.1,endpoint q.1)) (𝓝[S] p) (𝓝 Q) := by
    apply (hY.comp hseed).congr'
    filter_upwards [hi] with q hq
    rw [Function.comp_apply, hq]
  have hclosure : S ⊆ closure (interior S) :=
    stripBand_subset_closureInterior hc htop.le (uEps_neg hε).le
  have hrS : ∀ q ∈ S, 0 < r q := fun q hq => hpos q (hSD hq)
  let F := fun q => (-4 * U (U r) q * U (V φ) q - 5 * U r q * U (U (V φ)) q -
    U (U (U r)) q * V φ q - U (U (V r)) q * U φ q -
    2 * U (V r) q * U (U φ) q) / (2 * Real.sqrt (r q))
  let H := fun q => -2 * U (U φ) q * U (V φ) q -
    U φ q * U (U (V φ)) q + (Λ / 2) * U (U Ω) q
  have hWave : ∀ q ∈ S, 2 * r q * U (V φ) q + U r q * V φ q + V r q * U φ q = 0 := by
    intro q hq
    dsimp only [U, V]
    linarith only [(hsol.2.2.2.2.2.2 q hq).1]
  let W := fun q => Real.sqrt (r q) * X q
  have hWeighted : ContinuousOn W S :=
    hsol.2.2.2.1.continuousOn.sqrt.mul
      ((contDiffOn_partialU (n := 0) (contDiffOn_partialU (n := 1)
        (contDiffOn_partialU (n := 2) hsol.2.2.2.2.1 hS) hS) hS).continuousOn)
  have hDeriv (q : ℝ × ℝ) (hq : q ∈ interior S) :
      HasDerivAt (fun t => W (q.1,t)) (F q) q.2 := by
    have hqS := interior_subset hq
    have hr₃ : ContDiffOn ℝ 3 r S := hsol.2.2.2.1.of_le (by norm_num)
    have hPr := RiEps.interior_partialV_slice (hr₃.differentiableOn (by norm_num) q hqS) hq
    have hPx := RiEps.scalarWave_thirdU_slice hS hclosure hr₃ hsol.2.2.2.2.1 hWave
      (fun z hz => (hrS z (interior_subset hz)).ne') hq
    have hEq := RiEps.scalarWave_thirdU_equation hS hclosure hr₃ hsol.2.2.2.2.1 hWave hqS (hrS q hqS).ne'
    have hCoeff : V r q / (2 * Real.sqrt (r q)) * X q +
        Real.sqrt (r q) * U (U (U (V φ))) q = F q := by
      dsimp only [F, X]
      field_simp [(Real.sqrt_pos.mpr (hrS q hqS)).ne']
      rw [Real.sq_sqrt (hrS q hqS).le]
      linarith only [hEq]
    exact hCoeff ▸ (hPr.sqrt (hrS q hqS).ne').mul hPx
  have hv : Tendsto Prod.snd (𝓝[S] p) (𝓝 p.2) :=
    continuous_snd.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hSeedMap : Tendsto (fun q : ℝ × ℝ => (q.1,endpoint q.1)) (𝓝[S] p) (𝓝[S] p) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨(continuous_fst.continuousAt.tendsto.mono_left
      nhdsWithin_le_nhds).prodMk_nhds he, ?_⟩
    exact hclosed.mono (fun _ hq => hq left_mem_uIcc)
  have hWSeed : Tendsto (fun q : ℝ × ℝ => W (q.1, endpoint q.1)) (𝓝[S] p)
      (𝓝 (Real.sqrt (r p) * P)) := (hrcont.tendsto.comp hSeedMap).sqrt.mul hX'
  have hW := seamC3S1_traceOfShrinkingTransverseSlices
    (f := fun q t => W (q.1,t)) he hv hWSeed (M := M₁)
    (g := fun q t => F (q.1,t)) (by
      filter_upwards [hslice, eventually_onShrinkingSlices he hclosed hb₁] with q hq hbound
      exact ⟨hWeighted.comp (continuous_const.prodMk continuous_id).continuousOn hq.2.1,
        fun t ht => ⟨hDeriv (q.1,t) (hq.2.2 ht), hbound t (Ioo_subset_Icc_self ht)⟩⟩)
  have hden := (Real.sqrt_pos.mpr (hpos p hp)).ne'
  have hXlim : Tendsto X (𝓝[S] p) (𝓝 P) := by
    have hquot := hW.div hrcont.tendsto.sqrt hden
    rw [mul_div_cancel_left₀ P hden] at hquot
    apply hquot.congr'
    filter_upwards [self_mem_nhdsWithin (a := p) (s := S)] with q hq
    exact mul_div_cancel_left₀ (X q) (Real.sqrt_pos.mpr (hrS q hq)).ne'
  have hXBound : ∀ᶠ q in 𝓝[S] p, |X q| ≤ |P| + 1 :=
    (hXlim.abs.eventually (Iio_mem_nhds (by linarith))).mono (fun _ hq => le_of_lt hq)
  let M := M₁ + (|P| + 1) * M₂ + M₃
  apply seamC3S1_incomingTracesAtCurveCrossing (D := S) (M := M)
    hsol hclosure hrS (hpos p hp) hrcont (Subset.rfl) he
    (hslice.mono fun _ hq => hq.2) hX' hY'
  filter_upwards [eventually_onShrinkingSlices he hclosed
    (hb₁.and (hXBound.and (hb₂.and hb₃)))] with q hq t ht
  obtain ⟨hF,hX,hV,hH⟩ := hq t (Ioo_subset_Icc_self ht)
  refine ⟨hF.trans (by dsimp only [M]; linarith [mul_nonneg (by positivity : 0 ≤ |P| + 1) hM₂.le]), ?_⟩
  have hmul := mul_le_mul hX hV (abs_nonneg _) (by positivity)
  have heq : -X (q.1,t) * V φ (q.1,t) - 2 * U (U φ) (q.1,t) * U (V φ) (q.1,t) -
      U φ (q.1,t) * U (U (V φ)) (q.1,t) + (Λ / 2) * U (U Ω) (q.1,t) =
      -X (q.1,t) * V φ (q.1,t) + H (q.1,t) := by dsimp only [H]; ring
  rw [heq]
  exact (abs_add_le _ _).trans (by
    rw [abs_mul, abs_neg]
    dsimp only [M]
    linarith only [hmul,hH,hM₁])

/-- Graph node SEAM-C3-S1 (RR64B-CLOSE §2.4, curve initialization).
The incoming cubic terms on a strip side converge to the Region I
values at the crossing when both solutions restrict the same C²
fields. Differentiating the common second derivatives along the
matching curve identifies the two side values before taking limits. -/
theorem seamC3S1_matchingCurveIncomingSeed
    {c Λ uIn ε : ℝ} {T D : Set (ℝ × ℝ)} {W K : Set ℝ}
    {Ω r φ : ℝ × ℝ → ℝ}
    (hΛ : Λ < 0) (hc : cEps c ε ≠ 0) (hε : 0 < ε)
    (hK : IsOpen K) (hKr : K ⊆ Ioo uIn (uEps ε))
    (hKp : inverseEpsilonCurve c Λ ε (uEps ε) ∈ K)
    (hcurveT : MapsTo (fun u => (u,vCurveEps c Λ ε u)) K T)
    (hTD : T ⊆ D) (hTc : T ⊆ closure (interior T))
    (hcommon : IsDoubleNullSolution 2 Λ D Ω r φ)
    (hI : IsDoubleNullSolution 3 Λ T Ω r φ) (hr : ∀ q ∈ D, 0 < r q) :
    let v := uEps ε
    let E := inverseEpsilonCurve c Λ ε
    let p := (E v,v)
    let S := firstStrip c Λ uIn ε ∩ Prod.snd ⁻¹' W
    let L := fun q => Real.log (Ω q)
    IsOpen W → S ⊆ D → S ⊆ closure (interior S) → IsDoubleNullSolution 3 Λ S Ω r φ →
    ∀ f ∈ ({φ,L} : Set (ℝ × ℝ → ℝ)),
      Tendsto (fun t => (partialU S)^[3] f (E t,t)) (𝓝[W] v)
        (𝓝 ((partialU T)^[3] f p)) := by
  intro v E p S L hW hSD hSc hsol f hf
  have hv : v < 0 := uEps_neg hε
  have hE : Continuous E := by
    unfold E inverseEpsilonCurve
    exact ((Real.continuous_rpow_const (by positivity)).comp
      (continuous_id.neg.div_const _)).neg
  let C := vCurveEps c Λ ε
  have hC : Continuous C := by
    rw [show C = fun u => -(curveCoeffEps c Λ ε * |u| ^ ((cEps c ε)^2 + 2)) from
      funext (RrChainA.rrP_curveFormula hc)]
    exact (continuous_const.mul
      ((Real.continuous_rpow_const (by positivity)).comp continuous_abs)).neg
  have hCneg (u : ℝ) (hu : u < 0) : ∃ a, HasDerivAt C a u := by
    rw [show C = fun x => -(curveCoeffEps c Λ ε * |x| ^ ((cEps c ε)^2 + 2)) from
      funext (RrChainA.rrP_curveFormula hc)]
    have ha : DifferentiableAt ℝ (fun x : ℝ => |x|) u :=
      (hasDerivAt_abs_neg hu).differentiableAt
    have hd := (differentiableAt_const (c := curveCoeffEps c Λ ε)).mul
      (ha.rpow_const (p := (cEps c ε)^2 + 2) (Or.inl (abs_ne_zero.mpr hu.ne)))
    exact ⟨_, hd.neg.hasDerivAt⟩
  have hEnear : Tendsto E (𝓝[W] v) (𝓝 (E v)) :=
    hE.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hseed : ∀ᶠ t in 𝓝[W] v, t < 0 ∧ t ∈ W ∧ E t ∈ K := by
    filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds hv), self_mem_nhdsWithin,
      hEnear.eventually (hK.mem_nhds hKp)] with t ht hw hk
    exact ⟨ht,hw,hk⟩
  have hp : p ∈ T := by
    have h := hcurveT hKp
    change (E v, vCurveEps c Λ ε (inverseEpsilonCurve c Λ ε v)) ∈ T at h
    rw [(rr64bW_inverseCurve hΛ hc hv).2] at h
    exact h
  have hTend : Tendsto (fun t => (E t,t)) (𝓝[W] v) (𝓝[T] p) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨(hE.prodMk continuous_id).continuousAt.tendsto.mono_left
      nhdsWithin_le_nhds, ?_⟩
    filter_upwards [hseed] with t ht
    have h := hcurveT ht.2.2
    change (E t, vCurveEps c Λ ε (inverseEpsilonCurve c Λ ε t)) ∈ T at h
    rw [(rr64bW_inverseCurve hΛ hc ht.1).2] at h
    exact h
  have hfT : ContDiffOn ℝ 3 f T := by
    simp only [mem_insert_iff, mem_singleton_iff] at hf
    rcases hf with rfl | rfl
    · exact hI.2.2.2.2.1
    · exact hI.2.2.1.log (fun q hq => (hI.2.2.2.2.2.1 q hq).ne')
  have hT3 := GGGou2.contDiffOn_iterate_partialU hI.2.1 3 0 (by simpa using hfT)
  apply ((hT3.continuousOn p hp).tendsto.comp hTend).congr'
  filter_upwards [hseed] with t ht
  let J := K ∩ C ⁻¹' W
  have hJ : IsOpen J := hK.inter (hW.preimage hC)
  have hEt : C (E t) = t := (rr64bW_inverseCurve hΛ hc ht.1).2
  have htJ : E t ∈ J := ⟨ht.2.2, by change C (E t) ∈ W; exact hEt.symm ▸ ht.2.1⟩
  have hmapS : MapsTo (fun u => (u,C u)) J S := by
    intro u hu
    have huK := hKr hu.1
    have hu₀ := huK.2.trans hv
    have hCu := vCurveEps_neg c Λ ε u hΛ hc hu₀
    have htop := (rr64bW_curveStrictMono hΛ hc) hu₀.le hv.le huK.2
    exact ⟨⟨⟨huK.1.le,huK.2.le,le_rfl,hCu.le⟩,htop.le⟩,hu.2⟩
  obtain ⟨a,ha⟩ := hCneg (E t) ((hKr ht.2.2).2.trans hv)
  have hMatch := (seamC3S1_scalarLapseCurveTerms htJ (hJ.uniqueDiffWithinAt htJ)
    hcommon hsol hI hSD hTD hSc hTc hr ha.hasDerivWithinAt hmapS
    (fun _ hu => hcurveT hu.1) f hf).1
  rw [hEt] at hMatch
  simpa only [Function.comp_apply, Function.iterate_succ_apply', Function.iterate_zero,
    Function.id_def] using hMatch.symm

/-- Graph node SEAM-C3-S1 (RR64B-CLOSE §2.4, lower crossing).
The lower-side scalar and log-lapse third incoming limits at the
matching-curve crossing equal the Region I jets there, for restrictions
of one common positive-radius solution. -/
theorem seamC3S1_lowerIncomingThirdJetsAtCrossing
    {c Λ uIn ε l : ℝ} {T D : Set (ℝ × ℝ)} {K : Set ℝ}
    {Ω r φ : ℝ × ℝ → ℝ}
    (hΛ : Λ < 0) (hc : cEps c ε ≠ 0) (hε : 0 < ε)
    (hlow : vCurveEps c Λ ε uIn < uEps ε)
    (hl : l < uEps ε) (htop : uEps ε < epsilonSeam c Λ ε)
    (hIn : uIn ≤ uEps ε) (hK : IsOpen K) (hKr : K ⊆ Ioo uIn (uEps ε))
    (hKp : inverseEpsilonCurve c Λ ε (uEps ε) ∈ K)
    (hcurveT : MapsTo (fun u => (u,vCurveEps c Λ ε u)) K T)
    (hTD : T ⊆ D) (hTc : T ⊆ closure (interior T))
    (hcommon : IsDoubleNullSolution 2 Λ D Ω r φ)
    (hI : IsDoubleNullSolution 3 Λ T Ω r φ) (hr : ∀ q ∈ D, 0 < r q) :
    let v := uEps ε
    let E := inverseEpsilonCurve c Λ ε
    let p := (E v,v)
    let S := firstStrip c Λ uIn ε ∩ Prod.snd ⁻¹' Ioo l v
    let L := fun q => Real.log (Ω q)
    S ⊆ D → IsDoubleNullSolution 3 Λ S Ω r φ →
    ∀ f ∈ ({φ,L} : Set (ℝ × ℝ → ℝ)),
      Tendsto ((partialU S)^[3] f) (𝓝[S] p) (𝓝 ((partialU T)^[3] f p)) := by
  intro v E p S L hSD hsol f hf
  have hSc : S ⊆ closure (interior S) :=
    stripBand_subset_closureInterior hc htop.le (uEps_neg hε).le
  have hp : p ∈ T := by
    have h := hcurveT hKp
    change (E v, vCurveEps c Λ ε (inverseEpsilonCurve c Λ ε v)) ∈ T at h
    rwa [(rr64bW_inverseCurve hΛ hc (uEps_neg hε)).2] at h
  have hseed := seamC3S1_matchingCurveIncomingSeed hΛ hc hε hK hKr hKp hcurveT
    hTD hTc hcommon hI hr isOpen_Ioo hSD hSc hsol
  have hφ := hseed φ (by simp)
  have hL := hseed L (by simp [L])
  have h := seamC3S1_incomingTracesFromCommonLowerSolution
    (P := ((partialU T)^[3] φ) p) (Q := ((partialU T)^[3] L) p) hΛ hc hε hlow hl htop hIn
    hcommon hr hSD (hTD hp) hsol (by simpa [Function.iterate_succ_apply'] using hφ)
    (by simpa [Function.iterate_succ_apply'] using hL)
  simp only [mem_insert_iff, mem_singleton_iff] at hf
  rcases hf with rfl | rfl
  · simpa [Function.iterate_succ_apply'] using h.1
  · simpa [Function.iterate_succ_apply'] using h.2

/-- Graph node SEAM-C3-S1 (RR64B-CLOSE §2.4, crossing).
The two physical strip sides have the same scalar and log-lapse third
incoming limits at the crossing. The common limit is the corresponding
Region I jet of the same solution. -/
theorem seamC3S1_incomingThirdJetsAtCrossing
    {c Λ uIn ε l h : ℝ} {T D : Set (ℝ × ℝ)} {K : Set ℝ}
    {Ω r φ : ℝ × ℝ → ℝ}
    (hΛ : Λ < 0) (hc : cEps c ε ≠ 0) (hε : 0 < ε)
    (hlow : vCurveEps c Λ ε uIn < uEps ε)
    (hl : l < uEps ε) (hh : uEps ε < h) (htop : h ≤ epsilonSeam c Λ ε)
    (hIn : uIn ≤ uEps ε) (hK : IsOpen K) (hKr : K ⊆ Ioo uIn (uEps ε))
    (hKp : inverseEpsilonCurve c Λ ε (uEps ε) ∈ K)
    (hcurveT : MapsTo (fun u => (u,vCurveEps c Λ ε u)) K T)
    (hTD : T ⊆ D) (hTc : T ⊆ closure (interior T))
    (hcommon : IsDoubleNullSolution 2 Λ D Ω r φ)
    (hI : IsDoubleNullSolution 3 Λ T Ω r φ) (hr : ∀ q ∈ D, 0 < r q) :
    let v := uEps ε
    let E := inverseEpsilonCurve c Λ ε
    let p := (E v,v)
    let S := firstStrip c Λ uIn ε ∩ Prod.snd ⁻¹' Ioo l v
    let S' := firstStrip c Λ uIn ε ∩ Prod.snd ⁻¹' Ioo v h
    let L := fun q => Real.log (Ω q)
    S ⊆ D → S' ⊆ D → IsDoubleNullSolution 3 Λ S Ω r φ → IsDoubleNullSolution 3 Λ S' Ω r φ →
    ∀ f ∈ ({φ,L} : Set (ℝ × ℝ → ℝ)),
      Tendsto ((partialU S)^[3] f) (𝓝[S] p) (𝓝 ((partialU T)^[3] f p)) ∧
        Tendsto ((partialU S')^[3] f) (𝓝[S'] p) (𝓝 ((partialU T)^[3] f p)) := by
  intro v E p S S' L hSD hS'D hsol hsol' f hf
  refine ⟨seamC3S1_lowerIncomingThirdJetsAtCrossing hΛ hc hε hlow hl (hh.trans_le htop)
    hIn hK hKr hKp hcurveT hTD hTc hcommon hI hr hSD hsol f hf, ?_⟩
  have hp : p ∈ T := by
    have h := hcurveT hKp
    change (E v, vCurveEps c Λ ε (inverseEpsilonCurve c Λ ε v)) ∈ T at h
    rwa [(rr64bW_inverseCurve hΛ hc (uEps_neg hε)).2] at h
  have htopNeg := vCurveEps_neg c Λ ε v hΛ hc (uEps_neg hε)
  have hS'c : S' ⊆ closure (interior S') :=
    stripBand_subset_closureInterior hc htop (htop.trans htopNeg.le)
  have hseed := seamC3S1_matchingCurveIncomingSeed hΛ hc hε hK hKr hKp hcurveT
    hTD hTc hcommon hI hr isOpen_Ioo hS'D hS'c hsol'
  have hφ := hseed φ (by simp)
  have hL := hseed L (by simp [L])
  have hjet := seamC3S1_incomingTracesFromCommonUpperSolution
    (P := ((partialU T)^[3] φ) p) (Q := ((partialU T)^[3] L) p) hΛ hc hε hlow hh htop hIn
    hcommon hr hS'D (hTD hp) hsol' (by simpa [Function.iterate_succ_apply'] using hφ)
    (by simpa [Function.iterate_succ_apply'] using hL)
  simp only [mem_insert_iff, mem_singleton_iff] at hf
  rcases hf with rfl | rfl
  · simpa [Function.iterate_succ_apply'] using hjet.1
  · simpa [Function.iterate_succ_apply'] using hjet.2

end CriticalCollapse.NonColl
