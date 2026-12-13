module

public import CriticalCollapse.Proofs.NonColl.SeamCommonScalarForcing

@[expose] public section

namespace CriticalCollapse.NonColl

open Set Filter
open scoped Topology Interval

private theorem sweptPrimitive {D : Set (ℝ × ℝ)} {g : ℝ × ℝ → ℝ}
    {endpoint : ℝ → ℝ} (hD : IsClosed D) (hg : ContinuousOn g D)
    (he : ContinuousOn (fun q : ℝ × ℝ => endpoint q.2) D) :
    ∃ G : ℝ × ℝ → ℝ, ContinuousOn G D ∧
      ∀ q : ℝ × ℝ, MapsTo (fun s : ℝ => (s,q.2)) (uIcc (endpoint q.2) q.1) D →
        G q = ∫ s in endpoint q.2..q.1, g (s,q.2) := by
  let gD : C(D, ℝ) := ⟨fun q => g q, continuousOn_iff_continuous_domRestrict.mp hg⟩
  obtain ⟨gExt, hgExt⟩ := gD.exists_restrict_eq hD
  let F (v : ℝ) (t : ℝ) := gExt (t,v)
  have hF : Continuous F.uncurry := gExt.continuous.comp continuous_swap
  have hprim := intervalIntegral.continuous_parametric_primitive_of_continuous
    (a₀ := (0 : ℝ)) (μ := MeasureTheory.volume) hF
  let G (q : ℝ × ℝ) :=
    (∫ t in 0..q.1, F q.2 t) - (∫ t in 0..endpoint q.2, F q.2 t)
  refine ⟨G, ?_, ?_⟩
  · exact (hprim.continuousOn.comp (continuous_snd.prodMk continuous_fst).continuousOn
      (mapsTo_univ _ _)).sub
      (hprim.continuousOn.comp (continuous_snd.continuousOn.prodMk he) (mapsTo_univ _ _))
  · intro q hq
    have hc : Continuous (F q.2) :=
      gExt.continuous.comp (continuous_id.prodMk continuous_const)
    change (∫ t in 0..q.1, F q.2 t) - (∫ t in 0..endpoint q.2, F q.2 t) = _
    calc
      _ = ∫ t in endpoint q.2..q.1, F q.2 t := by
        linarith only [intervalIntegral.integral_add_adjacent_intervals (μ := MeasureTheory.volume)
          (hc.intervalIntegrable 0 (endpoint q.2)) (hc.intervalIntegrable (endpoint q.2) q.1)]
      _ = ∫ t in endpoint q.2..q.1, g (t,q.2) := by
        apply intervalIntegral.integral_congr
        intro t ht
        exact congrArg (fun f : C(D, ℝ) => f ⟨(t,q.2),hq ht⟩) hgExt

/-- Graph node SEAM-C3-S1 (RR64B-CLOSE §2.4, ordered third transports).
Given a common C² solution and continuous scalar and lapse curve terms on a
closed swept patch, the C23 scalar and lapse representations give continuous
representatives of the third outgoing scalar and lapse derivatives and, by Ray v, the fourth
outgoing radius derivative on each classical side with contained slices. -/
theorem seamC3S1_commonThirdNormalTraces
    {Λ : ℝ} {D : Set (ℝ × ℝ)} {Ω r φ : ℝ × ℝ → ℝ}
    {endpoint Cφ CL : ℝ → ℝ}
    (hcommon : IsDoubleNullSolution 2 Λ D Ω r φ)
    (hD : IsClosed D) (hpos : ∀ q ∈ D, 0 < r q)
    (he : ContinuousOn (fun q : ℝ × ℝ => endpoint q.2) D)
    (hCφ : ContinuousOn (fun q : ℝ × ℝ => Cφ q.2) D)
    (hCL : ContinuousOn (fun q : ℝ × ℝ => CL q.2) D) :
    ∃ Q₃ W₃ R₄ : ℝ × ℝ → ℝ,
      ContinuousOn Q₃ D ∧ ContinuousOn W₃ D ∧ ContinuousOn R₄ D ∧
      ∀ S ⊆ D, IsDoubleNullSolution 3 Λ S Ω r φ → S ⊆ closure (interior S) →
      let U := partialU S
      let V := partialV S
      let M := U (V φ)
      let H := U (V r)
      let L := fun q => Real.log (Ω q)
      let g := fun q => (-5 * V r q * V M q - 4 * V (V r) q * M q -
        2 * H q * V (V φ) q - V H q * V φ q - V (V (V r)) q * U φ q) /
          (2 * Real.sqrt (r q))
      let n := fun q => -(U φ q * V (V (V φ)) q + 2 * M q * V (V φ) q +
        V M q * V φ q) + Λ / 2 * V (V Ω) q
      (∀ q ∈ S, MapsTo (fun s : ℝ => (s,q.2)) (uIcc (endpoint q.2) q.1) S) →
      (∀ q ∈ S, Real.sqrt (r q) * V (V (V φ)) q =
        Cφ q.2 + ∫ s in endpoint q.2..q.1, g (s,q.2)) →
      (∀ q ∈ S, V (V (V L)) q =
        CL q.2 + ∫ s in endpoint q.2..q.1, n (s,q.2)) →
      EqOn (V (V (V φ))) Q₃ S ∧ EqOn (V (V (V L))) W₃ S ∧
        EqOn (V (V (V (V r)))) R₄ S := by
  obtain ⟨g, hg, hgrestrict⟩ := seamC3S1_commonContinuousScalarIntegrand hcommon hpos
  obtain ⟨G, hG, hGint⟩ := sweptPrimitive hD hg he
  let Q₃ (q : ℝ × ℝ) := (Cφ q.2 + G q) / Real.sqrt (r q)
  have hQ₃ : ContinuousOn Q₃ D :=
    (hCφ.add hG).div hcommon.2.2.2.1.continuousOn.sqrt
      (fun q hq => (Real.sqrt_pos.mpr (hpos q hq)).ne')
  let U := partialU D
  let V := partialV D
  let L := fun q => Real.log (Ω q)
  let M := fun q => -(U r q * V φ q + V r q * U φ q) / (2 * r q)
  let H := fun q => Λ / 2 * (Ω q * r q)
  let R₂ := fun q => V L q * V r q - r q * (V φ q) ^ 2
  let M₁ := fun q => (-U r q * V (V φ) q - 3 * V r q * M q -
    H q * V φ q - R₂ q * U φ q) / (2 * r q)
  let n := fun q => -(U φ q * Q₃ q + 2 * M q * V (V φ) q + M₁ q * V φ q) +
    Λ / 2 * V (V Ω) q
  have hn : ContinuousOn n D := by
    obtain ⟨_, hUD, hΩ, hr, hφ, hΩpos, _⟩ := hcommon
    have hL := hΩ.log (fun q hq => (hΩpos q hq).ne')
    have hUr := (Calc.contDiffOn_partialU hUD (n := 2) hr).continuousOn
    have hVr := (Calc.contDiffOn_partialV hUD (n := 2) hr).continuousOn
    have hUφ := (Calc.contDiffOn_partialU hUD (n := 1) hφ).continuousOn
    have hVφ := (Calc.contDiffOn_partialV hUD (n := 1) hφ).continuousOn
    have hVL := (Calc.contDiffOn_partialV hUD (n := 1) hL).continuousOn
    have hVφ₂ := (Calc.contDiffOn_partialV hUD (n := 0)
      (Calc.contDiffOn_partialV hUD (n := 1) hφ)).continuousOn
    have hVΩ₂ := (Calc.contDiffOn_partialV hUD (n := 0)
      (Calc.contDiffOn_partialV hUD (n := 1) hΩ)).continuousOn
    have hrC := hr.continuousOn
    have hΩC := hΩ.continuousOn
    have hden : ∀ q ∈ D, 2 * r q ≠ 0 := fun q hq => mul_ne_zero two_ne_zero (hpos q hq).ne'
    have hM : ContinuousOn M D := by
      dsimp only [M, U, V]
      exact ((hUr.mul hVφ).add (hVr.mul hUφ)).neg.div (continuousOn_const.mul hrC) hden
    have hH : ContinuousOn H D := continuousOn_const.mul (hΩC.mul hrC)
    have hR₂ : ContinuousOn R₂ D := (hVL.mul hVr).sub (hrC.mul (hVφ.pow 2))
    have hM₁ : ContinuousOn M₁ D := by
      dsimp only [M₁, U, V]
      apply ContinuousOn.div _ (continuousOn_const.mul hrC) hden
      fun_prop
    dsimp only [n, U, V]
    fun_prop
  obtain ⟨N, hN, hNint⟩ := sweptPrimitive hD hn he
  let W₃ (q : ℝ × ℝ) := CL q.2 + N q
  have hW₃ : ContinuousOn W₃ D := hCL.add hN
  let R₄ (q : ℝ × ℝ) := W₃ q * V r q + 2 * V (V L) q * V (V r) q +
    V L q * V (V (V r)) q - V (V r) q * (V φ q) ^ 2 -
    4 * V r q * V φ q * V (V φ) q - 2 * r q * (V (V φ) q) ^ 2 -
    2 * r q * V φ q * Q₃ q
  have hR₄ : ContinuousOn R₄ D := by
    obtain ⟨_, hUD, hΩ, hr, hφ, hΩpos, _⟩ := hcommon
    have hL := hΩ.log (fun q hq => (hΩpos q hq).ne')
    have hr₁ := Calc.contDiffOn_partialV hUD (n := 2) hr
    have hr₂ := Calc.contDiffOn_partialV hUD (n := 1) hr₁
    have hVr := hr₁.continuousOn
    have hVr₂ := hr₂.continuousOn
    have hVr₃ := (Calc.contDiffOn_partialV hUD (n := 0) hr₂).continuousOn
    have hφ₁ := Calc.contDiffOn_partialV hUD (n := 1) hφ
    have hVφ := hφ₁.continuousOn
    have hVφ₂ := (Calc.contDiffOn_partialV hUD (n := 0) hφ₁).continuousOn
    have hL₁ := Calc.contDiffOn_partialV hUD (n := 1) hL
    have hVL := hL₁.continuousOn
    have hVL₂ := (Calc.contDiffOn_partialV hUD (n := 0) hL₁).continuousOn
    have hrC := hr.continuousOn
    dsimp only [R₄, V]
    fun_prop
  refine ⟨Q₃, W₃, R₄, hQ₃, hW₃, hR₄, ?_⟩
  intro S hSD hside hcl US VS MS HS LS gS nS hSlice hscalar hlapse
  have hSliceD (q : ℝ × ℝ) (hq : q ∈ S) :
      MapsTo (fun s : ℝ => (s,q.2)) (uIcc (endpoint q.2) q.1) D :=
    fun _ hs => hSD (hSlice q hq hs)
  have hQS : EqOn (VS (VS (VS φ))) Q₃ S := by
    intro q hq
    have heq := intervalIntegral.integral_congr (μ := MeasureTheory.volume)
      (fun s hs => hgrestrict S hSD hside hcl (hSlice q hq hs))
    change (∫ s in endpoint q.2..q.1, gS (s,q.2)) =
      ∫ s in endpoint q.2..q.1, g (s,q.2) at heq
    apply (eq_div_iff (Real.sqrt_pos.mpr (hpos q (hSD hq))).ne').2
    change VS (VS (VS φ)) q * Real.sqrt (r q) = Cφ q.2 + G q
    rw [mul_comm, hscalar q hq, heq, hGint q (hSliceD q hq)]
  have hnS : EqOn nS n S := by
    intro q hq
    have hlim : Tendsto (VS (VS (VS φ))) (𝓝[S] q) (𝓝 (Q₃ q)) := by
      apply ((hQ₃ q (hSD hq)).mono hSD).congr'
      filter_upwards [self_mem_nhdsWithin (a := q) (s := S)] with x hx
      exact (hQS hx).symm
    have htrace := seamC3S1_thirdLapseForcingOfCommonSolution
      hcommon hside hSD (hSD hq) hcl hpos hlim
    exact tendsto_nhds_unique (tendsto_pure_nhds _ q)
      (htrace.mono_left (pure_le_nhdsWithin hq))
  have hWS : EqOn (VS (VS (VS LS))) W₃ S := by
    intro q hq
    change VS (VS (VS LS)) q = CL q.2 + N q
    rw [hlapse q hq, hNint q (hSliceD q hq)]
    exact congrArg (CL q.2 + ·) (intervalIntegral.integral_congr
      (fun s hs => hnS (hSlice q hq hs)))
  refine ⟨hQS, hWS, ?_⟩
  intro q hq
  have hqtrace : Tendsto (VS (VS (VS φ))) (𝓝[S] q) (𝓝 (Q₃ q)) := by
    apply ((hQ₃ q (hSD hq)).mono hSD).congr'
    filter_upwards [self_mem_nhdsWithin (a := q) (s := S)] with x hx
    exact (hQS hx).symm
  have hwtrace : Tendsto (VS (VS (VS LS))) (𝓝[S] q) (𝓝 (W₃ q)) := by
    apply ((hW₃ q (hSD hq)).mono hSD).congr'
    filter_upwards [self_mem_nhdsWithin (a := q) (s := S)] with x hx
    exact (hWS hx).symm
  have htrace := seamC3S1_fourthRadiusTraceOfCommonSolution
    hcommon hside hSD (hSD hq) hqtrace hwtrace
  exact tendsto_nhds_unique (tendsto_pure_nhds _ q)
    (htrace.mono_left (pure_le_nhdsWithin hq))

/-- Graph node SEAM-C3-S1 (RR64B-CLOSE §2.4, curve terms).
Continuous one-sided curve terms with the same value at the crossing define a
single continuous curve term on the full chart interval. -/
theorem seamC3S1_curveTermAcrossSeam
    {a v₀ b : ℝ} {Cminus Cplus : ℝ → ℝ}
    (h₁ : a ≤ v₀) (h₂ : v₀ ≤ b)
    (hminus : ContinuousOn Cminus (Icc a v₀)) (hplus : ContinuousOn Cplus (Icc v₀ b))
    (hcross : Cminus v₀ = Cplus v₀) :
    ∃ C : ℝ → ℝ, ContinuousOn C (Icc a b) ∧
      EqOn C Cminus (Icc a v₀) ∧ EqOn C Cplus (Icc v₀ b) := by
  classical
  let C := (Icc a v₀).piecewise Cminus Cplus
  have hm : EqOn C Cminus (Icc a v₀) := piecewise_eqOn _ _ _
  have hp : EqOn C Cplus (Icc v₀ b) := by
    intro v hv
    by_cases hv' : v ∈ Icc a v₀
    · have hev : v = v₀ := le_antisymm hv'.2 hv.1
      exact (hm hv').trans (hev ▸ hcross)
    · exact piecewise_eq_of_notMem _ _ _ hv'
  refine ⟨C, ?_, hm, hp⟩
  rw [← Icc_union_Icc_eq_Icc h₁ h₂]
  exact (hminus.congr hm).union_of_isClosed (hplus.congr hp) isClosed_Icc isClosed_Icc

end CriticalCollapse.NonColl
