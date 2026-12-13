module

public import CriticalCollapse.Proofs.O2Chain.J2Uniform
public import CriticalCollapse.Proofs.CondO2_J2.Geometry

@[expose] public section

namespace CriticalCollapse.Cond

open Set Filter Topology B0 O2Chain

/-- The ambient and intersection partials agree when the background domain
contains a neighborhood within the perturbed domain. -/
theorem o2J2_partialV_inter_eq_of_mem_nhdsWithin
    {D De : Set (ℝ × ℝ)} {p : ℝ × ℝ} (f : ℝ × ℝ → ℝ)
    (hLocal : D ∈ 𝓝[De] p) : partialV (D ∩ De) f p = partialV De f p := by
  have hEq : De =ᶠ[𝓝 p] De ∩ D := mem_nhdsWithin_iff_eventuallyEqSet.mp hLocal
  unfold partialV
  rw [inter_comm D De, fderivWithin_congr_set hEq.symm]

private theorem logDifference_partialV_of_segment
    {D De A : Set (ℝ × ℝ)} {ℓ ℓe : ℝ × ℝ → ℝ} {p : ℝ × ℝ} {w ε : ℝ}
    (hBg : DifferentiableWithinAt ℝ ℓ D p)
    (hPert : DifferentiableWithinAt ℝ ℓe De p) (hw : p.2 < w)
    (hseg : MapsTo (fun v => (p.1, v)) (Icc p.2 w) (D ∩ De))
    (hsegA : MapsTo (fun v => (p.1, v)) (Icc p.2 w) A) :
    let δℓ := fun q => ℓe q - (ε * (2 - ε) * Real.log 2 + (1 - ε) ^ 2 * ℓ q)
    DifferentiableWithinAt ℝ δℓ A p →
      partialV A δℓ p = partialV De ℓe p - (1 - ε) ^ 2 * partialV D ℓ p := by
  intro δℓ hδ
  let J := Icc p.2 w
  have hJ := uniqueDiffOn_Icc hw p.2 ⟨le_rfl, hw.le⟩
  have hline : HasDerivWithinAt (fun v => (p.1, v)) ((0 : ℝ), (1 : ℝ)) J p.2 :=
    (hasDerivWithinAt_const p.2 J p.1).prodMk (hasDerivWithinAt_id p.2 J)
  have htrace {S : Set (ℝ × ℝ)} {f : ℝ × ℝ → ℝ}
      (hf : DifferentiableWithinAt ℝ f S p) (hS : MapsTo (fun v => (p.1, v)) J S) :
      HasDerivWithinAt (fun v => f (p.1, v)) (partialV S f p) J p.2 :=
    hf.hasFDerivWithinAt.comp_hasDerivWithinAt p.2 hline hS
  have hBgTrace := htrace hBg (fun _ hv => (hseg hv).1)
  have hPertTrace := htrace hPert (fun _ hv => (hseg hv).2)
  have hSum : HasDerivWithinAt (fun v => δℓ (p.1, v))
      (partialV De ℓe p - (1 - ε) ^ 2 * partialV D ℓ p) J p.2 :=
    hPertTrace.fun_sub ((hBgTrace.const_mul ((1 - ε) ^ 2)).const_add _)
  exact ((htrace hδ hsegA).derivWithin hJ).symm.trans (hSum.derivWithin hJ)

/-- The common outgoing segment computes the two-domain log difference at the
initial edge by differentiating the same fields within the domain intersection. -/
theorem o2J2_bracket_on_common_segment
    {D De : Set (ℝ × ℝ)} {Ω r φ Ωe re φe : ℝ × ℝ → ℝ} {Λ c ε w : ℝ}
    {p : ℝ × ℝ} (hSol : IsDoubleNullSolution 2 Λ D Ω r φ)
    (hSole : IsDoubleNullSolution 2 Λ De Ωe re φe)
    (hp : p ∈ D) (hpe : p ∈ De)
    (hr : partialV D r p ≠ 0) (hre : partialV De re p ≠ 0)
    (hw : p.2 < w)
    (hseg : MapsTo (fun v => (p.1, v)) (Icc p.2 w) (D ∩ De)) :
    let ℓ := fun q => Real.log (Model2.renormLapse D Ω r q)
    let ℓe := fun q => Real.log (Model2.renormLapse De Ωe re q)
    let B := partialV D ℓ p - c ^ 2 / |p.2|
    let Be := partialV De ℓe p - ((1 - ε) * c) ^ 2 / |p.2|
    let δℓ := fun q => ℓe q - (ε * (2 - ε) * Real.log 2 + (1 - ε) ^ 2 * ℓ q)
    Be - B = partialV (D ∩ De) δℓ p - ε * (2 - ε) * B := by
  intro ℓ ℓe B Be δℓ
  have hBg : DifferentiableWithinAt ℝ ℓ D p := o2RiL1_logLapse_differentiable hSol hp hr
  have hPert : DifferentiableWithinAt ℝ ℓe De p := o2RiL1_logLapse_differentiable hSole hpe hre
  have hδ : DifferentiableWithinAt ℝ δℓ (D ∩ De) p :=
    (hPert.mono inter_subset_right).sub
      (((hBg.mono inter_subset_left).const_mul ((1 - ε) ^ 2)).const_add _)
  exact o2J2_bracket c ε p.2 _ _ _
    (logDifference_partialV_of_segment (ε := ε) hBg hPert hw hseg hseg hδ)

/-- On a common outgoing segment the bracket identity holds whenever the
ambient log difference is differentiable. Otherwise `partialV` is zero, so
the identity requires the outgoing derivative of the common trace to vanish. -/
theorem o2J2_bracket_iff_endpoint_compatibility
    {D De : Set (ℝ × ℝ)} {Ω r φ Ωe re φe : ℝ × ℝ → ℝ} {Λ c ε w : ℝ}
    {p : ℝ × ℝ} (hSol : IsDoubleNullSolution 2 Λ D Ω r φ)
    (hSole : IsDoubleNullSolution 2 Λ De Ωe re φe)
    (hp : p ∈ D) (hpe : p ∈ De)
    (hr : partialV D r p ≠ 0) (hre : partialV De re p ≠ 0)
    (hw : p.2 < w)
    (hseg : MapsTo (fun v => (p.1, v)) (Icc p.2 w) (D ∩ De)) :
    let ℓ := fun q => Real.log (Model2.renormLapse D Ω r q)
    let ℓe := fun q => Real.log (Model2.renormLapse De Ωe re q)
    let B := partialV D ℓ p - c ^ 2 / |p.2|
    let Be := partialV De ℓe p - ((1 - ε) * c) ^ 2 / |p.2|
    let δℓ := fun q => ℓe q - (ε * (2 - ε) * Real.log 2 + (1 - ε) ^ 2 * ℓ q)
    (Be - B = partialV De δℓ p - ε * (2 - ε) * B) ↔
      DifferentiableWithinAt ℝ δℓ De p ∨
        partialV De ℓe p - (1 - ε) ^ 2 * partialV D ℓ p = 0 := by
  intro ℓ ℓe B Be δℓ
  by_cases hdiff : DifferentiableWithinAt ℝ δℓ De p
  · have hEq := logDifference_partialV_of_segment (ε := ε)
      (o2RiL1_logLapse_differentiable hSol hp hr) (o2RiL1_logLapse_differentiable hSole hpe hre)
      hw hseg (fun _ hv => (hseg hv).2) hdiff
    exact iff_of_true (o2J2_bracket c ε p.2 _ _ _ hEq) (Or.inl hdiff)
  · have hZero : partialV De δℓ p = 0 := by
      simp [partialV, fderivWithin_zero_of_not_differentiableWithinAt hdiff]
    rw [hZero, or_iff_right hdiff]
    dsimp only [Be, B]
    constructor <;> intro h <;> linear_combination h

/-- If the perturbed domain approaches an endpoint from outside the closure of
the background domain, the totalized background lapse is zero on those points.
When its logarithm at the endpoint is nonzero, the log difference is discontinuous
within the perturbed domain and its printed partial derivative is zero. -/
theorem o2J2_partialV_zero_of_frequently_outside
    {D De : Set (ℝ × ℝ)} {Ω r Ωe re φe : ℝ × ℝ → ℝ} {Λ ε : ℝ} {p : ℝ × ℝ}
    (hSole : IsDoubleNullSolution 2 Λ De Ωe re φe) (hpe : p ∈ De)
    (hre : partialV De re p ≠ 0) (hε : ε ≠ 1)
    (hOutside : ∃ᶠ q in 𝓝[De] p, q ∉ closure D)
    (hLog : Real.log (Model2.renormLapse D Ω r p) ≠ 0) :
    partialV De (fun q => Real.log (Model2.renormLapse De Ωe re q) -
      (ε * (2 - ε) * Real.log 2 + (1 - ε) ^ 2 * Real.log (Model2.renormLapse D Ω r q))) p = 0 := by
  let ℓ := fun q => Real.log (Model2.renormLapse D Ω r q)
  let ℓe := fun q => Real.log (Model2.renormLapse De Ωe re q)
  let k := (1 - ε) ^ 2
  let A := ε * (2 - ε) * Real.log 2
  let δℓ := fun q => ℓe q - (A + k * ℓ q)
  change partialV De δℓ p = 0
  have hNonzero : k ≠ 0 := pow_ne_zero _ (sub_ne_zero.mpr hε.symm)
  have hPert := (o2RiL1_logLapse_differentiable hSole hpe hre).continuousWithinAt
  have hδ : ¬ DifferentiableWithinAt ℝ δℓ De p := by
    intro hdiff
    have hCont : ContinuousWithinAt (fun q => (ℓe q - δℓ q - A) / k) De p :=
      ((hPert.sub hdiff.continuousWithinAt).sub continuousWithinAt_const).div_const k
    have hEq : (fun q => (ℓe q - δℓ q - A) / k) = ℓ := by
      funext q
      apply (div_eq_iff hNonzero).mpr
      dsimp only [δℓ]
      ring
    rw [hEq] at hCont
    have hZero : ∃ᶠ q in 𝓝[De] p, ℓ q = 0 := hOutside.mono fun q hq => by
      simp [ℓ, Model2.renormLapse, partialV, fderivWithin_zero_of_notMem_closure hq]
    exact hZero ((hCont.tendsto.eventually (compl_singleton_mem_nhds hLog)).mono
      fun _ hq => hq)
  simp [partialV, fderivWithin_zero_of_not_differentiableWithinAt hδ]

/-- At an initial matching point with nonzero background log lapse, the frozen
bracket holds exactly when the perturbed domain locally stays on the background
side or the outgoing derivative of the common trace vanishes. -/
theorem o2J2_initial_bracket_iff_local_or_zero
    {De : Set (ℝ × ℝ)} {Ω r φ Ωe re φe : ℝ × ℝ → ℝ} {Λ c ε uIn v w : ℝ}
    (hSol : IsDoubleNullSolution 2 Λ (b0D uIn) Ω r φ)
    (hSole : IsDoubleNullSolution 2 Λ De Ωe re φe)
    (huv : uIn < v) (hv : v < 0) (hpe : (uIn, v) ∈ De)
    (hr : partialV (b0D uIn) r (uIn, v) ≠ 0) (hre : partialV De re (uIn, v) ≠ 0)
    (hε : ε ≠ 1) (hw : v < w)
    (hseg : MapsTo (fun t => (uIn, t)) (Icc v w) (b0D uIn ∩ De)) :
    let D := b0D uIn
    let p : ℝ × ℝ := (uIn, v)
    let ℓ := fun q => Real.log (Model2.renormLapse D Ω r q)
    let ℓe := fun q => Real.log (Model2.renormLapse De Ωe re q)
    let B := partialV D ℓ p - c ^ 2 / |v|
    let Be := partialV De ℓe p - ((1 - ε) * c) ^ 2 / |v|
    let δℓ := fun q => ℓe q - (ε * (2 - ε) * Real.log 2 + (1 - ε) ^ 2 * ℓ q)
    ℓ p ≠ 0 →
    ((Be - B = partialV De δℓ p - ε * (2 - ε) * B) ↔
      D ∈ 𝓝[De] p ∨ partialV De ℓe p - (1 - ε) ^ 2 * partialV D ℓ p = 0) := by
  intro D p ℓ ℓe B Be δℓ hLog
  by_cases hLocal : D ∈ 𝓝[De] p
  · have hp : p ∈ D := ⟨le_rfl, huv.le, hv⟩
    have hBracket := o2J2_bracket_on_common_segment (c := c) (ε := ε)
      hSol hSole hp hpe hr hre hw hseg
    change Be - B = partialV (D ∩ De) δℓ p - ε * (2 - ε) * B at hBracket
    rw [o2J2_partialV_inter_eq_of_mem_nhdsWithin δℓ hLocal] at hBracket
    exact iff_of_true hBracket (Or.inl hLocal)
  · have hZero : partialV De δℓ p = 0 :=
      o2J2_partialV_zero_of_frequently_outside hSole hpe hre hε
        (o2J2_initial_frequently_outside huv hv hLocal) hLog
    rw [hZero, or_iff_right hLocal]
    dsimp only [Be, B]
    constructor <;> intro h <;> linear_combination h

/-- The frozen partial derivative on a larger domain can vanish at an initial
edge even when the derivative within the one-sided solution domain is nonzero. -/
theorem o2J2_endpoint_derivative_example :
    let p : ℝ × ℝ := (0, 0)
    let D : Set (ℝ × ℝ) := Ici (0 : ℝ) ×ˢ univ
    let f := fun q : ℝ × ℝ => if 0 ≤ q.1 then q.2 else 1
    DifferentiableWithinAt ℝ f D p ∧ partialV D f p = 1 ∧ partialV univ f p = 0 := by
  intro p D f
  have hD : UniqueDiffWithinAt ℝ D p :=
    ((uniqueDiffOn_Ici 0).prod (uniqueDiffOn_univ (𝕜 := ℝ))) p ⟨le_rfl, mem_univ _⟩
  have hfd : HasFDerivWithinAt f (ContinuousLinearMap.snd ℝ ℝ ℝ) D p := by
    apply (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.hasFDerivWithinAt.congr
    · intro q hq
      exact ite_eq_left hq.1
    · simp [f, p]
  have hnot : ¬ DifferentiableWithinAt ℝ f univ p := by
    rw [differentiableWithinAt_univ]
    intro hd
    have hline : ContinuousAt (fun x : ℝ => (x, (0 : ℝ))) 0 := by fun_prop
    have hzero : Tendsto (fun x : ℝ => f (x, 0)) (𝓝[<] (0 : ℝ)) (𝓝 0) := by
      have hline' : Tendsto (fun x : ℝ => (x, (0 : ℝ))) (𝓝[<] (0 : ℝ)) (𝓝 p) :=
        hline.continuousWithinAt
      have hcont : Tendsto f (𝓝 p) (𝓝 (f p)) := hd.continuousAt
      simpa [Function.comp_def, f, p] using hcont.comp hline'
    have hone : Tendsto (fun x : ℝ => f (x, 0)) (𝓝[<] (0 : ℝ)) (𝓝 1) := by
      apply tendsto_const_nhds.congr'
      filter_upwards [self_mem_nhdsWithin (s := Iio (0 : ℝ))] with x hx
      exact (ite_eq_right (not_le.mpr (show x < 0 from hx))).symm
    have hEq := tendsto_nhds_unique hzero hone
    norm_num at hEq
  refine ⟨hfd.differentiableWithinAt, ?_, ?_⟩
  · rw [partialV, hfd.fderivWithin hD]
    rfl
  · rw [partialV, fderivWithin_zero_of_not_differentiableWithinAt hnot]
    rfl

end CriticalCollapse.Cond
