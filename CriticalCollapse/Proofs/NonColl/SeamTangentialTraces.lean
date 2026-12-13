module

public import CriticalCollapse.Proofs.NonColl.FullWidth
public import CriticalCollapse.Proofs.RiEps.ScalarPureThird
public import CriticalCollapse.Proofs.RiEps.LapsePureThird
public import Mathlib.Analysis.Calculus.UniformLimitsDeriv
public import Mathlib.Topology.MetricSpace.Lipschitz

@[expose] public section

namespace CriticalCollapse.NonColl

open Set Filter
open scoped Topology NNReal

/-- Graph node SEAM-C3-S1 (RR64B-CLOSE §2.4, pure tangential traces).
A bound on the normal derivative of a tangential jet gives a trace with
uniform convergence on the tangential slices. Differentiating the common
lower-order boundary trace determines this limit. -/
theorem seamC3S1_tangentialTraceOfNormalBound
    {I J : Set ℝ} {v₀ : ℝ} {K : ℝ≥0}
    {F G N : ℝ × ℝ → ℝ} (hI : IsOpen I) (hJ : Convex ℝ J)
    (hv₀ : v₀ ∈ closure J)
    (hG : ∀ v ∈ J, ContinuousOn (fun u => G (u,v)) I)
    (hF : ∀ u ∈ I, Tendsto (fun v => F (u,v)) (𝓝[J] v₀) (𝓝 (F (u,v₀))))
    (hU : ∀ u ∈ I, ∀ v ∈ J, HasDerivAt (fun x => F (x,v)) (G (u,v)) u)
    (hV : ∀ u ∈ I, ∀ v ∈ J, HasDerivWithinAt (fun y => G (u,y)) (N (u,v)) J v)
    (hBound : ∀ u ∈ I, ∀ v ∈ J, ‖N (u,v)‖₊ ≤ K) :
    ∀ u ∈ I, HasDerivAt (fun x => F (x,v₀)) (deriv (fun x => F (x,v₀)) u) u ∧
      Tendsto G (𝓝[I ×ˢ J] (u,v₀)) (𝓝 (deriv (fun x => F (x,v₀)) u)) := by
  have : NeBot (𝓝[J] v₀) := mem_closure_iff_nhdsWithin_neBot.mp hv₀
  have hext (u) (hu : u ∈ I) : ∃ g : ℝ → ℝ, LipschitzWith K g ∧
      EqOn (fun v => G (u,v)) g J :=
    (hJ.lipschitzOnWith_of_nnnorm_hasDerivWithin_le (hV u hu) (hBound u hu)).extend_real
  classical
  let g : ℝ → ℝ → ℝ := fun u => if hu : u ∈ I then (hext u hu).choose else 0
  let L : ℝ → ℝ := fun u => g u v₀
  have hg (u) (hu : u ∈ I) : LipschitzWith K (g u) ∧ EqOn (fun v => G (u,v)) (g u) J := by
    simpa only [g, dite_eq_left hu] using (hext u hu).choose_spec
  have hUniform : TendstoUniformlyOn (fun v u => G (u,v)) L (𝓝[J] v₀) I := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    have hDen : 0 < (K : ℝ) + 1 := by positivity
    have hb : Metric.ball v₀ (ε / ((K : ℝ) + 1)) ∈ 𝓝[J] v₀ :=
      nhdsWithin_le_nhds (Metric.ball_mem_nhds v₀ (div_pos hε hDen))
    filter_upwards [self_mem_nhdsWithin (a := v₀) (s := J), hb] with v hv hb u hu
    have hd : dist v v₀ < ε / ((K : ℝ) + 1) := hb
    have hle := ((hg u hu).1.dist_le_mul v₀ v)
    rw [dist_comm v₀ v, ← (hg u hu).2 hv] at hle
    change dist (g u v₀) (G (u,v)) < ε
    refine hle.trans_lt ?_
    have hmul := (lt_div_iff₀ hDen).mp hd
    nlinarith only [hmul, dist_nonneg (x := v) (y := v₀)]
  have hside : ∀ᶠ v in 𝓝[J] v₀, v ∈ J := self_mem_nhdsWithin
  have hL : ContinuousOn L I :=
    hUniform.continuousOn (hside.frequently.mono fun v hv => hG v hv)
  intro u hu
  let linearize : ℝ →L[ℝ] (ℝ →L[ℝ] ℝ) :=
    ContinuousLinearMap.smulRightL ℝ ℝ ℝ (ContinuousLinearMap.id ℝ ℝ)
  have hLinear (a : ℝ) : linearize a = ContinuousLinearMap.toSpanSingleton ℝ a := by
    ext
    simp [linearize, ContinuousLinearMap.smulRightL_apply_apply, ContinuousLinearMap.toSpanSingleton_apply]
  have hUniLinear := linearize.uniformContinuous.comp_tendstoUniformlyOn hUniform
  have hMem : I ∈ 𝓝 u := hI.mem_nhds hu
  have hdL : HasFDerivAt (fun x => F (x,v₀)) (linearize (L u)) u := by
    apply hasFDerivAt_of_tendstoUniformlyOnFilter (f := fun v u => F (u,v))
      (hUniLinear.tendstoUniformlyOnFilter.mono_right (le_principal_iff.mpr hMem))
    · exact eventually_of_mem (prod_mem_prod self_mem_nhdsWithin hMem) fun p hp => by
        simpa only [Function.comp_apply, hLinear] using (hU p.2 hp.2 p.1 hp.1).hasFDerivAt
    · exact eventually_of_mem hMem hF
  have hd : HasDerivAt (fun x => F (x,v₀)) (L u) u := by
    simpa [linearize, ContinuousLinearMap.smulRightL_apply_apply] using hdL.hasDerivAt
  have hfst : Tendsto Prod.fst (𝓝[I ×ˢ J] (u,v₀)) (𝓝[I] u) := by
    rw [nhdsWithin_prod_eq]
    exact tendsto_fst
  have hsnd : Tendsto Prod.snd (𝓝[I ×ˢ J] (u,v₀)) (𝓝[J] v₀) := by
    rw [nhdsWithin_prod_eq]
    exact tendsto_snd
  have hJoint : TendstoUniformlyOn (fun (p : ℝ × ℝ) x => G (x,p.2)) L
      (𝓝[I ×ˢ J] (u,v₀)) I :=
    Metric.tendstoUniformlyOn_iff.mpr fun ε hε => hsnd.eventually
      (Metric.tendstoUniformlyOn_iff.mp hUniform ε hε)
  have ht : Tendsto G (𝓝[I ×ˢ J] (u,v₀)) (𝓝 (L u)) :=
    hJoint.tendsto_comp (hL u hu) hfst
  rw [hd.deriv]
  exact ⟨hd, ht⟩

/-- Graph node SEAM-C3-S1 (RR64B-CLOSE §2.4, third pure incoming jet).
Apply the slice argument to the actual within-domain second derivative.
The normal derivative of the third jet comes from Schwarz–Peano and
the twice differentiable mixed wave source. Both sides therefore
have the same limit whenever their normal derivatives are bounded. -/
theorem seamC3S1_thirdTangentialTrace
    {D : Set (ℝ × ℝ)} {f : ℝ × ℝ → ℝ} {A B : Set ℝ} {v₀ : ℝ} {K : ℝ≥0}
    (hA : IsOpen A) (hB : IsOpen B) (hBc : Convex ℝ B) (hv₀ : v₀ ∈ closure B)
    (hsub : A ×ˢ B ⊆ D) (hline : MapsTo (fun u => (u,v₀)) A D)
    (hD : UniqueDiffOn ℝ D) (hf : ContDiffOn ℝ 2 f D)
    (hSide : ContDiffOn ℝ 3 f (A ×ˢ B))
    (hSource : ∀ q ∈ A ×ˢ B,
      ContDiffWithinAt ℝ 2 (partialU (A ×ˢ B) (partialV (A ×ˢ B) f)) (A ×ˢ B) q)
    (hBound : ∀ q ∈ A ×ˢ B,
      ‖partialU (A ×ˢ B) (partialU (A ×ˢ B)
        (partialU (A ×ˢ B) (partialV (A ×ˢ B) f))) q‖₊ ≤ K) :
    ∀ u ∈ A,
      Tendsto (partialU (A ×ˢ B) (partialU (A ×ˢ B) (partialU (A ×ˢ B) f)))
        (𝓝[A ×ˢ B] (u,v₀))
        (𝓝 (deriv (fun x => partialU D (partialU D f) (x,v₀)) u)) := by
  let S := A ×ˢ B
  let F := partialU D (partialU D f)
  let Fside := partialU S (partialU S f)
  let G := partialU S Fside
  let N := partialU S (partialU S (partialU S (partialV S f)))
  have hS : IsOpen S := hA.prod hB
  have hSD : UniqueDiffOn ℝ S := hS.uniqueDiffOn
  have hF : ContinuousOn F D :=
    (DoubleNull.contDiffOn_partialU (n := 0)
      (DoubleNull.contDiffOn_partialU (n := 1) hf hD) hD).continuousOn
  have hFs : ContDiffOn ℝ 1 Fside S :=
    DoubleNull.contDiffOn_partialU (n := 1) (DoubleNull.contDiffOn_partialU (n := 2) hSide hSD) hSD
  have hG : ContinuousOn G S := (DoubleNull.contDiffOn_partialU (n := 0) hFs hSD).continuousOn
  have hEq : EqOn Fside F S := by
    have h := mainNoncollapsing_mixedJetRestrict hsub hSD hD 2 0 (f := f) (by simpa using hf)
    simpa only [Function.iterate_zero_apply, Function.iterate_succ_apply', Function.iterate_zero, id_eq] using h
  have hV (u : ℝ) (hu : u ∈ A) (v : ℝ) (hv : v ∈ B) :
      HasDerivWithinAt (fun y => G (u,y)) (N (u,v)) B v := by
    have hp : (u,v) ∈ interior S := by rw [hS.interior_eq]; exact ⟨hu,hv⟩
    apply HasDerivAt.hasDerivWithinAt
    exact RiEps.thirdU_slice_of_mixed_regular hSD
      (by rw [hS.interior_eq]; exact subset_closure) hSide
      (by rwa [hS.interior_eq]) hp
  intro u hu
  apply (seamC3S1_tangentialTraceOfNormalBound (F := F) (G := G) (N := N)
    hA hBc hv₀ ?_ ?_ ?_ hV (fun x hx v hv => hBound (x,v) ⟨hx,hv⟩) u hu).2
  · intro v hv
    exact hG.comp (continuous_id.prodMk continuous_const).continuousOn (fun x hx => ⟨hx,hv⟩)
  · intro x hx
    have ht : Tendsto (fun v : ℝ => (x,v)) (𝓝[B] v₀) (𝓝[D] (x,v₀)) :=
      tendsto_nhdsWithin_iff.mpr ⟨
        (continuous_const.prodMk continuous_id).continuousAt.tendsto.mono_left nhdsWithin_le_nhds,
        eventually_nhdsWithin_of_forall (fun v hv => hsub ⟨hx,hv⟩)⟩
    exact (hF (x,v₀) (hline hx)).tendsto.comp ht
  · intro x hx v hv
    have hp : (x,v) ∈ interior S := by rw [hS.interior_eq]; exact ⟨hx,hv⟩
    have hd := RiEps.interior_partialU_slice (hFs.differentiableOn (by norm_num) (x,v) ⟨hx,hv⟩) hp
    apply hd.congr_of_eventuallyEq
    filter_upwards [hA.mem_nhds hx] with y hy
    exact (hEq ⟨hy,hv⟩).symm

/-- Graph node SEAM-C3-S1 (RR64B-CLOSE §2.4, scalar tangential trace).
The weighted third incoming scalar jet obeys the commuted wave equation.
Bounds on the lower-jet forcing and a regular transverse slice control
the normal derivative needed for the tangential trace argument. -/
theorem seamC3S1_scalarTangentialTrace
    {D : Set (ℝ × ℝ)} {r φ : ℝ × ℝ → ℝ}
    {A B : Set ℝ} {v₀ v₁ r₀ M d : ℝ}
    (hA : IsOpen A) (hB : IsOpen B) (hBc : Convex ℝ B) (hv₀ : v₀ ∈ closure B)
    (hv₁ : v₁ ∈ B) (hd : 0 ≤ d) (hWidth : ∀ v ∈ B, |v - v₁| ≤ d)
    (hsub : A ×ˢ B ⊆ D) (hline : MapsTo (fun u => (u,v₀)) A D)
    (hD : UniqueDiffOn ℝ D) (hf : ContDiffOn ℝ 2 φ D)
    (hr : ContDiffOn ℝ 3 r (A ×ˢ B)) (hSide : ContDiffOn ℝ 3 φ (A ×ˢ B))
    (hr₀ : 0 < r₀) (hrmin : ∀ q ∈ A ×ˢ B, r₀ ≤ r q) (hM : 0 ≤ M)
    (hWave : let U := partialU (A ×ˢ B); let V := partialV (A ×ˢ B)
      ∀ q ∈ A ×ˢ B, 2 * r q * U (V φ) q + U r q * V φ q + V r q * U φ q = 0)
    (hLower : let U := partialU (A ×ˢ B); let V := partialV (A ×ˢ B)
      ∀ q ∈ A ×ˢ B, |V r q| ≤ M ∧
        |-4 * U (U r) q * U (V φ) q - 5 * U r q * U (U (V φ)) q -
          U (U (U r)) q * V φ q - U (U (V r)) q * U φ q -
            2 * U (V r) q * U (U φ) q| ≤ M)
    (hSeed : ∀ u ∈ A, |Real.sqrt (r (u,v₁)) *
      partialU (A ×ˢ B) (partialU (A ×ˢ B) (partialU (A ×ˢ B) φ)) (u,v₁)| ≤ M) :
    ∀ u ∈ A,
      Tendsto (partialU (A ×ˢ B) (partialU (A ×ˢ B) (partialU (A ×ˢ B) φ)))
        (𝓝[A ×ˢ B] (u,v₀))
        (𝓝 (deriv (fun x => partialU D (partialU D φ) (x,v₀)) u)) := by
  let S := A ×ˢ B
  let U := partialU S
  let V := partialV S
  let P := U (U (U φ))
  let N := U (U (U (V φ)))
  let F := fun q => -4 * U (U r) q * U (V φ) q - 5 * U r q * U (U (V φ)) q -
    U (U (U r)) q * V φ q - U (U (V r)) q * U φ q - 2 * U (V r) q * U (U φ) q
  let g := fun q => Real.sqrt (r q) * P q
  let C := M / (2 * Real.sqrt r₀)
  let Pmax := (M + C * d) / Real.sqrt r₀
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hPmax : 0 ≤ Pmax := by dsimp [Pmax]; positivity
  have hS : IsOpen S := hA.prod hB
  have hSD : UniqueDiffOn ℝ S := hS.uniqueDiffOn
  have hcl : S ⊆ closure (interior S) := by rw [hS.interior_eq]; exact subset_closure
  have hpos (q) (hq : q ∈ S) : 0 < r q := hr₀.trans_le (hrmin q hq)
  have hEq (q) (hq : q ∈ S) : 2 * r q * N q + V r q * P q = F q :=
    RiEps.scalarWave_thirdU_equation hSD hcl hr hSide hWave hq (hpos q hq).ne'
  have hSlope (u : ℝ) (hu : u ∈ A) (v : ℝ) (hv : v ∈ B) :
      HasDerivWithinAt (fun y => g (u,y)) (F (u,v) / (2 * Real.sqrt (r (u,v)))) B v := by
    have hq : (u,v) ∈ S := ⟨hu,hv⟩
    have hInt : (u,v) ∈ interior S := by rwa [hS.interior_eq]
    have hP := RiEps.scalarWave_thirdU_slice hSD hcl hr hSide hWave
      (fun q hq => (hpos q (interior_subset hq)).ne') hInt
    have hR := RiEps.interior_partialV_slice (hr.differentiableOn (by norm_num) (u,v) hq) hInt
    have hProd := (hR.sqrt (hpos (u,v) hq).ne').mul hP
    have hh : V r (u,v) / (2 * Real.sqrt (r (u,v))) * P (u,v) +
        Real.sqrt (r (u,v)) * N (u,v) = F (u,v) / (2 * Real.sqrt (r (u,v))) := by
      field_simp [(Real.sqrt_pos.mpr (hpos (u,v) hq)).ne']
      rw [Real.sq_sqrt (hpos (u,v) hq).le]
      linarith only [hEq (u,v) hq]
    exact (hh ▸ hProd).hasDerivWithinAt
  have hPbound (q : ℝ × ℝ) (hq : q ∈ S) : |P q| ≤ Pmax := by
    have hslope (v : ℝ) (hv : v ∈ B) : ‖F (q.1,v) / (2 * Real.sqrt (r (q.1,v)))‖ ≤ C := by
      have hmem : (q.1,v) ∈ S := ⟨hq.1,hv⟩
      have hden : 0 < 2 * Real.sqrt (r (q.1,v)) :=
        mul_pos (by norm_num) (Real.sqrt_pos.mpr (hpos (q.1,v) hmem))
      rw [Real.norm_eq_abs, abs_div, abs_of_pos hden]
      exact (div_le_div_of_nonneg_right (hLower (q.1,v) hmem).2 hden.le).trans
        (div_le_div_of_nonneg_left hM (by positivity)
          (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (hrmin (q.1,v) hmem)) (by norm_num)))
    have hdif := hBc.norm_image_sub_le_of_norm_hasDerivWithin_le
      (hSlope q.1 hq.1) hslope hv₁ hq.2
    rw [Real.norm_eq_abs, Real.norm_eq_abs] at hdif
    have hg : |g q| ≤ M + C * d := by
      calc
        |g q| ≤ |g q - g (q.1,v₁)| + |g (q.1,v₁)| := by
          simpa only [sub_add_cancel] using abs_add_le (g q - g (q.1,v₁)) (g (q.1,v₁))
        _ ≤ M + C * d := by
          linarith [hdif, mul_le_mul_of_nonneg_left (hWidth q.2 hq.2) hC, hSeed q.1 hq.1]
    change |P q| ≤ (M + C * d) / Real.sqrt r₀
    apply (le_div_iff₀ (Real.sqrt_pos.mpr hr₀)).mpr
    calc
      |P q| * Real.sqrt r₀ ≤ |P q| * Real.sqrt (r q) := by gcongr; exact hrmin q hq
      _ = |g q| := by dsimp only [g]; rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _), mul_comm]
      _ ≤ M + C * d := hg
  let K : ℝ≥0 := ⟨(M + M * Pmax) / (2 * r₀), by positivity⟩
  apply seamC3S1_thirdTangentialTrace hA hB hBc hv₀ hsub hline hD hf hSide
    (fun q hq => RiEps.scalarMixed_contDiffWithinAt hSD hr hSide hWave hq (hpos q hq).ne')
    (K := K)
  intro q hq
  change ‖N q‖₊ ≤ K
  rw [← NNReal.coe_le_coe, coe_nnnorm, Real.norm_eq_abs]
  change |N q| ≤ (M + M * Pmax) / (2 * r₀)
  have hpos₂ : 0 < 2 * r q := by linarith [hpos q hq]
  have hn : N q = (F q - V r q * P q) / (2 * r q) := by
    exact (eq_div_iff hpos₂.ne').mpr (by linarith only [hEq q hq])
  rw [hn, abs_div, abs_of_pos hpos₂]
  have hnum : |F q - V r q * P q| ≤ M + M * Pmax := by
    calc
      |F q - V r q * P q| ≤ |F q| + |V r q * P q| := abs_sub _ _
      _ ≤ M + M * Pmax := by
        rw [abs_mul]
        exact add_le_add (hLower q hq).2
          (mul_le_mul (hLower q hq).1 (hPbound q hq) (abs_nonneg _) hM)
  exact (div_le_div_of_nonneg_right hnum hpos₂.le).trans
    (div_le_div_of_nonneg_left (by positivity) (by positivity)
      (mul_le_mul_of_nonneg_left (hrmin q hq) (by norm_num)))

/-- Graph node SEAM-C3-S1 (RR64B-CLOSE §2.4, lapse tangential trace).
Once the pure incoming third scalar jet is locally bounded, the
commuted lapse equation bounds the outgoing derivative of the pure
incoming third lapse jet using just that jet and lower-order fields. -/
theorem seamC3S1_lapseTangentialTrace
    {D : Set (ℝ × ℝ)} {Ω r φ : ℝ × ℝ → ℝ} {Λ : ℝ}
    {A B : Set ℝ} {v₀ M : ℝ}
    (hA : IsOpen A) (hB : IsOpen B) (hBc : Convex ℝ B) (hv₀ : v₀ ∈ closure B)
    (hsub : A ×ˢ B ⊆ D) (hline : MapsTo (fun u => (u,v₀)) A D)
    (hD : UniqueDiffOn ℝ D) (hΩ : ContDiffOn ℝ 2 Ω D) (hΩpos : ∀ q ∈ D, 0 < Ω q)
    (hsol : IsDoubleNullSolution 3 Λ (A ×ˢ B) Ω r φ) (hM : 0 ≤ M)
    (hJets : let U := partialU (A ×ˢ B); let V := partialV (A ×ˢ B)
      ∀ q ∈ A ×ˢ B,
        |U (U (U φ)) q| ≤ M ∧ |V φ q| ≤ M ∧ |U (U φ) q| ≤ M ∧
        |U (V φ) q| ≤ M ∧ |U φ q| ≤ M ∧ |U (U (V φ)) q| ≤ M ∧ |U (U Ω) q| ≤ M) :
    let L := fun q => Real.log (Ω q)
    ∀ u ∈ A,
      Tendsto (partialU (A ×ˢ B) (partialU (A ×ˢ B) (partialU (A ×ˢ B) L)))
        (𝓝[A ×ˢ B] (u,v₀))
        (𝓝 (deriv (fun x => partialU D (partialU D L) (x,v₀)) u)) := by
  intro L
  let S := A ×ˢ B
  let U := partialU S
  let V := partialV S
  let K : ℝ≥0 := ⟨4 * M ^ 2 + |Λ / 2| * M, by positivity⟩
  have hL : ContDiffOn ℝ 2 L D := hΩ.log (fun q hq => (hΩpos q hq).ne')
  have hSide : ContDiffOn ℝ 3 L S :=
    hsol.2.2.1.log (fun q hq => (hΩpos q (hsub hq)).ne')
  apply seamC3S1_thirdTangentialTrace hA hB hBc hv₀ hsub hline hD hL hSide
    (fun q hq => RiEps.lapseMixed_contDiffOn hsol q hq) (K := K)
  intro q hq
  rw [← NNReal.coe_le_coe, coe_nnnorm, Real.norm_eq_abs, RiEps.lapse_thirdU_equation hsol hq]
  change |-U (U (U φ)) q * V φ q - 2 * U (U φ) q * U (V φ) q -
    U φ q * U (U (V φ)) q + (Λ / 2) * U (U Ω) q| ≤ 4 * M ^ 2 + |Λ / 2| * M
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇⟩ := hJets q hq
  have hm {a b : ℝ} (ha : |a| ≤ M) (hb : |b| ≤ M) : |a * b| ≤ M * M := by
    rw [abs_mul]
    exact mul_le_mul ha hb (abs_nonneg _) hM
  have ha : |-U (U (U φ)) q * V φ q| ≤ M * M := by
    rw [neg_mul, abs_neg]
    exact hm h₁ h₂
  have hb : |2 * U (U φ) q * U (V φ) q| ≤ 2 * (M * M) := by
    rw [mul_assoc, abs_mul (2 : ℝ), abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    exact mul_le_mul_of_nonneg_left (hm h₃ h₄) (by norm_num)
  have hc := hm h₅ h₆
  have he : |(Λ / 2) * U (U Ω) q| ≤ |Λ / 2| * M := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left h₇ (abs_nonneg _)
  exact (abs_add_le _ _).trans (by
    linarith only [ha, hb, hc, he,
      abs_sub (-U (U (U φ)) q * V φ q - 2 * U (U φ) q * U (V φ) q) (U φ q * U (U (V φ)) q),
      abs_sub (-U (U (U φ)) q * V φ q) (2 * U (U φ) q * U (V φ) q)])

end CriticalCollapse.NonColl
