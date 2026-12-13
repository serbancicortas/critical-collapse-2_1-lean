module

public import CriticalCollapse.Proofs.NonColl.FullWidth
public import CriticalCollapse.Proofs.NonColl.SeamInitialForcing
public import CriticalCollapse.Proofs.NonColl.SeamRadiusRecursion
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.Topology.TietzeExtension

@[expose] public section

namespace CriticalCollapse.NonColl

open Set Filter
open scoped Topology Interval

private theorem lowerJetTrace {D S : Set (ℝ × ℝ)} {f : ℝ × ℝ → ℝ}
    {p : ℝ × ℝ} {i j : ℕ}
    (hD : UniqueDiffOn ℝ D) (hS : UniqueDiffOn ℝ S) (hSD : S ⊆ D) (hp : p ∈ D)
    (hf : ContDiffOn ℝ (i + j : ℕ) f D) :
    Tendsto ((partialU S)^[i] ((partialV S)^[j] f)) (𝓝[S] p)
      (𝓝 (((partialU D)^[i] ((partialV D)^[j] f)) p)) := by
  have hV := Calc.contDiffOn_iterate_partialV hD j i hf
  have hUV := GGGou2.contDiffOn_iterate_partialU hD i 0 (by simpa using hV)
  apply ((hUV.continuousOn p hp).mono hSD).congr'
  filter_upwards [self_mem_nhdsWithin (a := p) (s := S)] with q hq
  exact (mainNoncollapsing_mixedJetRestrict hSD hS hD i j hf hq).symm

/-- Graph node SEAM-C3-S1 (RR64B-CLOSE §2.4, third scalar transport).
On any classical side of the common C² solution, the integrand in the
third scalar representation has the same joint trace. All lower-order
jets in this trace are supplied by the common solution. -/
theorem seamC3S1_thirdScalarForcingOfCommonSolution
    {Λ : ℝ} {D S : Set (ℝ × ℝ)} {Ω r φ : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (hcommon : IsDoubleNullSolution 2 Λ D Ω r φ)
    (hside : IsDoubleNullSolution 3 Λ S Ω r φ)
    (hSD : S ⊆ D) (hp : p ∈ D)
    (hScl : S ⊆ closure (interior S))
    (hpos : ∀ q ∈ D, 0 < r q) :
    let U := partialU S
    let V := partialV S
    let M := U (V φ)
    let H := U (V r)
    let U₀ := partialU D
    let V₀ := partialV D
    let L := fun q => Real.log (Ω q)
    let R := r p
    let O := Ω p
    let A := U₀ r p
    let B := V₀ r p
    let P := U₀ φ p
    let Q := V₀ φ p
    let W := V₀ L p
    let Q₂ := V₀ (V₀ φ) p
    let W₂ := V₀ (V₀ L) p
    let Ms := -(A * Q + B * P) / (2 * R)
    let Hs := Λ / 2 * (O * R)
    let R₂ := W * B - R * Q ^ 2
    let R₃ := W₂ * B + W * R₂ - B * Q ^ 2 - 2 * R * Q * Q₂
    let M₁ := (-A * Q₂ - 3 * B * Ms - Hs * Q - R₂ * P) / (2 * R)
    let H₁ := Λ / 2 * (O * W * R + O * B)
    Tendsto (V M) (𝓝[S] p) (𝓝 M₁) ∧
      Tendsto (V H) (𝓝[S] p) (𝓝 H₁) ∧
      Tendsto (V (V (V r))) (𝓝[S] p) (𝓝 R₃) ∧
      Tendsto (fun q => (-5 * V r q * V M q - 4 * V (V r) q * M q -
        2 * H q * V (V φ) q - V H q * V φ q - V (V (V r)) q * U φ q) /
          (2 * Real.sqrt (r q))) (𝓝[S] p)
        (𝓝 ((-5 * B * M₁ - 4 * R₂ * Ms - 2 * Hs * Q₂ - H₁ * Q - R₃ * P) /
          (2 * Real.sqrt R))) := by
  dsimp only
  obtain ⟨_, hD, hΩ, hr, hφ, hΩpos, _⟩ := hcommon
  have hL := hΩ.log (fun q hq => (hΩpos q hq).ne')
  have htrace {f : ℝ × ℝ → ℝ} (i j : ℕ) (hf : ContDiffOn ℝ (i + j : ℕ) f D) :=
    lowerJetTrace hD hside.2.1 hSD hp hf
  exact seamC3S1_thirdScalarForcingTrace hside (fun q hq => hpos q (hSD hq))
    hScl (hpos p hp)
    ((hr.continuousOn p hp).mono hSD) ((hΩ.continuousOn p hp).mono hSD)
    (by simpa using htrace 1 0 (hr.of_le (by norm_num)))
    (by simpa using htrace 0 1 (hr.of_le (by norm_num)))
    (by simpa using htrace 1 0 (hφ.of_le (by norm_num)))
    (by simpa using htrace 0 1 (hφ.of_le (by norm_num)))
    (by simpa using htrace 0 1 (hL.of_le (by norm_num)))
    (by simpa [Function.iterate_succ_apply'] using htrace 0 2 (by simpa using hφ))
    (by simpa [Function.iterate_succ_apply'] using htrace 0 2 (by simpa using hL))

/-- Graph node SEAM-C3-S1 (RR64B-CLOSE §2.4, third lapse transport).
Once the third scalar transport gives a common trace, the lapse forcing
has a joint trace determined by that trace and the common C² fields. -/
theorem seamC3S1_thirdLapseForcingOfCommonSolution
    {Λ : ℝ} {D S : Set (ℝ × ℝ)} {Ω r φ : ℝ × ℝ → ℝ} {p : ℝ × ℝ} {Q₃ : ℝ}
    (hcommon : IsDoubleNullSolution 2 Λ D Ω r φ)
    (hside : IsDoubleNullSolution 3 Λ S Ω r φ)
    (hSD : S ⊆ D) (hp : p ∈ D)
    (hScl : S ⊆ closure (interior S))
    (hpos : ∀ q ∈ D, 0 < r q)
    (hQ₃ : Tendsto (partialV S (partialV S (partialV S φ))) (𝓝[S] p) (𝓝 Q₃)) :
    let U := partialU S
    let V := partialV S
    let U₀ := partialU D
    let V₀ := partialV D
    let L := fun q => Real.log (Ω q)
    let A := U₀ r p
    let B := V₀ r p
    let P := U₀ φ p
    let Q := V₀ φ p
    let Q₂ := V₀ (V₀ φ) p
    let Ms := -(A * Q + B * P) / (2 * r p)
    let Hs := Λ / 2 * (Ω p * r p)
    let R₂ := V₀ L p * B - r p * Q ^ 2
    let M₁ := (-A * Q₂ - 3 * B * Ms - Hs * Q - R₂ * P) / (2 * r p)
    Tendsto (fun x => -(U φ x * V (V (V φ)) x + 2 * U (V φ) x * V (V φ) x +
      V (U (V φ)) x * V φ x) + Λ / 2 * V (V Ω) x) (𝓝[S] p)
      (𝓝 (-(P * Q₃ + 2 * Ms * Q₂ + M₁ * Q) + Λ / 2 * V₀ (V₀ Ω) p)) := by
  dsimp only
  have hD := hcommon.2.1
  have hφ := hcommon.2.2.2.2.1
  have htrace {f : ℝ × ℝ → ℝ} (i j : ℕ) (hf : ContDiffOn ℝ (i + j : ℕ) f D) :=
    lowerJetTrace hD hside.2.1 hSD hp hf
  have hM := htrace 1 1 (by simpa using hφ)
  have hwave : partialU D (partialV D φ) p =
      -(partialU D r p * partialV D φ p + partialV D r p * partialU D φ p) / (2 * r p) := by
    apply (eq_div_iff (mul_ne_zero two_ne_zero (hpos p hp).ne')).2
    linear_combination (hcommon.2.2.2.2.2.2 p hp).1
  simp only [Function.iterate_one, hwave] at hM
  have hM₁ := (seamC3S1_thirdScalarForcingOfCommonSolution hcommon hside hSD hp hScl hpos).1
  have hP := htrace 1 0 (hφ.of_le (by norm_num))
  have hQ := htrace 0 1 (hφ.of_le (by norm_num))
  have hQ₂ := htrace 0 2 (by simpa using hφ)
  have hΩ₂ := htrace 0 2 (by simpa using hcommon.2.2.1)
  simp only [Function.iterate_zero, Function.id_def,
    Function.iterate_succ_apply'] at hP hQ hQ₂ hΩ₂
  have htwo : Tendsto (fun _ : ℝ × ℝ => (2 : ℝ)) (𝓝[S] p) (𝓝 2) := tendsto_const_nhds
  exact (((hP.mul hQ₃).add ((htwo.mul hM).mul hQ₂)).add (hM₁.mul hQ)).neg.add
    (tendsto_const_nhds.mul hΩ₂)

/-- Graph node SEAM-C3-S1 (RR64B-CLOSE §2.4, final Ray v step).
The matching third scalar and log-lapse traces determine the common
fourth radius trace. The radius jets through order three and all other
inputs to Ray v are derivatives of the common C² solution. -/
theorem seamC3S1_fourthRadiusTraceOfCommonSolution
    {Λ : ℝ} {D S : Set (ℝ × ℝ)} {Ω r φ : ℝ × ℝ → ℝ} {p : ℝ × ℝ} {Q₃ W₃ : ℝ}
    (hcommon : IsDoubleNullSolution 2 Λ D Ω r φ)
    (hside : IsDoubleNullSolution 3 Λ S Ω r φ)
    (hSD : S ⊆ D) (hp : p ∈ D)
    (hQ₃ : Tendsto (partialV S (partialV S (partialV S φ))) (𝓝[S] p) (𝓝 Q₃))
    (hW₃ : Tendsto (partialV S (partialV S (partialV S (fun x => Real.log (Ω x)))))
      (𝓝[S] p) (𝓝 W₃)) :
    let V := partialV D
    let L := fun x => Real.log (Ω x)
    Tendsto (partialV S (partialV S (partialV S (partialV S r)))) (𝓝[S] p)
      (𝓝 (W₃ * V r p + 2 * V (V L) p * V (V r) p + V L p * V (V (V r)) p -
        V (V r) p * (V φ p) ^ 2 - 4 * V r p * V φ p * V (V φ) p -
        2 * r p * (V (V φ) p) ^ 2 - 2 * r p * V φ p * Q₃)) := by
  dsimp only
  have hD := hcommon.2.1
  have hr := hcommon.2.2.2.1
  have hφ := hcommon.2.2.2.2.1
  have hL := hcommon.2.2.1.log (fun q hq => (hcommon.2.2.2.2.2.1 q hq).ne')
  have htrace {f : ℝ × ℝ → ℝ} (j : ℕ) (hf : ContDiffOn ℝ (0 + j : ℕ) f D) :=
    lowerJetTrace hD hside.2.1 hSD hp hf
  have hR := (hr.continuousOn p hp).mono hSD
  have hB := htrace 1 (hr.of_le (by norm_num))
  have hB₂ := htrace 2 (hr.of_le (by norm_num))
  have hB₃ := htrace 3 (by simpa using hr)
  have hQ := htrace 1 (hφ.of_le (by norm_num))
  have hQ₂ := htrace 2 (by simpa using hφ)
  have hW := htrace 1 (hL.of_le (by norm_num))
  have hW₂ := htrace 2 (by simpa using hL)
  simp only [Function.iterate_zero, Function.id_def,
    Function.iterate_succ_apply'] at hB hB₂ hB₃ hQ hQ₂ hW hW₂
  have hconst (c : ℝ) : Tendsto (fun _ : ℝ × ℝ => c) (𝓝[S] p) (𝓝 c) := tendsto_const_nhds
  have hpoly := ((((((hW₃.mul hB).add (((hconst 2).mul hW₂).mul hB₂)).add
    (hW.mul hB₃)).sub (hB₂.mul (hQ.pow 2))).sub ((((hconst 4).mul hB).mul hQ).mul hQ₂)).sub
    (((hconst 2).mul hR).mul (hQ₂.pow 2))).sub ((((hconst 2).mul hR).mul hQ).mul hQ₃)
  apply hpoly.congr'
  filter_upwards [self_mem_nhdsWithin (a := p) (s := S)] with q hq
  exact (Ode4.bn08_radius_recursion hside (by norm_num) hq).2.2.symm

/-- Graph node SEAM-C3-S1 (RR64B-CLOSE §2.4, third scalar representation).
The scalar forcing has a single continuous representative on the
positive-radius common domain. Its restriction is the differentiated
PDE integrand on every positive-width classical side. -/
theorem seamC3S1_commonContinuousScalarIntegrand
    {Λ : ℝ} {D : Set (ℝ × ℝ)} {Ω r φ : ℝ × ℝ → ℝ}
    (hcommon : IsDoubleNullSolution 2 Λ D Ω r φ) (hpos : ∀ q ∈ D, 0 < r q) :
    ∃ g : ℝ × ℝ → ℝ, ContinuousOn g D ∧
      ∀ S ⊆ D, IsDoubleNullSolution 3 Λ S Ω r φ → S ⊆ closure (interior S) →
      let U := partialU S
      let V := partialV S
      let M := U (V φ)
      let H := U (V r)
      EqOn (fun q => (-5 * V r q * V M q - 4 * V (V r) q * M q -
        2 * H q * V (V φ) q - V H q * V φ q - V (V (V r)) q * U φ q) /
          (2 * Real.sqrt (r q))) g S := by
  let U := partialU D
  let V := partialV D
  let L := fun q => Real.log (Ω q)
  let A := U r
  let B := V r
  let P := U φ
  let Q := V φ
  let W := V L
  let Q₂ := V (V φ)
  let W₂ := V (V L)
  let M := fun q => -(A q * Q q + B q * P q) / (2 * r q)
  let H := fun q => Λ / 2 * (Ω q * r q)
  let R₂ := fun q => W q * B q - r q * Q q ^ 2
  let R₃ := fun q => W₂ q * B q + W q * R₂ q - B q * Q q ^ 2 - 2 * r q * Q q * Q₂ q
  let M₁ := fun q => (-A q * Q₂ q - 3 * B q * M q - H q * Q q - R₂ q * P q) / (2 * r q)
  let H₁ := fun q => Λ / 2 * (Ω q * W q * r q + Ω q * B q)
  let g := fun q => (-5 * B q * M₁ q - 4 * R₂ q * M q - 2 * H q * Q₂ q -
    H₁ q * Q q - R₃ q * P q) / (2 * Real.sqrt (r q))
  refine ⟨g, ?_, ?_⟩
  · obtain ⟨_, hD, hΩ, hr, hφ, hΩpos, _⟩ := hcommon
    have hL := hΩ.log (fun q hq => (hΩpos q hq).ne')
    have hA : ContinuousOn A D := (Calc.contDiffOn_partialU hD (n := 2) hr).continuousOn
    have hB : ContinuousOn B D := (Calc.contDiffOn_partialV hD (n := 2) hr).continuousOn
    have hP : ContinuousOn P D := (Calc.contDiffOn_partialU hD (n := 1) hφ).continuousOn
    have hQ : ContinuousOn Q D := (Calc.contDiffOn_partialV hD (n := 1) hφ).continuousOn
    have hW : ContinuousOn W D := (Calc.contDiffOn_partialV hD (n := 1) hL).continuousOn
    have hQ₂ : ContinuousOn Q₂ D := (Calc.contDiffOn_partialV hD (n := 0)
      (Calc.contDiffOn_partialV hD (n := 1) hφ)).continuousOn
    have hW₂ : ContinuousOn W₂ D := (Calc.contDiffOn_partialV hD (n := 0)
      (Calc.contDiffOn_partialV hD (n := 1) hL)).continuousOn
    have hrc := hr.continuousOn
    have hΩc := hΩ.continuousOn
    have hden : ∀ q ∈ D, 2 * r q ≠ 0 := fun q hq => mul_ne_zero two_ne_zero (hpos q hq).ne'
    have hM : ContinuousOn M D := by
      dsimp only [M]
      exact ((hA.mul hQ).add (hB.mul hP)).neg.div (continuousOn_const.mul hrc) hden
    have hH : ContinuousOn H D := continuousOn_const.mul (hΩc.mul hrc)
    have hR₂ : ContinuousOn R₂ D := (hW.mul hB).sub (hrc.mul (hQ.pow 2))
    have hR₃ : ContinuousOn R₃ D := by
      dsimp only [R₃]
      fun_prop
    have hM₁ : ContinuousOn M₁ D := by
      dsimp only [M₁]
      apply ContinuousOn.div _ (continuousOn_const.mul hrc) hden
      fun_prop
    have hH₁ : ContinuousOn H₁ D := by
      dsimp only [H₁]
      fun_prop
    dsimp only [g]
    apply ContinuousOn.div _ (continuousOn_const.mul hrc.sqrt)
      (fun q hq => mul_ne_zero two_ne_zero (Real.sqrt_pos.mpr (hpos q hq)).ne')
    fun_prop
  · intro S hSD hside hcl
    dsimp only
    intro p hp
    have ht := (seamC3S1_thirdScalarForcingOfCommonSolution
      hcommon hside hSD (hSD hp) hcl hpos).2.2.2
    exact tendsto_nhds_unique (tendsto_pure_nhds _ p) (ht.mono_left (pure_le_nhdsWithin hp))

/-- Graph node SEAM-C3-S1 (RR64B-CLOSE §2.4, joint moving endpoint).
On a closed swept patch, a continuous common integrand determines the
limit of the backward transport integral. Slice containment suffices
even when the closed patch is bounded by the moving curve. -/
theorem seamC3S1_integralOfCommonContinuousForcing
    {D S : Set (ℝ × ℝ)} {p : ℝ × ℝ} {e₀ : ℝ} {endpoint : ℝ → ℝ}
    {g : ℝ × ℝ → ℝ}
    (hD : IsClosed D) (hg : ContinuousOn g D)
    (hendpoint : Tendsto (fun q : ℝ × ℝ => endpoint q.2) (𝓝[S] p) (𝓝 e₀))
    (hSlice : ∀ᶠ q in 𝓝[S] p,
      MapsTo (fun s : ℝ => (s,q.2)) (uIcc (endpoint q.2) q.1) D)
    (hSeam : MapsTo (fun s : ℝ => (s,p.2)) (uIcc e₀ p.1) D) :
    Tendsto (fun q : ℝ × ℝ => ∫ s in endpoint q.2..q.1, g (s,q.2))
      (𝓝[S] p) (𝓝 (∫ s in e₀..p.1, g (s,p.2))) := by
  let gD : C(D, ℝ) := ⟨fun q => g q, continuousOn_iff_continuous_domRestrict.mp hg⟩
  obtain ⟨G, hG⟩ := gD.exists_restrict_eq hD
  have heq : EqOn G g D := by
    intro q hq
    exact congrArg (fun F : C(D, ℝ) => F ⟨q,hq⟩) hG
  let F (v : ℝ) (t : ℝ) := G (t,v)
  have hF : Continuous F.uncurry := G.continuous.comp continuous_swap
  have hprim := intervalIntegral.continuous_parametric_primitive_of_continuous
    (a₀ := e₀) (μ := MeasureTheory.volume) hF
  have hfst : Tendsto Prod.fst (𝓝[S] p) (𝓝 p.1) :=
    continuous_fst.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hsnd : Tendsto Prod.snd (𝓝[S] p) (𝓝 p.2) :=
    continuous_snd.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hright := hprim.continuousAt.tendsto.comp (hsnd.prodMk_nhds hfst)
  have hleft := hprim.continuousAt.tendsto.comp (hsnd.prodMk_nhds hendpoint)
  have hsplit (u v a : ℝ) :
      (∫ t in e₀..u, F v t) - (∫ t in e₀..a, F v t) = ∫ t in a..u, F v t := by
    have hc : Continuous (F v) := G.continuous.comp (continuous_id.prodMk continuous_const)
    linarith only [intervalIntegral.integral_add_adjacent_intervals (μ := MeasureTheory.volume)
      (hc.intervalIntegrable e₀ a) (hc.intervalIntegrable a u)]
  have hlimit : (∫ t in e₀..p.1, F p.2 t) = ∫ t in e₀..p.1, g (t,p.2) :=
    intervalIntegral.integral_congr (fun t ht => heq (hSeam ht))
  have h := hright.sub hleft
  change Tendsto (fun q : ℝ × ℝ => (∫ t in e₀..q.1, F q.2 t) -
    (∫ t in e₀..endpoint q.2, F q.2 t)) (𝓝[S] p)
      (𝓝 ((∫ t in e₀..p.1, F p.2 t) - (∫ t in e₀..e₀, F p.2 t))) at h
  rw [hsplit, hlimit] at h
  apply h.congr'
  filter_upwards [hSlice] with q hq
  exact (hsplit q.1 q.2 (endpoint q.2)).trans
    (intervalIntegral.integral_congr (fun t ht => heq (hq ht)))

/-- Graph node SEAM-C3-S1 (RR64B-CLOSE §2.4, third scalar matching).
The curve trace and the common lower-order solution determine a single
third scalar trace for every classical side with the C23 backward
representation on its swept slices. -/
theorem seamC3S1_thirdScalarTraceOnSweptSides
    {Λ : ℝ} {D : Set (ℝ × ℝ)} {Ω r φ : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    {endpoint : ℝ → ℝ} {e₀ C₀ : ℝ}
    (hcommon : IsDoubleNullSolution 2 Λ D Ω r φ)
    (hD : IsClosed D) (hpos : ∀ q ∈ D, 0 < r q) (hp : p ∈ D)
    (hSeam : MapsTo (fun s : ℝ => (s,p.2)) (uIcc e₀ p.1) D) :
    ∃ Q₃ : ℝ, ∀ (S : Set (ℝ × ℝ)) (C : ℝ → ℝ), S ⊆ D →
      IsDoubleNullSolution 3 Λ S Ω r φ → S ⊆ closure (interior S) →
      Tendsto (fun q : ℝ × ℝ => endpoint q.2) (𝓝[S] p) (𝓝 e₀) →
      Tendsto (fun q : ℝ × ℝ => C q.2) (𝓝[S] p) (𝓝 C₀) →
      (∀ᶠ q in 𝓝[S] p, MapsTo (fun s : ℝ => (s,q.2)) (uIcc (endpoint q.2) q.1) S) →
      let U := partialU S
      let V := partialV S
      let M := U (V φ)
      let H := U (V r)
      let G := fun q => (-5 * V r q * V M q - 4 * V (V r) q * M q -
        2 * H q * V (V φ) q - V H q * V φ q - V (V (V r)) q * U φ q) /
          (2 * Real.sqrt (r q))
      (∀ᶠ q in 𝓝[S] p, Real.sqrt (r q) * V (V (V φ)) q =
        C q.2 + ∫ s in endpoint q.2..q.1, G (s,q.2)) →
      Tendsto (V (V (V φ))) (𝓝[S] p) (𝓝 Q₃) := by
  obtain ⟨g, hg, hG⟩ := seamC3S1_commonContinuousScalarIntegrand hcommon hpos
  refine ⟨(C₀ + ∫ s in e₀..p.1, g (s,p.2)) / Real.sqrt (r p), ?_⟩
  intro S C hSD hside hcl he hC hSlice U V M H G hrep
  have hDslice : ∀ᶠ q in 𝓝[S] p,
      MapsTo (fun s : ℝ => (s,q.2)) (uIcc (endpoint q.2) q.1) D :=
    hSlice.mono (fun _ hq _ ht => hSD (hq ht))
  have hInt := seamC3S1_integralOfCommonContinuousForcing hD hg he hDslice hSeam
  have hρ := ((hcommon.2.2.2.1.continuousOn p hp).mono hSD).sqrt
  have hlim := (hC.add hInt).div hρ (Real.sqrt_pos.mpr (hpos p hp)).ne'
  apply hlim.congr'
  filter_upwards [hrep, hSlice, self_mem_nhdsWithin (a := p) (s := S)] with q hq hqSlice hqS
  have heq : (∫ s in endpoint q.2..q.1, G (s,q.2)) =
      ∫ s in endpoint q.2..q.1, g (s,q.2) :=
    intervalIntegral.integral_congr (fun s hs => hG S hSD hside hcl (hqSlice hs))
  apply (div_eq_iff (Real.sqrt_pos.mpr (hpos q (hSD hqS))).ne').2
  change C q.2 + (∫ s in endpoint q.2..q.1, g (s,q.2)) =
    V (V (V φ)) q * Real.sqrt (r q)
  rw [← heq, ← hq, mul_comm]

end CriticalCollapse.NonColl
