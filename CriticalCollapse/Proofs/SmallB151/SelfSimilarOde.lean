module

public import CriticalCollapse.Proofs.GarfProv.Unique
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.Calculus.MeanValue

@[expose] public section

namespace CriticalCollapse.SmallB151

open Set Filter Topology

/-- The regular profile `ψ(x) = -2c log (½ (1 + √x))` (arXiv v1 L.1069-1070, `ODE Garfinkle`). -/
noncomputable def selfSimilarPsi (c x : ℝ) : ℝ :=
  -2 * c * Real.log (1 / 2 * (1 + Real.sqrt x))

/-- Explicit first derivative of the profile: `ψ'(x) = -c / (√x (1 + √x))`. -/
noncomputable def selfSimilarPsiD (c x : ℝ) : ℝ :=
  -c / (Real.sqrt x * (1 + Real.sqrt x))

/-- Explicit second derivative of the profile. -/
noncomputable def selfSimilarPsiDD (c x : ℝ) : ℝ :=
  c * (1 + 2 * Real.sqrt x) / (2 * Real.sqrt x * (Real.sqrt x * (1 + Real.sqrt x)) ^ 2)

theorem hasDerivAt_selfSimilarPsi (c : ℝ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (selfSimilarPsi c) (selfSimilarPsiD c x) x := by
  have hs : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx
  have h1 : HasDerivAt Real.sqrt (1 / (2 * Real.sqrt x)) x := Real.hasDerivAt_sqrt hx.ne'
  have h2 : HasDerivAt (fun y => 1 / 2 * (1 + Real.sqrt y)) (1 / 2 * (1 / (2 * Real.sqrt x))) x :=
    ((h1.const_add 1).const_mul (1 / 2))
  have h3 := (h2.log (by positivity)).const_mul (-2 * c)
  refine HasDerivAt.congr_deriv (f := fun y => -2 * c * Real.log (1 / 2 * (1 + Real.sqrt y))) h3 ?_
  unfold selfSimilarPsiD
  field_simp

theorem hasDerivAt_selfSimilarPsiD (c : ℝ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (selfSimilarPsiD c) (selfSimilarPsiDD c x) x := by
  have hs : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx
  have h1 : HasDerivAt Real.sqrt (1 / (2 * Real.sqrt x)) x := Real.hasDerivAt_sqrt hx.ne'
  have h2 : HasDerivAt (fun y => Real.sqrt y * (1 + Real.sqrt y))
      (1 / (2 * Real.sqrt x) * (1 + Real.sqrt x) + Real.sqrt x * (1 / (2 * Real.sqrt x))) x :=
    h1.mul (h1.const_add 1)
  have h3 := (hasDerivAt_const x (-c)).div h2 (by positivity)
  refine HasDerivAt.congr_deriv (f := fun y => -c / (Real.sqrt y * (1 + Real.sqrt y))) h3 ?_
  unfold selfSimilarPsiDD
  field_simp
  ring

/-- ODE for the explicit profile in terms of its explicit derivatives, for `x > 0`. -/
theorem selfSimilarPsi_ode_explicit (c : ℝ) {x : ℝ} (hx : 0 < x) :
    2 * (x ^ 2 - x) * selfSimilarPsiDD c x + (3 * x - 1) * selfSimilarPsiD c x + c = 0 := by
  obtain ⟨s, hs, rfl⟩ : ∃ s : ℝ, 0 < s ∧ x = s ^ 2 := ⟨Real.sqrt x, Real.sqrt_pos.mpr hx,
    (Real.sq_sqrt hx.le).symm⟩
  unfold selfSimilarPsiDD selfSimilarPsiD
  rw [Real.sqrt_sq hs.le]
  field_simp
  ring

/-- Algebra for the integrating factor `√x (1-x)` of the homogeneous equation. -/
theorem integratingFactor_alg {t χv s : ℝ} (hs : 0 < s)
    (hrel : 2 * ((s ^ 2) ^ 2 - s ^ 2) * t + (3 * s ^ 2 - 1) * χv = 0) :
    t * (s * (1 - s ^ 2)) + χv * (1 / (2 * s) * (1 - s ^ 2) + s * (-1)) = 0 := by
  have : t * (s * (1 - s ^ 2)) + χv * (1 / (2 * s) * (1 - s ^ 2) + s * (-1)) =
      (-1 / (2 * s)) * (2 * ((s ^ 2) ^ 2 - s ^ 2) * t + (3 * s ^ 2 - 1) * χv) := by
    field_simp
    ring
  rw [this, hrel]; ring

/-- The unbounded homogeneous mode `G(x) = log (1+√x) - log (1-√x)`, `G' = x^{-1/2}(1-x)^{-1}`. -/
noncomputable def homogeneousMode (x : ℝ) : ℝ := Real.log (1 + Real.sqrt x) - Real.log (1 - Real.sqrt x)

theorem hasDerivAt_homogeneousMode {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt homogeneousMode (1 / (Real.sqrt x * (1 - x))) x := by
  obtain ⟨hx0, hx1⟩ := hx
  have hs : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx0
  have hs1 : Real.sqrt x < 1 := by
    rw [Real.sqrt_lt' one_pos]; simpa using hx1
  have h1 : HasDerivAt Real.sqrt (1 / (2 * Real.sqrt x)) x := Real.hasDerivAt_sqrt hx0.ne'
  have h2 := ((h1.const_add 1).log (by positivity)).sub ((h1.const_sub 1).log (by linarith))
  refine HasDerivAt.congr_deriv (f := homogeneousMode) h2 ?_
  have hsq : x = Real.sqrt x ^ 2 := (Real.sq_sqrt hx0.le).symm
  set s := Real.sqrt x
  rw [hsq]
  have : 1 - s > 0 := by linarith
  have : 1 + s > 0 := by linarith
  have hne : 1 - s ^ 2 ≠ 0 := by nlinarith
  have hne2 : s ≠ 0 := hs.ne'
  rw [div_sub_div _ _ (by positivity) (by linarith)]
  field_simp
  ring

theorem tendsto_homogeneousMode : Tendsto homogeneousMode (𝓝[<] (1 : ℝ)) atTop := by
  have h1 : Tendsto (fun x : ℝ => 1 - Real.sqrt x) (𝓝[<] (1 : ℝ)) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have : Tendsto (fun x : ℝ => 1 - Real.sqrt x) (𝓝 (1 : ℝ)) (𝓝 (1 - Real.sqrt 1)) :=
        (continuous_const.sub Real.continuous_sqrt).tendsto 1
      simpa using this.mono_left nhdsWithin_le_nhds
    · filter_upwards [Ioo_mem_nhdsLT (show (0 : ℝ) < 1 by norm_num)] with x hx
      have : Real.sqrt x < 1 := by rw [Real.sqrt_lt' one_pos]; simpa using hx.2
      exact sub_pos.mpr this
  have h2 : Tendsto (fun x : ℝ => -Real.log (1 - Real.sqrt x)) (𝓝[<] (1 : ℝ)) atTop :=
    tendsto_neg_atBot_atTop.comp (Real.tendsto_log_nhdsGT_zero.comp h1)
  refine tendsto_atTop_mono' _ ?_ h2
  filter_upwards [Ioo_mem_nhdsLT (show (0 : ℝ) < 1 by norm_num)] with x hx
  have : 0 ≤ Real.log (1 + Real.sqrt x) :=
    Real.log_nonneg (by linarith [Real.sqrt_nonneg x])
  unfold homogeneousMode
  linarith

/-- Uniqueness part of Graph node P:garfinkle-approximation-proposition#self-similar-ode-solution:
among profiles that are twice differentiable on `(0,1)`, solve the ODE there, are continuous at
`x = 1` and vanish at `1`, only `ψ₀` occurs. -/
theorem selfSimilarPsi_unique (c : ℝ) {ψ : ℝ → ℝ}
    (hψ : DifferentiableOn ℝ ψ (Ioo 0 1)) (hψ' : DifferentiableOn ℝ (deriv ψ) (Ioo 0 1))
    (hode : ∀ x ∈ Ioo (0 : ℝ) 1,
      2 * (x ^ 2 - x) * deriv (deriv ψ) x + (3 * x - 1) * deriv ψ x + c = 0)
    (hcont : ContinuousWithinAt ψ (Ioc 0 1) 1) (h1 : ψ 1 = 0) :
    ∀ x ∈ Ioc (0 : ℝ) 1, ψ x = selfSimilarPsi c x := by
  set O : Set ℝ := Ioo 0 1 with hO
  have hOo : IsOpen O := isOpen_Ioo
  have hpos : ∀ x ∈ O, 0 < x := fun x hx => hx.1
  -- χ = ψ' - ψ₀'
  set χ : ℝ → ℝ := fun x => deriv ψ x - selfSimilarPsiD c x with hχ
  have hχd : ∀ x ∈ O, HasDerivAt χ (deriv (deriv ψ) x - selfSimilarPsiDD c x) x := fun x hx =>
    ((hψ'.differentiableAt (hOo.mem_nhds hx)).hasDerivAt).sub (hasDerivAt_selfSimilarPsiD c hx.1)
  -- g = χ · √x (1-x) is constant
  set g : ℝ → ℝ := fun x => χ x * (Real.sqrt x * (1 - x)) with hg
  have hgd : ∀ x ∈ O, HasDerivAt g 0 x := by
    intro x hx
    have hs : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx.1
    have h1' : HasDerivAt Real.sqrt (1 / (2 * Real.sqrt x)) x := Real.hasDerivAt_sqrt hx.1.ne'
    have h2 : HasDerivAt (fun y => Real.sqrt y * (1 - y))
        (1 / (2 * Real.sqrt x) * (1 - x) + Real.sqrt x * (-1)) x :=
      h1'.mul ((hasDerivAt_id x).const_sub 1)
    have h3 := (hχd x hx).mul h2
    refine HasDerivAt.congr_deriv h3 ?_
    have hrel : 2 * (x ^ 2 - x) * (deriv (deriv ψ) x - selfSimilarPsiDD c x) +
        (3 * x - 1) * χ x = 0 := by
      have e1 := hode x hx
      have e2 := selfSimilarPsi_ode_explicit c hx.1
      simp only [hχ]
      linear_combination e1 - e2
    have hsq : x = Real.sqrt x ^ 2 := (Real.sq_sqrt hx.1.le).symm
    have := integratingFactor_alg (t := deriv (deriv ψ) x - selfSimilarPsiDD c x) (χv := χ x)
      hs (by rw [← hsq]; exact hrel)
    rw [← hsq] at this
    exact this
  have hgc : ∀ x ∈ O, ∀ y ∈ O, g x = g y := fun x hx y hy =>
    hOo.is_const_of_deriv_eq_zero isPreconnected_Ioo
      (fun x hx => (hgd x hx).differentiableAt.differentiableWithinAt)
      (fun x hx => (hgd x hx).deriv) hx hy
  set A : ℝ := g (1 / 2) with hA
  have hhalf : (1 / 2 : ℝ) ∈ O := ⟨by norm_num, by norm_num⟩
  have hχA : ∀ x ∈ O, χ x = A / (Real.sqrt x * (1 - x)) := by
    intro x hx
    have hs : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx.1
    have hne : Real.sqrt x * (1 - x) ≠ 0 := (mul_pos hs (sub_pos.mpr hx.2)).ne'
    rw [eq_div_iff hne]
    exact hgc x hx _ hhalf
  -- H = ψ - ψ₀ - A G is constant
  set H : ℝ → ℝ := fun x => ψ x - selfSimilarPsi c x - A * homogeneousMode x with hH
  have hHd : ∀ x ∈ O, HasDerivAt H 0 x := by
    intro x hx
    have h3 := (((hψ.differentiableAt (hOo.mem_nhds hx)).hasDerivAt).sub
      (hasDerivAt_selfSimilarPsi c hx.1)).sub ((hasDerivAt_homogeneousMode hx).const_mul A)
    refine HasDerivAt.congr_deriv h3 ?_
    have := hχA x hx
    simp only [hχ] at this
    rw [mul_one_div]
    linarith
  obtain ⟨B, hB⟩ : ∃ B, ∀ x ∈ O, H x = B :=
    ⟨H (1 / 2), fun x hx => hOo.is_const_of_deriv_eq_zero isPreconnected_Ioo
      (fun x hx => (hHd x hx).differentiableAt.differentiableWithinAt)
      (fun x hx => (hHd x hx).deriv) hx hhalf⟩
  have hψform : ∀ x ∈ O, ψ x = selfSimilarPsi c x + A * homogeneousMode x + B := by
    intro x hx
    have := hB x hx
    simp only [hH] at this
    linarith
  -- limits at 1
  have hnhds : 𝓝[<] (1 : ℝ) ≤ 𝓝[Ioc 0 1] 1 :=
    nhdsWithin_le_of_mem (Ioc_mem_nhdsLT (by norm_num))
  have hlimψ : Tendsto ψ (𝓝[<] (1 : ℝ)) (𝓝 0) := by
    have := hcont.tendsto.mono_left hnhds
    rwa [h1] at this
  have hψ01 : selfSimilarPsi c 1 = 0 := by
    have : (1 / 2 : ℝ) * (1 + Real.sqrt 1) = 1 := by rw [Real.sqrt_one]; norm_num
    unfold selfSimilarPsi
    rw [this, Real.log_one, mul_zero]
  have hlim0 : Tendsto (selfSimilarPsi c) (𝓝[<] (1 : ℝ)) (𝓝 0) := by
    have := (hasDerivAt_selfSimilarPsi c (show (0 : ℝ) < 1 by norm_num)).continuousAt.tendsto
    rw [hψ01] at this
    exact this.mono_left nhdsWithin_le_nhds
  have hev : ∀ᶠ x in 𝓝[<] (1 : ℝ), x ∈ O := Ioo_mem_nhdsLT (by norm_num)
  have hdiff : Tendsto (fun x => ψ x - selfSimilarPsi c x) (𝓝[<] (1 : ℝ)) (𝓝 (0 - 0)) :=
    hlimψ.sub hlim0
  have hA0 : A = 0 := by
    by_contra hA
    have hGeq : ∀ᶠ x in 𝓝[<] (1 : ℝ),
        A * homogeneousMode x = ψ x - selfSimilarPsi c x - B := by
      filter_upwards [hev] with x hx
      have := hψform x hx
      linarith
    have hfin : Tendsto (fun x => A * homogeneousMode x) (𝓝[<] (1 : ℝ)) (𝓝 (0 - 0 - B)) :=
      (hdiff.sub tendsto_const_nhds).congr' (hGeq.mono fun x hx => hx.symm)
    rcases lt_or_gt_of_ne hA with hneg | hposA
    · exact not_tendsto_nhds_of_tendsto_atBot
        (tendsto_homogeneousMode.const_mul_atTop_of_neg hneg) _ hfin
    · exact not_tendsto_nhds_of_tendsto_atTop
        (tendsto_homogeneousMode.const_mul_atTop hposA) _ hfin
  have hB0 : B = 0 := by
    have hconst : ∀ᶠ x in 𝓝[<] (1 : ℝ), ψ x - selfSimilarPsi c x = B := by
      filter_upwards [hev] with x hx
      have := hψform x hx
      rw [hA0] at this
      linarith
    have h2 : Tendsto (fun x => ψ x - selfSimilarPsi c x) (𝓝[<] (1 : ℝ)) (𝓝 B) :=
      tendsto_const_nhds.congr' (hconst.mono fun x hx => hx.symm)
    have := tendsto_nhds_unique h2 hdiff
    linarith
  intro x hx
  rcases hx.2.eq_or_lt with h | h
  · rw [h, h1, hψ01]
  · have := hψform x ⟨hx.1, h⟩
    rw [hA0, hB0] at this
    linarith

theorem selfSimilarPsi_ode (c : ℝ) {x : ℝ} (hx : 0 < x) :
    2 * (x ^ 2 - x) * deriv (deriv (selfSimilarPsi c)) x + (3 * x - 1) * deriv (selfSimilarPsi c) x
      + c = 0 := by
  have hd : deriv (selfSimilarPsi c) =ᶠ[𝓝 x] selfSimilarPsiD c := by
    filter_upwards [Ioi_mem_nhds hx] with y hy
    exact (hasDerivAt_selfSimilarPsi c hy).deriv
  rw [hd.deriv_eq, hd.self_of_nhds, (hasDerivAt_selfSimilarPsiD c hx).deriv]
  exact selfSimilarPsi_ode_explicit c hx

/-- Graph node P:garfinkle-approximation-proposition#self-similar-ode-solution
(`main-2026-12-04.tex x = v/u ∈ (0,1]` on `D₀`,
(i) `ψ₀(x) = -2c log (½(1+√x))` is smooth on `x > 0`, solves
`2(x²-x)ψ'' + (3x-1)ψ' + c = 0` on `(0,1]` and `ψ₀(1) = 0`; (ii) it is the unique profile that is
twice differentiable on `(0,1)`, solves the ODE there, is continuous at `x = 1` and vanishes at
`1` (the singular mode `x^{-1/2}(1-x)^{-1}` is excluded by continuity at `1`); (iii) the ansatz
gives `φ_Gar(u,v) = -c log(-u) + ψ₀(v/u)`, i.e. `garfinklePhi c` on `D₀`. -/
theorem garfinkleSelfSimilarOdeSolution (c : ℝ) :
    ContDiffOn ℝ ⊤ (fun x : ℝ => -2 * c * Real.log (1 / 2 * (1 + Real.sqrt x))) (Ioi 0) ∧
    (∀ x ∈ Ioc (0 : ℝ) 1,
      2 * (x ^ 2 - x) * deriv (deriv (fun x : ℝ => -2 * c * Real.log (1 / 2 * (1 + Real.sqrt x)))) x +
        (3 * x - 1) * deriv (fun x : ℝ => -2 * c * Real.log (1 / 2 * (1 + Real.sqrt x))) x + c = 0) ∧
    (-2 * c * Real.log (1 / 2 * (1 + Real.sqrt 1)) = 0) ∧
    (∀ ψ : ℝ → ℝ, DifferentiableOn ℝ ψ (Ioo 0 1) → DifferentiableOn ℝ (deriv ψ) (Ioo 0 1) →
      (∀ x ∈ Ioo (0 : ℝ) 1,
        2 * (x ^ 2 - x) * deriv (deriv ψ) x + (3 * x - 1) * deriv ψ x + c = 0) →
      ContinuousWithinAt ψ (Ioc 0 1) 1 → ψ 1 = 0 →
      ∀ x ∈ Ioc (0 : ℝ) 1, ψ x = -2 * c * Real.log (1 / 2 * (1 + Real.sqrt x))) ∧
    (∀ p ∈ CriticalCollapse.garfinkleDomain,
      CriticalCollapse.garfinklePhi c p = CriticalCollapse.phiCenterLog c p.1 +
        (-2 * c * Real.log (1 / 2 * (1 + Real.sqrt (p.2 / p.1))))) := by
  refine ⟨?_, fun x hx => selfSimilarPsi_ode c hx.1, ?_, ?_, ?_⟩
  · intro x hx
    have hx0 : 0 < x := hx
    have hs : ContDiffAt ℝ ⊤ Real.sqrt x := Real.contDiffAt_sqrt hx0.ne'
    have h1 : ContDiffAt ℝ ⊤ (fun y : ℝ => 1 / 2 * (1 + Real.sqrt y)) x :=
      contDiffAt_const.mul (contDiffAt_const.add hs)
    have hpos : 1 / 2 * (1 + Real.sqrt x) ≠ 0 := by
      have := Real.sqrt_nonneg x; positivity
    exact (contDiffAt_const.mul (h1.log hpos)).contDiffWithinAt
  · have : (1 / 2 : ℝ) * (1 + Real.sqrt 1) = 1 := by rw [Real.sqrt_one]; norm_num
    rw [this, Real.log_one, mul_zero]
  · intro ψ h1 h2 h3 h4 h5
    exact selfSimilarPsi_unique c h1 h2 h3 h4 h5
  · intro p _
    unfold CriticalCollapse.garfinklePhi CriticalCollapse.phiCenterLog
    ring

end CriticalCollapse.SmallB151
