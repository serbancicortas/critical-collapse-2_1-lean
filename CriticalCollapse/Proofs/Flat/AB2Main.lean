module

public import CriticalCollapse.Proofs.Flat.AB2Formula
public import CriticalCollapse.Proofs.Flat.AB2Vertex

/-!
# GT-CT-AB2: `F ∈ C²([0,ℓ])`, `F″ = 𝔐[f″]` including the vertex, the vertex estimate and the
`C²` bound

Source: L.410–419 (statement), L.421–439 (steps 1–5);
the sup bounds of `F, F′` from GT-CT-AB2#sup-bounds ( B-1). The Hölder clause
`[F″]_β ≤ C_𝔐[f]_𝒴` (step 6, L.440–444) is not proved here.
-/

@[expose] public section

namespace CriticalCollapse.Flat

open Real Set MeasureTheory intervalIntegral Filter Topology YClass CriticalCollapse.Abel
  CriticalCollapse.Abel2

/-- Graph node GT-CT-AB2, all clauses except the Hölder bound
`[F″]_β ≤ C_𝔐[f]_𝒴`: for `α ∈ (1/2,1)`, `β = α − 1/2`, `f ∈ 𝒴_α([0,ℓ])`, `0 < ℓ ≤ 1`, and
`F := 𝔄⁻¹f`: `F ∈ C²([0,ℓ])`, `F″ = 𝔐[f″]` on `[0,ℓ]` (with `𝔐[q](0) = (8/3)q(0)`),
`|F″(τ) − (8/3)f″(0)| ≤ C_a[f]_𝒴 τ^β`, and `‖F‖_{C²} ≤ 4‖f‖_{C²} + C_a[f]_𝒴`. -/
theorem gtCtAb2_C2 {α ℓ : ℝ} (hα : 1 / 2 < α ∧ α < 1) (hℓ : 0 < ℓ) (hℓ1 : ℓ ≤ 1)
    {f : ℝ → ℝ} (hf : MemY α ℓ f) :
    ContDiffOn ℝ 2 (abelInverse ℓ f) (Icc 0 ℓ) ∧
      (∀ τ ∈ Icc 0 ℓ, iteratedDerivWithin 2 (abelInverse ℓ f) (Icc 0 ℓ) τ =
        gtCtAb2M (iteratedDerivWithin 2 f (Icc 0 ℓ)) τ) ∧
      (∀ τ ∈ Icc 0 ℓ, |iteratedDerivWithin 2 (abelInverse ℓ f) (Icc 0 ℓ) τ -
          (8 / 3) * iteratedDerivWithin 2 f (Icc 0 ℓ) 0| ≤
        gtCtAb2Ca α * ySemi α ℓ f * τ ^ (α - 1 / 2)) ∧
      ckNorm 2 ℓ (abelInverse ℓ f) ≤ 4 * ckNorm 2 ℓ f + gtCtAb2Ca α * ySemi α ℓ f := by
  set F := abelInverse ℓ f with hFdef
  set q := iteratedDerivWithin 2 f (Icc 0 ℓ) with hqdef
  set S := ySemi α ℓ f
  set β := α - 1 / 2 with hβdef
  set Ca := gtCtAb2Ca α
  have hβ : 0 < β := by rw [hβdef]; linarith [hα.1]
  have hU : UniqueDiffOn ℝ (Icc 0 ℓ) := uniqueDiffOn_Icc hℓ
  have hS : 0 ≤ S := ySemi_nonneg
  have hCa : 0 ≤ Ca := by
    have hc1 : 0 ≤ yc1 α := yc1_nonneg hα.1
    have hc2 : 0 ≤ yc2 α := zero_le_one.trans one_le_yc2
    show 0 ≤ gtCtAb2Ca α
    unfold gtCtAb2Ca; positivity
  obtain ⟨hder1, hF1, hF1bd⟩ := (gtCtAb2_supBounds hℓ hℓ1 f).2 hf.1
  set F' := derivWithin F (Icc 0 ℓ) with hF'def
  have hF'c : ContinuousOn F' (Icc 0 ℓ) := hF1.continuousOn_derivWithin hU le_rfl
  have hpos := gtCtAb2_secondDerivative_pos hα hℓ hℓ1 hf
  have hvert : ∀ τ ∈ Icc 0 ℓ, |gtCtAb2M q τ - (8 / 3) * q 0| ≤ Ca * S * τ ^ β :=
    fun τ hτ => gtCtAb2_vertexBound hα hℓ hf hτ
  have hM0 : gtCtAb2M q 0 = (8 / 3) * q 0 := by simp [gtCtAb2M]
  -- `M q τ → (8/3) q 0` as `τ → 0⁺`
  have hlim : Tendsto (gtCtAb2M q) (𝓝[>] 0) (𝓝 ((8 / 3) * q 0)) := by
    have hpow : Tendsto (fun τ : ℝ => Ca * S * τ ^ β) (𝓝[>] 0) (𝓝 0) := by
      have hc : Continuous fun τ : ℝ => Ca * S * τ ^ β :=
        continuous_const.mul (Real.continuous_rpow_const hβ.le)
      have : Tendsto (fun τ : ℝ => Ca * S * τ ^ β) (𝓝[>] 0) (𝓝 (Ca * S * (0 : ℝ) ^ β)) :=
        (hc.tendsto 0).mono_left nhdsWithin_le_nhds
      simpa [Real.zero_rpow hβ.ne'] using this
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hpow
    have hmem : Ioo (0 : ℝ) ℓ ∈ 𝓝[>] (0 : ℝ) := Ioo_mem_nhdsGT hℓ
    filter_upwards [hmem] with τ hτ
    exact hvert τ ⟨hτ.1.le, hτ.2.le⟩
  -- derivative of `F′` at every point of `[0,ℓ]`
  have hderiv : ∀ τ ∈ Icc 0 ℓ, HasDerivWithinAt F' (gtCtAb2M q τ) (Icc 0 ℓ) τ := by
    intro τ hτ
    rcases hτ.1.eq_or_lt with h0 | hτ0
    · subst h0
      rw [hM0]
      have hIoo : ∀ y ∈ Ioo (0 : ℝ) ℓ, HasDerivAt F' (gtCtAb2M q y) y := fun y hy =>
        ((hpos y ⟨hy.1, hy.2.le⟩).1).hasDerivAt (Icc_mem_nhds hy.1 hy.2)
      have hdiff : DifferentiableOn ℝ F' (Ioo 0 ℓ) := fun y hy =>
        (hIoo y hy).differentiableAt.differentiableWithinAt
      have hcont : ContinuousWithinAt F' (Ioo 0 ℓ) 0 :=
        (hF'c 0 ⟨le_rfl, hℓ.le⟩).mono Ioo_subset_Icc_self
      have hlim' : Tendsto (fun x => deriv F' x) (𝓝[>] 0) (𝓝 ((8 / 3) * q 0)) := by
        refine hlim.congr' ?_
        filter_upwards [Ioo_mem_nhdsGT hℓ] with y hy
        exact ((hIoo y hy).deriv).symm
      exact (hasDerivWithinAt_Ici_of_tendsto_deriv hdiff hcont (Ioo_mem_nhdsGT hℓ) hlim').mono
        Icc_subset_Ici_self
    · exact (hpos τ ⟨hτ0, hτ.2⟩).1
  have hF2 : ∀ τ ∈ Icc 0 ℓ, derivWithin F' (Icc 0 ℓ) τ = gtCtAb2M q τ := fun τ hτ =>
    (hderiv τ hτ).derivWithin (hU τ hτ)
  have hit1 : iteratedDerivWithin 1 F (Icc 0 ℓ) = F' := iteratedDerivWithin_one
  have hit2 : ∀ τ, iteratedDerivWithin 2 F (Icc 0 ℓ) τ = derivWithin F' (Icc 0 ℓ) τ := by
    intro τ; rw [iteratedDerivWithin_succ, hit1]
  -- continuity of `M q` on `[0,ℓ]`
  have hMc : ContinuousOn (gtCtAb2M q) (Icc 0 ℓ) := by
    set h : ℝ → ℝ := fun σ => σ * q σ
    have hH : ∃ C, ∀ x ∈ Icc 0 ℓ, ∀ y ∈ Icc 0 ℓ, |h x - h y| ≤ C * |x - y| ^ α := by
      obtain ⟨C, -, hC⟩ := gtCtAb2_scaledSecondHolder hα hℓ1 hf
      exact ⟨C, hC⟩
    obtain ⟨hI1, hRc, -, -⟩ := gtCtAb1_marchaud hα.1 hH
    have hIc : ContinuousOn (abelI h) (Ioc 0 ℓ) := hI1.continuousOn
    have hform : ContinuousOn (fun τ => (1 / 2) * τ ^ (-(3 / 2 : ℝ)) * abelI h τ +
        τ ^ (-(1 / 2 : ℝ)) * marchaudRHS h τ) (Ioc 0 ℓ) := by
      have hp1 : ContinuousOn (fun τ : ℝ => τ ^ (-(3 / 2 : ℝ))) (Ioc 0 ℓ) :=
        fun τ hτ => (Real.continuousAt_rpow_const _ _ (Or.inl hτ.1.ne')).continuousWithinAt
      have hp2 : ContinuousOn (fun τ : ℝ => τ ^ (-(1 / 2 : ℝ))) (Ioc 0 ℓ) :=
        fun τ hτ => (Real.continuousAt_rpow_const _ _ (Or.inl hτ.1.ne')).continuousWithinAt
      exact ((continuousOn_const.mul hp1).mul hIc).add (hp2.mul hRc)
    have hMIoc : ContinuousOn (gtCtAb2M q) (Ioc 0 ℓ) :=
      hform.congr fun τ hτ => (hpos τ hτ).2
    intro τ hτ
    rcases hτ.1.eq_or_lt with h0 | hτ0
    · subst h0
      rw [ContinuousWithinAt, hM0, tendsto_iff_norm_sub_tendsto_zero]
      have hpow : Tendsto (fun τ : ℝ => Ca * S * τ ^ β) (𝓝[Icc 0 ℓ] 0) (𝓝 0) := by
        have hc : Continuous fun τ : ℝ => Ca * S * τ ^ β :=
          continuous_const.mul (Real.continuous_rpow_const hβ.le)
        have : Tendsto (fun τ : ℝ => Ca * S * τ ^ β) (𝓝[Icc 0 ℓ] 0)
            (𝓝 (Ca * S * (0 : ℝ) ^ β)) := (hc.tendsto 0).mono_left nhdsWithin_le_nhds
        simpa [Real.zero_rpow hβ.ne'] using this
      refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hpow
      filter_upwards [self_mem_nhdsWithin] with y hy
      exact hvert y hy
    · have hnhds : Ioc 0 ℓ ∈ 𝓝[Icc 0 ℓ] τ :=
        mem_nhdsWithin.2 ⟨Ioi 0, isOpen_Ioi, hτ0, fun y hy => ⟨hy.1, hy.2.2⟩⟩
      exact (hMIoc τ ⟨hτ0, hτ.2⟩).mono_of_mem_nhdsWithin hnhds
  -- `F ∈ C²`
  have hF'C1 : ContDiffOn ℝ 1 F' (Icc 0 ℓ) := by
    rw [show (1 : WithTop ℕ∞) = 0 + 1 by norm_num, contDiffOn_succ_iff_derivWithin hU]
    refine ⟨fun τ hτ => (hderiv τ hτ).differentiableWithinAt, by simp, ?_⟩
    rw [contDiffOn_zero]
    exact hMc.congr fun τ hτ => hF2 τ hτ
  have hC2 : ContDiffOn ℝ 2 F (Icc 0 ℓ) := by
    rw [show (2 : WithTop ℕ∞) = 1 + 1 by norm_num, contDiffOn_succ_iff_derivWithin hU]
    exact ⟨hF1.differentiableOn (by norm_num), by simp, hF'C1⟩
  have hF2' : ∀ τ ∈ Icc 0 ℓ, iteratedDerivWithin 2 F (Icc 0 ℓ) τ = gtCtAb2M q τ :=
    fun τ hτ => by rw [hit2, hF2 τ hτ]
  refine ⟨hC2, hF2', fun τ hτ => by rw [hF2' τ hτ]; exact hvert τ hτ, ?_⟩
  -- the `C²` bound
  set M := ckNorm 2 ℓ f
  have hM : 0 ≤ M := ckNorm_nonneg
  have hf0 : ∀ x ∈ Icc 0 ℓ, |f x| ≤ M := fun x hx => by
    have := abs_le_ckNorm (j := 0) hf.1 (by norm_num) hx
    simpa using this
  have hf1 : ∀ x ∈ Icc 0 ℓ, |derivWithin f (Icc 0 ℓ) x| ≤ M := fun x hx => by
    have := abs_le_ckNorm (j := 1) hf.1 (by norm_num) hx
    rwa [iteratedDerivWithin_one] at this
  have hq2 : derivWithin (derivWithin f (Icc 0 ℓ)) (Icc 0 ℓ) = q := by
    funext x
    rw [hqdef, iteratedDerivWithin_succ, show iteratedDerivWithin 1 f (Icc 0 ℓ) =
      derivWithin f (Icc 0 ℓ) from iteratedDerivWithin_one]
  have hf2 : ∀ x ∈ Icc 0 ℓ, |derivWithin (derivWithin f (Icc 0 ℓ)) (Icc 0 ℓ) x| ≤ M :=
    fun x hx => by rw [hq2]; exact abs_le_ckNorm (j := 2) hf.1 le_rfl hx
  have hC0 := (gtCtAb2_supBounds hℓ hℓ1 f).1 (hf.1.of_le (by norm_num)) M hf0 hf1
  have hCF1 := hF1bd M hf0 hf1 hf2
  have hCaS : 0 ≤ Ca * S := mul_nonneg hCa hS
  refine ckNorm_le (by positivity) (fun j hj τ hτ => ?_)
  interval_cases j
  · rw [iteratedDerivWithin_zero]
    have := hC0 τ hτ
    linarith
  · rw [hit1]
    have := hCF1 τ hτ
    linarith
  · rw [hF2' τ hτ]
    have h1 := hvert τ hτ
    have hq0 : |q 0| ≤ M := abs_le_ckNorm (j := 2) hf.1 le_rfl ⟨le_rfl, hℓ.le⟩
    have hτβ : τ ^ β ≤ 1 := Real.rpow_le_one hτ.1 (hτ.2.trans hℓ1) hβ.le
    have h2 : Ca * S * τ ^ β ≤ Ca * S := by
      calc Ca * S * τ ^ β ≤ Ca * S * 1 := by gcongr
        _ = Ca * S := mul_one _
    have h3 : |gtCtAb2M q τ| ≤ |(8 / 3) * q 0| + Ca * S * τ ^ β := by
      have := abs_sub_abs_le_abs_sub (gtCtAb2M q τ) ((8 / 3) * q 0)
      linarith
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 8 / 3)] at h3
    linarith

end CriticalCollapse.Flat
