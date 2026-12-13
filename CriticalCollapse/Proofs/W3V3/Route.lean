module

public import CriticalCollapse.Proofs.W3V3.ErrorSuprema
public import CriticalCollapse.Proofs.W3V3.Picard

@[expose] public section

namespace CriticalCollapse.W3V3

open Set MeasureTheory intervalIntegral Filter Topology

/-- The C⁰ norm of a on K in. The zero insertion is
irrelevant on the nonempty box and gives the standard nonnegative convention. -/
noncomputable def coefficientNorm {U lo hi : ℝ} (B : VolterraBox U lo hi) : ℝ :=
  nonnegativeSup (Icc 0 U ×ˢ Icc lo hi) (fun p => |B.a p|)

/-- Graph node MG-W3V#dv3phi/route-difference-quotients:
the coefficient's C⁰ norm is nonnegative and bounds its value everywhere on K. -/
theorem coefficientNorm_bounds {U lo hi : ℝ} (B : VolterraBox U lo hi) :
    0 ≤ coefficientNorm B ∧ ∀ p ∈ Icc 0 U ×ˢ Icc lo hi, |B.a p| ≤ coefficientNorm B := by
  have hb := bddAbove_insert_image (isCompact_Icc.prod isCompact_Icc) B.a_reg.continuousOn.abs
  exact ⟨nonnegativeSup_nonneg hb, fun _ hp => le_nonnegativeSup hb hp⟩

/-- Graph node MG-W3V#dv3phi/route-difference-quotients:
the exact source εₕ tends to zero as h tends to zero through nonzero steps. -/
theorem sourceEpsilon_tendsto {U lo hi : ℝ} (B : VolterraBox U lo hi)
    {W : ℝ × ℝ → ℝ} (hW : ContinuousOn W (Icc 0 U ×ˢ Icc lo hi)) (v₁ h₀ : ℝ) :
    Tendsto (sourceEpsilon B W v₁ h₀) (𝓝[≠] 0) (𝓝 0) := by
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  obtain ⟨δ,hδ,hd⟩ := sourceEpsilon_tendsto_zero B hW v₁ h₀ ε hε
  refine ⟨δ,hδ,?_⟩
  intro h hh hsmall
  have hn := sourceEpsilon_nonneg B hW v₁ h₀ h
  have hne : h ≠ 0 := by simpa using hh
  simpa [Real.dist_eq, abs_of_nonneg hn] using hd h hne (by simpa [Real.dist_eq] using hsmall)

/-- Graph node MG-W3V#dv3phi/route-difference-quotients:
Gronwall and εₕ→0 give uniform convergence of DₕZ to the exact continuous W
on K′, for steps remaining in K, including one-sided steps at its upper edge. -/
theorem differenceQuotient_uniform_convergence {U lo hi : ℝ} (B : VolterraBox U lo hi)
    {W : ℝ × ℝ → ℝ} (hW : satisfiesDifferenceQuotientLimitEquation B W) (v₁ h₀ : ℝ) :
    ∀ ε > 0, ∃ δ > 0, ∀ h, h ≠ 0 → |h| < δ →
      ∀ u ∈ Icc 0 U, ∀ v ∈ Icc lo hi ∩ Icc (v₁-h₀/2) (v₁+h₀/2),
        v+h ∈ Icc lo hi → |differenceQuotient B.Z h (u,v)-W (u,v)| < ε := by
  intro ε hε
  have hC : 0 < Real.exp (coefficientNorm B*U) := Real.exp_pos _
  obtain ⟨δ,hδ,hd⟩ := sourceEpsilon_tendsto_zero B hW.1 v₁ h₀
    (ε/Real.exp (coefficientNorm B*U)) (div_pos hε hC)
  refine ⟨δ,hδ,?_⟩
  intro h hh hsmall u hu v hv hvh
  have hva : v ∈ admissibleParameters lo hi v₁ h₀ h := by
    refine ⟨hv,?_,?_⟩ <;> linarith [hvh.1,hvh.2]
  obtain ⟨hM,hMa⟩ := coefficientNorm_bounds B
  have hb := (sourceEpsilon_error_bound B hW hM hMa v₁ h₀ hh hva).2 u hu
  have hs := hd h hh hsmall
  have hm := (lt_div_iff₀ hC).mp hs
  exact hb.trans_lt hm

/-- Graph node MG-W3V#dv3phi/route-difference-quotients:
the uniform quotient limit supplies the within-interval v derivative of Z,
including both closed parameter endpoints. -/
theorem hasDerivWithinAt_Z_parameter {U lo hi : ℝ} (B : VolterraBox U lo hi)
    {W : ℝ × ℝ → ℝ} (hW : satisfiesDifferenceQuotientLimitEquation B W)
    {u v : ℝ} (hu : u ∈ Icc 0 U) (hv : v ∈ Icc lo hi) :
    HasDerivWithinAt (fun x => B.Z (u,x)) (W (u,v)) (Icc lo hi) v := by
  rw [hasDerivWithinAt_iff_tendsto_slope, Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  obtain ⟨δ,hδ,hd⟩ := differenceQuotient_uniform_convergence B hW v 1 ε hε
  refine ⟨δ,hδ,?_⟩
  intro x hx hsmall
  have hne : x-v ≠ 0 := sub_ne_zero.mpr (by simpa using hx.2)
  have hdist : |x-v| < δ := by simpa [Real.dist_eq] using hsmall
  have hvinner : v ∈ Icc lo hi ∩ Icc (v-1/2) (v+1/2) := by
    refine ⟨hv,?_,?_⟩ <;> linarith
  have hxh : v+(x-v) = x := by ring
  have hb := hd (x-v) hne hdist u hu v hvinner (by simpa [hxh] using hx.1)
  simpa [Real.dist_eq, slope_def_field, differenceQuotient, hxh] using hb

/-- Graph node EXT:linear-volterra-param, used for MG-W3V at and L1102: a continuous W with the stated within-time derivative
is C¹ on every closed time slice, including the endpoints. -/
theorem contDiffOn_W_time {U lo hi : ℝ} (B : VolterraBox U lo hi)
    {W : ℝ × ℝ → ℝ} (hW : ContinuousOn W (Icc 0 U ×ˢ Icc lo hi))
    (hWd : ∀ u ∈ Icc 0 U, ∀ v ∈ Icc lo hi,
      HasDerivWithinAt (fun s => W (s,v))
        (B.a (u,v)*W (u,v)+limitForcing B (u,v)) (Icc 0 U) u)
    {v : ℝ} (hv : v ∈ Icc lo hi) : ContDiffOn ℝ 1 (fun s => W (s,v)) (Icc 0 U) := by
  rw [contDiffOn_one_iff_derivWithin (uniqueDiffOn_Icc B.u₁_positive)]
  refine ⟨fun u hu => (hWd u hu v hv).differentiableWithinAt, ?_⟩
  have hc := ((continuousOn_box_slice B.a_reg.continuousOn hv).mul
    (continuousOn_box_slice hW hv)).add
      (continuousOn_box_slice (continuousOn_limitForcing B) hv)
  apply hc.congr
  intro u hu
  exact (hWd u hu v hv).derivWithin (uniqueDiffOn_Icc B.u₁_positive u hu)

/-- Graph node MG-W3V#dv3phi/route-difference-quotients:
Picard iteration for the source's exact W equation converges uniformly on the
full closed box to W. -/
theorem limitEquation_picard_convergence {U lo hi : ℝ} (B : VolterraBox U lo hi)
    {W : ℝ × ℝ → ℝ} (hW : satisfiesDifferenceQuotientLimitEquation B W) :
    ∀ ε > 0, ∀ᶠ n : ℕ in atTop, ∀ u ∈ Icc 0 U, ∀ v ∈ Icc lo hi,
      |picardIterate B.a (limitForcing B) (derivWithin B.z0 (Icc lo hi)) n (u,v)-W (u,v)| < ε := by
  apply picardIterate_uniform_on_closedBox B.u₁_positive.le B.v_bounds.le
    B.a_reg.continuousOn (continuousOn_limitForcing B)
    (B.z0_reg.continuousOn_derivWithin (uniqueDiffOn_Icc B.v_bounds) le_rfl) hW.1
  intro u hu v hv
  simpa only [limitForcing, add_assoc] using hW.2 u hu v hv

/-- Graph node MG-W3V#dv3phi/route-difference-quotients:
full difference-quotient route, from (V) and its source regularity. Constructs W
with the exact equation on the full closed K, proves the source exponential
error bound and εₕ→0, and concludes uniform quotient convergence and the
one-sided parameter derivative. No solution or error inequality is a premise. -/
theorem mgW3vDv3phiRouteDifferenceQuotients {U lo hi : ℝ} (B : VolterraBox U lo hi) :
    ∃ W : ℝ × ℝ → ℝ, satisfiesDifferenceQuotientLimitEquation B W ∧
      (∀ u ∈ Icc 0 U, ∀ v ∈ Icc lo hi,
        HasDerivWithinAt (fun s => W (s,v))
          (B.a (u,v)*W (u,v)+limitForcing B (u,v)) (Icc 0 U) u) ∧
      (∀ v ∈ Icc lo hi, ContDiffOn ℝ 1 (fun s => W (s,v)) (Icc 0 U)) ∧
      (∀ V, satisfiesDifferenceQuotientLimitEquation B V →
        EqOn V W (Icc 0 U ×ˢ Icc lo hi)) ∧
      (∀ ε > 0, ∀ᶠ n : ℕ in atTop, ∀ u ∈ Icc 0 U, ∀ v ∈ Icc lo hi,
        |picardIterate B.a (limitForcing B) (derivWithin B.z0 (Icc lo hi)) n (u,v)-W (u,v)| < ε) ∧
      (∀ v₁ h₀, Tendsto (sourceEpsilon B W v₁ h₀) (𝓝[≠] 0) (𝓝 0)) ∧
      (∀ v₁ h₀ h, h ≠ 0 → ∀ u ∈ Icc 0 U,
        ∀ v ∈ admissibleParameters lo hi v₁ h₀ h,
          |differenceQuotient B.Z h (u,v)-W (u,v)| ≤
            sourceEpsilon B W v₁ h₀ h * Real.exp (coefficientNorm B*U)) ∧
      (∀ v₁ h₀, ∀ ε > 0, ∃ δ > 0, ∀ h, h ≠ 0 → |h| < δ →
        ∀ u ∈ Icc 0 U, ∀ v ∈ Icc lo hi ∩ Icc (v₁-h₀/2) (v₁+h₀/2),
          v+h ∈ Icc lo hi → |differenceQuotient B.Z h (u,v)-W (u,v)| < ε) ∧
      ∀ u ∈ Icc 0 U, ∀ v ∈ Icc lo hi,
        HasDerivWithinAt (fun x => B.Z (u,x)) (W (u,v)) (Icc lo hi) v := by
  obtain ⟨W,hW,hWd,hWu⟩ := mgW3v_dv3phi_exists_limitEquation B
  refine ⟨W,hW,hWd,?_,hWu,limitEquation_picard_convergence B hW,?_,?_,?_,?_⟩
  · exact fun v hv => contDiffOn_W_time B hW.1 hWd hv
  · exact fun v₁ h₀ => sourceEpsilon_tendsto B hW.1 v₁ h₀
  · intro v₁ h₀ h hh u hu v hv
    obtain ⟨hM,hMa⟩ := coefficientNorm_bounds B
    exact (sourceEpsilon_error_bound B hW hM hMa v₁ h₀ hh hv).2 u hu
  · exact fun v₁ h₀ => differenceQuotient_uniform_convergence B hW v₁ h₀
  · exact fun u hu v hv => hasDerivWithinAt_Z_parameter B hW hu hv

end CriticalCollapse.W3V3
