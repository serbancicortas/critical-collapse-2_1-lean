module

public import CriticalCollapse.Proofs.BnChainD.CommonRadius
public import CriticalCollapse.Proofs.BnChainC.Family
public import CriticalCollapse.Model.IsMaximalDevelopment

@[expose] public section

set_option autoImplicit false

namespace CriticalCollapse.BnChainD

open Set Filter Topology YClass

/-- Graph node BN-THM, fixed-cone quantifier closure
: retain both existence and
universality from the complete BN-13 conclusion, with the radial
cutoff chosen from the background before epsilon and lambda.
The source family/cutoff instantiation is left explicit. -/
theorem bnThm_at_fixed_cone_of_inputs {Λ uIn Vflat εFam : ℝ}
    {rBg : ℝ × ℝ → ℝ} {family : ℝ → ℝ → ℝ} (hε : 0 < εFam)
    (hBn13 : ∀ lam ∈ Ioo (-εFam) 0,
      (∃ (D : Set (ℝ × ℝ)) (Ω r φ : ℝ × ℝ → ℝ),
        IsMaximalDevelopment 3 Λ (rBg (uIn,Vflat)) (family lam) D Ω r φ) ∧
      ∀ (D : Set (ℝ × ℝ)) (Ω r φ : ℝ × ℝ → ℝ),
        IsMaximalDevelopment 3 Λ (rBg (uIn,Vflat)) (family lam) D Ω r φ →
          D = domainOfDependence (rBg (uIn,Vflat))) :
    ∃ ε > 0, ∃ rIn, rIn = rBg (uIn,Vflat) ∧
      ∀ lam ∈ Ioo (-ε) 0,
        (∃ (D : Set (ℝ × ℝ)) (Ω r φ : ℝ × ℝ → ℝ),
          IsMaximalDevelopment 3 Λ rIn (family lam) D Ω r φ) ∧
        ∀ (D : Set (ℝ × ℝ)) (Ω r φ : ℝ × ℝ → ℝ),
          IsMaximalDevelopment 3 Λ rIn (family lam) D Ω r φ →
            D = domainOfDependence rIn := by
  exact ⟨εFam,hε,rBg (uIn,Vflat),rfl,hBn13⟩

/-- Graph node BN-19, the source lambda=-epsilon assignment
: the parameter change
preserves the C² limit at every strictly negative family member.
Only the complete BN-19 epsilon-continuity conclusion is assumed. -/
theorem bn19_negative_parameter_of_inputs {rIn εFam : ℝ}
    {family : ℝ → ℝ → ℝ}
    (hBn19 : ∀ ε₀ ∈ Ioo 0 εFam,
      Tendsto (fun ε => ckNorm 2 rIn (family (-ε)-family (-ε₀)))
        (𝓝[Ioo 0 εFam] ε₀) (𝓝 0)) {lam₀ : ℝ}
    (hlam₀ : lam₀ ∈ Ioo (-εFam) 0) :
    Tendsto (fun lam => ckNorm 2 rIn (family lam-family lam₀))
      (𝓝[Ioc (-εFam) 0] lam₀) (𝓝 0) := by
  have hε₀ : -lam₀ ∈ Ioo 0 εFam := ⟨by linarith [hlam₀.2],by linarith [hlam₀.1]⟩
  have hneg : Tendsto (fun lam : ℝ => -lam)
      (𝓝[Ioc (-εFam) 0] lam₀) (𝓝[Ioo 0 εFam] (-lam₀)) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨continuous_neg.continuousAt.tendsto.mono_left nhdsWithin_le_nhds,?_⟩
    filter_upwards [self_mem_nhdsWithin,
      (eventually_lt_nhds hlam₀.2).filter_mono nhdsWithin_le_nhds] with lam hlam hneg
    exact ⟨by linarith,by linarith [hlam.1]⟩
  simpa only [neg_neg,Function.comp_def] using (hBn19 (-lam₀) hε₀).comp hneg

/-- Graph node BN-REG, assembly at the fixed background cone
: every nonpositive member
is classically C³, the C³ bound holds for every parameter, and all
within-interval derivatives through order two are continuous at
every negative parameter and from the left at zero. Each named
open predecessor hypothesis retains its full analytic conclusion.
Positive cutoffs and the actual source family are still to be
instantiated from BN-DEF/BN-10 at each cone. -/
theorem bnReg_at_fixed_cone_of_inputs {rIn εFam : ℝ} (hrIn : 0 < rIn)
    {family : ℝ → ℝ → ℝ}
    (hBn14 : ∀ lam ∈ Ioc (-εFam) 0, ContDiffOn ℝ 3 (family lam) (Icc 0 rIn))
    (hBn15 : ∃ M : ℝ, ∀ lam ∈ Ioc (-εFam) 0, ckNorm 3 rIn (family lam) ≤ M)
    (hBn16 : ∃ C : ℝ, 0 ≤ C ∧ ∀ ε ∈ Ioo 0 εFam,
      ∀ i ≤ 2, ∀ ρ ∈ Icc 0 rIn,
        |iteratedDerivWithin i (family (-ε)) (Icc 0 rIn) ρ-
          iteratedDerivWithin i (family 0) (Icc 0 rIn) ρ| ≤ C*ε)
    (hBn19 : ∀ ε₀ ∈ Ioo 0 εFam,
      Tendsto (fun ε => ckNorm 2 rIn (family (-ε)-family (-ε₀)))
        (𝓝[Ioo 0 εFam] ε₀) (𝓝 0)) :
    (∀ lam ∈ Ioc (-εFam) 0, ContDiffOn ℝ 3 (family lam) (Icc 0 rIn)) ∧
    (∃ M : ℝ, ∀ lam ∈ Ioc (-εFam) 0, ckNorm 3 rIn (family lam) ≤ M) ∧
    (∀ i ≤ 2, ∀ lam₀ ∈ Ioc (-εFam) 0,
      TendstoUniformlyOn (fun lam => iteratedDerivWithin i (family lam) (Icc 0 rIn))
        (iteratedDerivWithin i (family lam₀) (Icc 0 rIn))
        (𝓝[Ioc (-εFam) 0] lam₀) (Icc 0 rIn)) := by
  refine ⟨hBn14,hBn15,?_⟩
  intro i hi lam₀ hlam₀
  rw [Metric.tendstoUniformlyOn_iff]
  intro δ hδ
  by_cases hz : lam₀=0
  · subst lam₀
    obtain ⟨C,_,hC⟩ := hBn16
    have hlim : Tendsto (fun lam : ℝ => C*(-lam))
        (𝓝[Ioc (-εFam) 0] 0) (𝓝 0) := by
      have hh : ContinuousAt (fun lam : ℝ => C*(-lam)) 0 := by fun_prop
      simpa using hh.tendsto.mono_left nhdsWithin_le_nhds
    filter_upwards [self_mem_nhdsWithin,hlim.eventually (eventually_lt_nhds hδ)]
      with lam hlam hsmall ρ hρ
    rw [Real.dist_eq,abs_sub_comm]
    by_cases hlz : lam=0
    · simp only [hlz,sub_self,abs_zero]
      exact hδ
    · have hε : -lam ∈ Ioo 0 εFam :=
        ⟨neg_pos.mpr (lt_of_le_of_ne hlam.2 hlz),by linarith [hlam.1]⟩
      have hb := hC (-lam) hε i hi ρ hρ
      simpa only [neg_neg] using hb.trans_lt hsmall
  · have hn : lam₀ ∈ Ioo (-εFam) 0 := ⟨hlam₀.1,lt_of_le_of_ne hlam₀.2 hz⟩
    have hnorm := bn19_negative_parameter_of_inputs hBn19 hn
    filter_upwards [self_mem_nhdsWithin,hnorm.eventually (eventually_lt_nhds hδ)]
      with lam hlam hsmall ρ hρ
    have hf := (hBn14 lam hlam).of_le (by norm_num : (2:WithTop ℕ∞) ≤ 3)
    have hg := (hBn14 lam₀ hlam₀).of_le (by norm_num : (2:WithTop ℕ∞) ≤ 3)
    have hb := abs_le_ckNorm (hf.sub hg) hi hρ
    change |iteratedDerivWithin i (family lam-family lam₀) (Icc 0 rIn) ρ| ≤
      ckNorm 2 rIn (family lam-family lam₀) at hb
    rw [iteratedDerivWithin_sub hρ (uniqueDiffOn_Icc hrIn)
      ((hf.of_le (by exact_mod_cast hi)) ρ hρ)
      ((hg.of_le (by exact_mod_cast hi)) ρ hρ)] at hb
    rw [Real.dist_eq,abs_sub_comm]
    exact hb.trans_lt hsmall

end CriticalCollapse.BnChainD
