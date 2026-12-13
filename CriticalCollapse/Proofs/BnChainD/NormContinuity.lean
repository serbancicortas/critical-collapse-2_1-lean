module

public import CriticalCollapse.Proofs.BnChainD.Family
public import CriticalCollapse.Proofs.BnChainD.Identification

@[expose] public section

set_option autoImplicit false

namespace CriticalCollapse.BnChainD

open Set Filter Topology YClass

/-- Graph node BN-19: sequential
C2 norm convergence for sequences in the source compact parameter
window implies the actual epsilon-parameter C2 norm limit. A sequence
need only enter that window eventually; no early-index assumption on
an arbitrary test sequence is introduced. -/
theorem bn19_norm_continuity {εFam ε₀ rIn : ℝ}
    (hε₀ : ε₀ ∈ Ioo 0 εFam) {d : ℝ → ℝ → ℝ}
    (hseq : ∀ ε : ℕ → ℝ,
      (∀ n, ε n ∈ Icc (ε₀/2) ((ε₀+εFam)/2)) →
      Tendsto ε atTop (𝓝 ε₀) →
      Tendsto (fun n => ckNorm 2 rIn (d (ε n)-d ε₀)) atTop (𝓝 0)) :
    Tendsto (fun ε => ckNorm 2 rIn (d ε-d ε₀)) (𝓝[Ioo 0 εFam] ε₀) (𝓝 0) := by
  apply Filter.tendsto_of_subseq_tendsto
  intro ε hε
  have hlim := (tendsto_nhdsWithin_iff.mp hε).1
  have hlo : ε₀/2 < ε₀ := by linarith [hε₀.1]
  have hhi : ε₀ < (ε₀+εFam)/2 := by linarith [hε₀.2]
  have hevent : ∀ᶠ n in atTop, ε n ∈ Icc (ε₀/2) ((ε₀+εFam)/2) := by
    filter_upwards [hlim.eventually (eventually_gt_nhds hlo),
      hlim.eventually (eventually_lt_nhds hhi)] with n hn hn'
    exact ⟨hn.le,hn'.le⟩
  obtain ⟨N,hN⟩ := eventually_atTop.mp hevent
  refine ⟨fun n => n+N,?_⟩
  exact hseq (fun n => ε (n+N)) (fun n => hN _ (by omega))
    (hlim.comp (tendsto_add_atTop_nat N))

/-- Graph node BN-REG: assemble the
three source clauses with literal C2 norm continuity at EVERY
nonpositive parameter, including the left endpoint limit at zero.
Each named predecessor contains its entire analytic conclusion. -/
theorem bnReg_norm_at_fixed_cone_of_inputs {rIn εFam : ℝ} (hrIn : 0 < rIn)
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
    ∀ lam₀ ∈ Ioc (-εFam) 0,
      Tendsto (fun lam => ckNorm 2 rIn (family lam-family lam₀))
        (𝓝[Ioc (-εFam) 0] lam₀) (𝓝 0) := by
  refine ⟨hBn14,hBn15,?_⟩
  intro lam₀ hlam₀
  by_cases hz : lam₀=0
  · subst lam₀
    obtain ⟨C,hC,hbound⟩ := hBn16
    apply squeeze_zero' (Eventually.of_forall (fun _ => ckNorm_nonneg))
      (g := fun lam => C*(-lam))
    · filter_upwards [self_mem_nhdsWithin] with lam hlam
      have h0 : (0:ℝ) ∈ Ioc (-εFam) 0 := ⟨hlam₀.1,le_rfl⟩
      by_cases hlz : lam=0
      · subst lam
        simp only [sub_self,neg_zero,mul_zero]
        apply ckNorm_le le_rfl
        intro j hj ρ hρ
        simp
      · have hε : -lam ∈ Ioo 0 εFam :=
          ⟨by exact neg_pos.mpr (lt_of_le_of_ne hlam.2 hlz),by linarith [hlam.1]⟩
        have he := bn16_ckNorm_bound hε.1.le hC hrIn
          ((hBn14 lam hlam).of_le (by norm_num))
          ((hBn14 0 h0).of_le (by norm_num))
          (by simpa only [neg_neg] using hbound (-lam) hε)
        exact he
    · have hh : ContinuousAt (fun lam : ℝ => C*(-lam)) 0 := by fun_prop
      simpa using hh.tendsto.mono_left nhdsWithin_le_nhds
  · exact bn19_negative_parameter_of_inputs hBn19
      ⟨hlam₀.1,lt_of_le_of_ne hlam₀.2 hz⟩

end CriticalCollapse.BnChainD
