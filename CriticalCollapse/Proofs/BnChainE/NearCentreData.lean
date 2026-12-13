module

public import CriticalCollapse.Proofs.BnChainE.TopData
public import CriticalCollapse.Proofs.BnChainD.UniformAlgebra

@[expose] public section

namespace CriticalCollapse.BnChainE

open Set Filter Topology

/-- Graph node BND-NC, translated centre-data convergence
: amplitude convergence and vanishing
translation give convergence of the actual within-interval jets,
without differentiating the parameter or adding a higher derivative. -/
theorem bndNc_translated_data_jets
    {a b margin ε₀ : ℝ} {εn s : ℕ → ℝ} {f : ℝ → ℝ}
    (hab : a < b) (hm : 0 < margin)
    (hf : ContDiffOn ℝ 2 f (Icc (a-margin) (b+margin)))
    (hε : Tendsto εn atTop (𝓝 ε₀)) (hs : Tendsto s atTop (𝓝 0)) :
    ∀ j : ℕ, j ≤ 2 → TendstoUniformlyOn
      (fun n => iteratedDerivWithin j (fun u => (1-εn n)*f (u+s n)) (Icc a b))
      (iteratedDerivWithin j (fun u => (1-ε₀)*f u) (Icc a b)) atTop (Icc a b) := by
  let I := Icc a b
  let S := Icc (a-margin) (b+margin)
  have hS : a-margin < b+margin := by linarith
  have hm0 : MapsTo (fun u : ℝ => u+(0 : ℝ)) I S :=
    fun _ h => ⟨by dsimp [I] at h; dsimp [S]; linarith [h.1],
      by dsimp [I] at h; dsimp [S]; linarith [h.2]⟩
  have hmoves : ∀ᶠ n in atTop, MapsTo (fun u => u+s n) I S := by
    filter_upwards [Metric.tendsto_nhds.mp hs margin hm] with n hn u hu
    have hn' : |s n| < margin := by simpa only [Real.dist_eq,sub_zero] using hn
    have hns := abs_lt.mp hn'
    exact ⟨by dsimp [I] at hu; dsimp [S]; linarith [hu.1,hns.1],
      by dsimp [I] at hu; dsimp [S]; linarith [hu.2,hns.2]⟩
  intro j hj
  have hfj : ContinuousOn (iteratedDerivWithin j f S) S :=
    hf.continuousOn_iteratedDerivWithin (by exact_mod_cast hj) (uniqueDiffOn_Icc hS)
  have huc := isCompact_Icc.uniformContinuousOn_of_continuous hfj
  have hmove : TendstoUniformlyOn
      (fun n u => iteratedDerivWithin j f S (u+s n))
      (fun u => iteratedDerivWithin j f S u) atTop I := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro η hη
    obtain ⟨κ,hκ,hκmod⟩ := Metric.uniformContinuousOn_iff.mp huc η hη
    filter_upwards [hmoves,Metric.tendsto_nhds.mp hs κ hκ] with n hn hsn u hu
    apply hκmod u (by simpa only [add_zero] using hm0 hu) (u+s n) (hn hu)
    simpa only [Real.dist_eq,sub_zero,show u-(u+s n) = -s n by ring,abs_neg] using hsn
  obtain ⟨B,hB⟩ := isCompact_Icc.exists_bound_of_continuousOn hfj
  let M := max B 0
  have hM : 0 ≤ M := le_max_right _ _
  have hlimbound : ∀ u ∈ I, |iteratedDerivWithin j f S u| ≤ M := by
    intro u hu
    simpa only [Real.norm_eq_abs] using
      (hB u (by simpa only [add_zero] using hm0 hu)).trans (le_max_left B 0)
  have hamp : Tendsto (fun n => 1-εn n) atTop (𝓝 (1-ε₀)) := tendsto_const_nhds.sub hε
  have hprod := BnChainD.bnc07_uniform_product (abs_nonneg (1-ε₀)) hM
    (fun _ _ => le_rfl) hlimbound (hamp.tendstoUniformlyOn_const I) hmove
  apply (hprod.congr ?_).congr_right ?_
  · filter_upwards [hmoves] with n hn u hu
    rw [iteratedDerivWithin_const_mul_field,
      topData_translated_jet hab (hf.of_le (by exact_mod_cast hj)) hn hu]
  · intro u hu
    rw [iteratedDerivWithin_const_mul_field]
    have hzero := topData_translated_jet hab (hf.of_le (by exact_mod_cast hj)) hm0 hu
    simpa only [add_zero] using congrArg (fun x => (1-ε₀)*x) hzero.symm

/-- Graph node BND-NC, actual logarithmic centre data
: on each fixed compact negative
centre interval, the translated data (1-epsilon)a0(u+s_k) converge
in every jet needed by GT-CT-14. The shifts are the actual u_epsilon
differences. This discharges the centre-data convergence step;
the near-centre solution comparison is still a separate step. -/
theorem bndNc_logarithmic_data
    {a b q ε₀ : ℝ} {εn : ℕ → ℝ}
    (hab : a < b) (hb : b < 0) (hε₀ : 0 < ε₀)
    (hε : Tendsto εn atTop (𝓝 ε₀)) :
    ∀ j : ℕ, j ≤ 2 → TendstoUniformlyOn
      (fun n => iteratedDerivWithin j
        (fun u => (1-εn n)*(-q*Real.log (-(u+(Elem.uEps (εn n)-Elem.uEps ε₀))))) (Icc a b))
      (iteratedDerivWithin j (fun u => (1-ε₀)*(-q*Real.log (-u))) (Icc a b)) atTop (Icc a b) := by
  have hu : Tendsto (fun n => Elem.uEps (εn n)-Elem.uEps ε₀) atTop (𝓝 0) := by
    simpa only [sub_self,Function.comp_def] using
      ((Elem.bn01_continuousOn.continuousAt (isOpen_Ioi.mem_nhds hε₀)).tendsto.comp hε).sub_const
        (Elem.uEps ε₀)
  apply bndNc_translated_data_jets hab (show 0 < -b/2 by linarith) (ε₀ := ε₀) (hε := hε)
  · apply contDiffOn_const.mul
    apply ContDiffOn.log (by fun_prop)
    intro u hu
    have hun : u < 0 := by linarith [hu.2]
    exact (neg_pos.mpr hun).ne'
  · exact hu

end CriticalCollapse.BnChainE
