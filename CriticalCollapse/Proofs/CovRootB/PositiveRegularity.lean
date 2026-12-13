module

public import CriticalCollapse.Proofs.CovRootB.Family
public import CriticalCollapse.Proofs.CovRootB.Epsilon
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

@[expose] public section
namespace CriticalCollapse.CovRootB
open Set Filter Topology

/-- Graph node COV-ROOT#family-regularity (BRANCH-POSITIVE L.194–197):
on the compact radial interval the first four within-domain jets have one
finite bound. This supplies the constants used in the positive branch. -/
theorem radialJets_bounded {rIn : ℝ} {f : ℝ → ℝ}
    (hrIn : 0 < rIn) (hf : ContDiffOn ℝ 3 f (Icc 0 rIn)) :
    ∃ M > 0, ∀ k ≤ 3, ∀ x ∈ Icc 0 rIn,
      |iteratedDerivWithin k f (Icc 0 rIn) x| ≤ M := by
  have hu := uniqueDiffOn_Icc hrIn
  have hc : ∀ k : ℕ, ∃ B : ℝ, ∀ x ∈ Icc 0 rIn,
      ‖iteratedDerivWithin (min k 3) f (Icc 0 rIn) x‖ ≤ B := by
    intro k
    exact isCompact_Icc.exists_bound_of_continuousOn
      (hf.continuousOn_iteratedDerivWithin (by exact_mod_cast min_le_right k 3) hu)
  choose B hB using hc
  refine ⟨1 + ∑ k ∈ Finset.range 4, |B k|, ?_, ?_⟩
  · positivity
  · intro k hk x hx
    have hm : k ∈ Finset.range 4 := Finset.mem_range.mpr (by omega)
    have hb := hB k x hx
    rw [min_eq_left hk, Real.norm_eq_abs] at hb
    have hs : |B k| ≤ ∑ j ∈ Finset.range 4, |B j| :=
      Finset.single_le_sum (fun j _ => abs_nonneg (B j)) hm
    linarith [le_abs_self (B k)]

/-- Graph node COV-ROOT#family-regularity (BP-REG, BRANCH-POSITIVE L.192–198):
the actual landed positive family has C3 members, a uniform bound for every
parameter, and uniform continuity of all jets through order three. The C3
Lipschitz estimate is stated with the same profile bound. No BP-REG input is
assumed: only B0-DATA and the source radial cutoff are used. -/
theorem positiveFamily_regularity {eps rIn rhoStar : ℝ} {phiZero : ℝ → ℝ}
    (_heps : 0 < eps) (hrho : 0 < rhoStar) (hcut : rhoStar < rIn)
    (hB0_DATA : ContDiffOn ℝ 3 phiZero (Icc 0 rIn)) :
    (∀ lam ∈ Ico 0 eps,
      ContDiffOn ℝ 3 (BpTheta2.family phiZero rhoStar lam) (Icc 0 rIn)) ∧
    (∃ M : ℝ, ∀ lam ∈ Ico 0 eps, ∀ k ≤ 3, ∀ x ∈ Icc 0 rIn,
      |iteratedDerivWithin k (BpTheta2.family phiZero rhoStar lam) (Icc 0 rIn) x| ≤ M) ∧
    (∀ k ≤ 3, ∀ lam₀ : ℝ,
      TendstoUniformlyOn
        (fun lam => iteratedDerivWithin k (BpTheta2.family phiZero rhoStar lam) (Icc 0 rIn))
        (iteratedDerivWithin k (BpTheta2.family phiZero rhoStar lam₀) (Icc 0 rIn))
        (𝓝 lam₀) (Icc 0 rIn)) ∧
    ∃ M > 0, ∀ lam lam₀ : ℝ, ∀ k ≤ 3, ∀ x ∈ Icc 0 rIn,
      |iteratedDerivWithin k (BpTheta2.family phiZero rhoStar lam) (Icc 0 rIn) x -
        iteratedDerivWithin k (BpTheta2.family phiZero rhoStar lam₀) (Icc 0 rIn) x| ≤
          |lam - lam₀| * M := by
  have hrIn : 0 < rIn := hrho.trans hcut
  have hu := uniqueDiffOn_Icc hrIn
  have hchi : ContDiffOn ℝ 3 (Chi.profile 5 rhoStar) (Icc 0 rIn) :=
    (Chi.profile_contDiffOn_p hrho hcut).of_le (by norm_num)
  obtain ⟨M0, _, hM0⟩ := radialJets_bounded hrIn hB0_DATA
  obtain ⟨MC, hMCpos, hMC⟩ := radialJets_bounded hrIn hchi
  have hjet : ∀ lam : ℝ, ∀ k ≤ 3, ∀ x ∈ Icc 0 rIn,
      iteratedDerivWithin k (BpTheta2.family phiZero rhoStar lam) (Icc 0 rIn) x =
        iteratedDerivWithin k phiZero (Icc 0 rIn) x +
          lam * iteratedDerivWithin k (Chi.profile 5 rhoStar) (Icc 0 rIn) x := by
    intro lam k hk x hx
    have h0 : ContDiffWithinAt ℝ k phiZero (Icc 0 rIn) x :=
      (hB0_DATA.of_le (by exact_mod_cast hk)) x hx
    have hC : ContDiffWithinAt ℝ k (Chi.profile 5 rhoStar) (Icc 0 rIn) x :=
      (hchi.of_le (by exact_mod_cast hk)) x hx
    unfold BpTheta2.family
    rw [iteratedDerivWithin_fun_add hx hu h0 (contDiffWithinAt_const.mul hC),
      iteratedDerivWithin_const_mul_field]
  have hlip : ∀ lam lam₀ : ℝ, ∀ k ≤ 3, ∀ x ∈ Icc 0 rIn,
      |iteratedDerivWithin k (BpTheta2.family phiZero rhoStar lam) (Icc 0 rIn) x -
        iteratedDerivWithin k (BpTheta2.family phiZero rhoStar lam₀) (Icc 0 rIn) x| ≤
          |lam - lam₀| * MC := by
    intro lam lam₀ k hk x hx
    rw [hjet lam k hk x hx, hjet lam₀ k hk x hx]
    calc
      _ = |lam - lam₀| * |iteratedDerivWithin k (Chi.profile 5 rhoStar) (Icc 0 rIn) x| := by
        rw [← abs_mul]
        congr 1
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (hMC k hk x hx) (abs_nonneg _)
  refine ⟨?_, ⟨M0 + eps * MC, ?_⟩, ?_, MC, hMCpos, hlip⟩
  · intro lam _
    exact hB0_DATA.add (contDiffOn_const.mul hchi)
  · intro lam hlam k hk x hx
    rw [hjet lam k hk x hx]
    calc
      _ ≤ |iteratedDerivWithin k phiZero (Icc 0 rIn) x| +
          |lam * iteratedDerivWithin k (Chi.profile 5 rhoStar) (Icc 0 rIn) x| := abs_add_le _ _
      _ ≤ M0 + eps * MC := by
        rw [abs_mul, abs_of_nonneg hlam.1]
        exact add_le_add (hM0 k hk x hx)
          (mul_le_mul hlam.2.le (hMC k hk x hx) (abs_nonneg _) (by positivity))
  · intro k hk lam₀
    apply Metric.tendstoUniformlyOn_iff.mpr
    intro δ hδ
    have ht : Tendsto (fun lam : ℝ => |lam₀ - lam| * MC) (𝓝 lam₀) (𝓝 0) := by
      simpa using (((continuous_const : Continuous (fun _ : ℝ => lam₀)).sub
        continuous_id).abs.mul_const MC).tendsto lam₀
    filter_upwards [(tendsto_order.mp ht).2 δ hδ] with lam hlam x hx
    rw [Real.dist_eq]
    exact (hlip lam₀ lam k hk x hx).trans_lt hlam

/-- Graph node COV-ROOT#family-regularity (COVERING L.196–198, L.339):
join the actual piecewise family using only the negative half's source
regularity conclusion. The positive half is proved from B0-DATA and BP-chi,
including the shared value at zero. -/
theorem covRoot_familyRegularity_fromNegative_of_inputs
    {eps rIn rhoStar : ℝ} (negativeDatum : ℝ → ℝ → ℝ) (phiZero : ℝ → ℝ)
    (heps : 0 < eps) (hrho : 0 < rhoStar) (hcut : rhoStar < rIn)
    (hB0_DATA : ContDiffOn ℝ 3 phiZero (Icc 0 rIn))
    (hBN_REG :
      (∀ lam ∈ Ioc (-eps) 0,
        ContDiffOn ℝ 3 (family negativeDatum phiZero rhoStar lam) (Icc 0 rIn)) ∧
      (∃ M : ℝ, ∀ lam ∈ Ioc (-eps) 0, ∀ k ≤ 3, ∀ x ∈ Icc 0 rIn,
        |iteratedDerivWithin k (family negativeDatum phiZero rhoStar lam) (Icc 0 rIn) x| ≤ M) ∧
      ∀ k ≤ 2, ∀ lam₀ ∈ Ioc (-eps) 0,
        TendstoUniformlyOn
          (fun lam => iteratedDerivWithin k (family negativeDatum phiZero rhoStar lam) (Icc 0 rIn))
          (iteratedDerivWithin k (family negativeDatum phiZero rhoStar lam₀) (Icc 0 rIn))
          (𝓝[Ioc (-eps) 0] lam₀) (Icc 0 rIn)) :
    DataFamilyRegularity eps rIn (family negativeDatum phiZero rhoStar) := by
  have hposEq : ∀ lam : ℝ, 0 ≤ lam →
      family negativeDatum phiZero rhoStar lam = BpTheta2.family phiZero rhoStar lam := by
    intro lam hlam
    funext x
    exact ite_eq_right (not_lt.mpr hlam)
  obtain ⟨hC1, ⟨M, hM⟩, hC3, _⟩ := positiveFamily_regularity heps hrho hcut hB0_DATA
  apply covRoot_familyRegularity_of_inputs heps hBN_REG
  refine ⟨?_, ⟨M, ?_⟩, ?_⟩
  · intro lam hlam
    rw [hposEq lam hlam.1]
    exact hC1 lam hlam
  · intro lam hlam k hk x hx
    rw [hposEq lam hlam.1]
    exact hM lam hlam k hk x hx
  · intro k hk lam₀ hlam₀ U hU
    have ht := hC3 k (by omega) lam₀ U hU
    filter_upwards [ht.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin]
      with lam hlim hlam
    rw [hposEq lam hlam.1, hposEq lam₀ hlam₀.1]
    exact hlim

end CriticalCollapse.CovRootB
