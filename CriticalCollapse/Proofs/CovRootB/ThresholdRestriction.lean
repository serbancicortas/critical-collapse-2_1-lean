module

public import CriticalCollapse.Proofs.CovRootB.PositiveRegularity
public import CriticalCollapse.Proofs.CovRootB.EpsilonAssembly

@[expose] public section
namespace CriticalCollapse.CovRootB
open Set Filter Topology

/-- Graph node COV-EPS (BNASM-CLOSE A11): finitely many positive regional,
BD, P66 and strip cutoffs have a positive common threshold. Every previously
valid threshold is retained; no background or eta is changed. -/
theorem covEps_finiteRestrictions {ι : Type*} (cutoffs : Finset ι)
    (threshold : ι → ℝ) {old : ℝ} (hold : 0 < old)
    (hBN05 : ∀ i ∈ cutoffs, 0 < threshold i) :
    ∃ epsStar > 0, epsStar ≤ old ∧ ∀ i ∈ cutoffs, epsStar ≤ threshold i := by
  classical
  induction cutoffs using Finset.induction_on with
  | empty => exact ⟨old, hold, le_rfl, by simp⟩
  | @insert i s hi ih =>
    obtain ⟨e, he, heold, hecut⟩ := ih (fun j hj => hBN05 j (Finset.mem_insert_of_mem hj))
    refine ⟨min e (threshold i), lt_min he (hBN05 i (Finset.mem_insert_self i s)),
      (min_le_left _ _).trans heold, ?_⟩
    intro j hj
    rcases Finset.mem_insert.mp hj with rfl | hj
    · exact min_le_right _ _
    · exact (min_le_left _ _).trans (hecut j hj)

/-- Graph node COV-ROOT#family-regularity (COVERING L.185–200, L.339):
the entire BN regularity conclusion restricts to any smaller parameter
interval, including its relative continuity at zero and every negative
parameter. The radial interval and all within-domain jets are unchanged. -/
theorem covRoot_negativeRegularity_restrict {eps small rIn : ℝ}
    {phi : ℝ → ℝ → ℝ} (hle : small ≤ eps)
    (hBN_REG :
      (∀ lam ∈ Ioc (-eps) 0, ContDiffOn ℝ 3 (phi lam) (Icc 0 rIn)) ∧
      (∃ M : ℝ, ∀ lam ∈ Ioc (-eps) 0, ∀ k ≤ 3, ∀ x ∈ Icc 0 rIn,
        |iteratedDerivWithin k (phi lam) (Icc 0 rIn) x| ≤ M) ∧
      ∀ k ≤ 2, ∀ lam₀ ∈ Ioc (-eps) 0,
        TendstoUniformlyOn (fun lam => iteratedDerivWithin k (phi lam) (Icc 0 rIn))
          (iteratedDerivWithin k (phi lam₀) (Icc 0 rIn))
          (𝓝[Ioc (-eps) 0] lam₀) (Icc 0 rIn)) :
    (∀ lam ∈ Ioc (-small) 0, ContDiffOn ℝ 3 (phi lam) (Icc 0 rIn)) ∧
    (∃ M : ℝ, ∀ lam ∈ Ioc (-small) 0, ∀ k ≤ 3, ∀ x ∈ Icc 0 rIn,
      |iteratedDerivWithin k (phi lam) (Icc 0 rIn) x| ≤ M) ∧
    ∀ k ≤ 2, ∀ lam₀ ∈ Ioc (-small) 0,
      TendstoUniformlyOn (fun lam => iteratedDerivWithin k (phi lam) (Icc 0 rIn))
        (iteratedDerivWithin k (phi lam₀) (Icc 0 rIn))
        (𝓝[Ioc (-small) 0] lam₀) (Icc 0 rIn) := by
  have hsub : Ioc (-small) (0 : ℝ) ⊆ Ioc (-eps) 0 :=
    fun _ h => ⟨(neg_le_neg hle).trans_lt h.1, h.2⟩
  obtain ⟨M, hM⟩ := hBN_REG.2.1
  refine ⟨fun lam hlam => hBN_REG.1 lam (hsub hlam),
    ⟨M, fun lam hlam => hM lam (hsub hlam)⟩, ?_⟩
  intro k hk lam₀ hlam₀ U hU
  exact (hBN_REG.2.2 k hk lam₀ (hsub hlam₀) U hU).filter_mono
    (nhdsWithin_mono lam₀ hsub)

/-- Graph nodes COV-EPS and COV-ROOT#family-regularity (COVERING
L.185–200, L.339): use the explicit common minimum with landed R1F-U,
restrict the larger BN interval, and join the actual BP family at zero. -/
theorem covRoot_familyRegularity_atCommonThreshold_of_inputs
    {Λ c u kappa Vsharp Vflat Cd Cc eta epsStar epsMG rIn rhoStar : ℝ}
    (negativeDatum : ℝ → ℝ → ℝ) (phiZero : ℝ → ℝ)
    (hΛ : Λ < 0) (hc₁ : 3 / 4 ≤ c^2) (hc₂ : c^2 < 1)
    (hu : -1 < u) (hu0 : u < 0) (hkappa : 0 < kappa)
    (hsharp : 0 < Vsharp) (hflat : 0 < Vflat) (hCd : 0 < Cd) (hCc : 0 < Cc)
    (hBN05 : 0 < epsStar) (hMG_APP : 0 < epsMG)
    (hrho : 0 < rhoStar) (hcut : rhoStar < rIn)
    (hB0_DATA : ContDiffOn ℝ 3 phiZero (Icc 0 rIn))
    (hBN_REG :
      (∀ lam ∈ Ioc (-epsStar) 0,
        ContDiffOn ℝ 3 (family negativeDatum phiZero rhoStar lam) (Icc 0 rIn)) ∧
      (∃ M : ℝ, ∀ lam ∈ Ioc (-epsStar) 0, ∀ k ≤ 3, ∀ x ∈ Icc 0 rIn,
        |iteratedDerivWithin k (family negativeDatum phiZero rhoStar lam)
          (Icc 0 rIn) x| ≤ M) ∧
      ∀ k ≤ 2, ∀ lam₀ ∈ Ioc (-epsStar) 0,
        TendstoUniformlyOn
          (fun lam => iteratedDerivWithin k (family negativeDatum phiZero rhoStar lam)
            (Icc 0 rIn))
          (iteratedDerivWithin k (family negativeDatum phiZero rhoStar lam₀) (Icc 0 rIn))
          (𝓝[Ioc (-epsStar) 0] lam₀) (Icc 0 rIn)) :
    let UF := R1fu287.r1fU_UF Λ hΛ c hc₁ hc₂
    let e := epsilon (Elem.eps1 u)
      (kappa * Vsharp * |u| ^ (2 * eta) / (16 * Cd))
      (kappa * Vflat * |u| ^ eta / (8 * Cc)) epsStar epsMG
      (1 / Real.logb 2 (1 / UF))
    0 < e ∧ e ≤ epsStar ∧
      DataFamilyRegularity e rIn (family negativeDatum phiZero rhoStar) := by
  dsimp only
  have he := covEps_atCone_of_inputs (eta := eta) negativeDatum phiZero rhoStar hΛ hc₁ hc₂
    hu hu0 hkappa hsharp hflat hCd hCc hBN05 hMG_APP
  have hle := he.2.2.2.2.2.1
  exact ⟨he.1, hle, covRoot_familyRegularity_fromNegative_of_inputs
    negativeDatum phiZero he.1 hrho hcut hB0_DATA
      (covRoot_negativeRegularity_restrict hle hBN_REG)⟩

end CriticalCollapse.CovRootB
