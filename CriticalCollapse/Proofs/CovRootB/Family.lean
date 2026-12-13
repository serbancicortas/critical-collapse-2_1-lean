module

public import CriticalCollapse.Data.FamilyRegularity
public import Mathlib.Topology.Order.LeftRight

@[expose] public section
namespace CriticalCollapse.CovRootB
open Set Filter Topology MeasureTheory

/-- Graph node COV-ROOT#family-regularity (COVERING L.196–198, L.339):
the two closed-at-zero halves join in the frozen family class. The premises
are the C1–C3 conclusions of BN-REG and BP-REG at the same cone and datum.
The bound is allowed to depend on this cone. -/
theorem covRoot_familyRegularity_of_inputs {eps rIn : ℝ} {phi : ℝ → ℝ → ℝ}
    (heps : 0 < eps)
    (hBN_REG :
      (∀ lam ∈ Ioc (-eps) 0, ContDiffOn ℝ 3 (phi lam) (Icc 0 rIn)) ∧
      (∃ M : ℝ, ∀ lam ∈ Ioc (-eps) 0, ∀ k ≤ 3, ∀ x ∈ Icc 0 rIn,
        |iteratedDerivWithin k (phi lam) (Icc 0 rIn) x| ≤ M) ∧
      ∀ k ≤ 2, ∀ lam₀ ∈ Ioc (-eps) 0,
        TendstoUniformlyOn (fun lam => iteratedDerivWithin k (phi lam) (Icc 0 rIn))
          (iteratedDerivWithin k (phi lam₀) (Icc 0 rIn))
          (𝓝[Ioc (-eps) 0] lam₀) (Icc 0 rIn))
    (hBP_REG :
      (∀ lam ∈ Ico 0 eps, ContDiffOn ℝ 3 (phi lam) (Icc 0 rIn)) ∧
      (∃ M : ℝ, ∀ lam ∈ Ico 0 eps, ∀ k ≤ 3, ∀ x ∈ Icc 0 rIn,
        |iteratedDerivWithin k (phi lam) (Icc 0 rIn) x| ≤ M) ∧
      ∀ k ≤ 2, ∀ lam₀ ∈ Ico 0 eps,
        TendstoUniformlyOn (fun lam => iteratedDerivWithin k (phi lam) (Icc 0 rIn))
          (iteratedDerivWithin k (phi lam₀) (Icc 0 rIn))
          (𝓝[Ico 0 eps] lam₀) (Icc 0 rIn)) :
    DataFamilyRegularity eps rIn phi := by
  obtain ⟨MN, hMN⟩ := hBN_REG.2.1
  obtain ⟨MP, hMP⟩ := hBP_REG.2.1
  refine ⟨?_, ?_, ?_⟩
  · intro lam hlam
    by_cases h : lam ≤ 0
    · exact hBN_REG.1 lam ⟨hlam.1, h⟩
    · exact hBP_REG.1 lam ⟨(lt_of_not_ge h).le, hlam.2⟩
  · refine ⟨max MN MP, ?_⟩
    apply (ae_restrict_iff' measurableSet_Ioo).2
    filter_upwards [] with lam hlam
    intro k hk x hx
    by_cases h : lam ≤ 0
    · exact (hMN lam ⟨hlam.1, h⟩ k hk x hx).trans (le_max_left _ _)
    · exact (hMP lam ⟨(lt_of_not_ge h).le, hlam.2⟩ k hk x hx).trans (le_max_right _ _)
  · intro k hk lam₀ hlam₀
    rcases lt_trichotomy lam₀ 0 with hn | hz | hp
    · have hfilters : 𝓝[Ioo (-eps) eps] lam₀ = 𝓝[Ioc (-eps) 0] lam₀ := by
        apply nhdsWithin_eq_iff_eventuallyEqSet.mpr
        filter_upwards [Iio_mem_nhds hn] with x hx
        simp only [mem_Ioo, mem_Ioc]
        apply propext
        constructor
        · exact fun h => ⟨h.1, hx.le⟩
        · exact fun h => ⟨h.1, hx.trans heps⟩
      rw [hfilters]
      exact hBN_REG.2.2 k hk lam₀ ⟨hlam₀.1, hn.le⟩
    · subst lam₀
      have hunion : Ioo (-eps) eps = Ioc (-eps) 0 ∪ Ico 0 eps := by
        ext x
        simp only [mem_Ioo, mem_union, mem_Ioc, mem_Ico]
        constructor
        · intro h
          by_cases hx : x ≤ 0
          · exact Or.inl ⟨h.1, hx⟩
          · exact Or.inr ⟨(lt_of_not_ge hx).le, h.2⟩
        · rintro (h | h) <;> constructor <;> linarith
      rw [hunion, nhdsWithin_union]
      intro U hU
      exact eventually_sup.mpr
        ⟨hBN_REG.2.2 k hk 0 ⟨by linarith, le_rfl⟩ U hU,
          hBP_REG.2.2 k hk 0 ⟨le_rfl, heps⟩ U hU⟩
    · have hfilters : 𝓝[Ioo (-eps) eps] lam₀ = 𝓝[Ico 0 eps] lam₀ := by
        apply nhdsWithin_eq_iff_eventuallyEqSet.mpr
        filter_upwards [Ioi_mem_nhds hp] with x hx
        simp only [mem_Ioo, mem_Ico]
        apply propext
        constructor
        · exact fun h => ⟨hx.le, h.2⟩
        · exact fun h => ⟨by linarith, h.2⟩
      rw [hfilters]
      exact hBP_REG.2.2 k hk lam₀ ⟨hp.le, hlam₀.2⟩

end CriticalCollapse.CovRootB
