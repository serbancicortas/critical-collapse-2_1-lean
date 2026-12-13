module

public import CriticalCollapse.Proofs.Abel.AbelInversion
public import Mathlib.Analysis.Calculus.Deriv.Inverse

@[expose] public section
namespace CriticalCollapse.GtCore148
open Set Filter Topology

/-- Graph node GT-CT-FP, inverse-domain
diagnostic: the total Abel inverse formula annihilates a nonzero, finite-valued
cone datum. Thus its right-inverse conclusion cannot hold for arbitrary functions;
the C1 domain in GT-CT-AB0 is mathematically necessary. -/
theorem gtCtFp_abelInverse_domainDiagnostic :
    ∃ f : ℝ → ℝ, f 0=0 ∧ (∀ t, Abel.abelInverse 1 f t=0) ∧ f (1/2)=1 := by
  classical
  let f : ℝ → ℝ := fun x => if x=(1/2:ℝ) then 1 else 0
  have hzero : f 0=0 := by norm_num [f]
  have hd : ∀ x, derivWithin f (Icc (0:ℝ) 1) x=0 := by
    intro x
    by_cases hx : x ∈ Icc (0:ℝ) 1
    · have hacc := uniqueDiffOn_Icc (by norm_num : (0:ℝ)<1) x hx
      rw [uniqueDiffWithinAt_iff_accPt,accPt_principal_iff_nhdsWithin] at hacc
      let := hacc
      apply derivWithin_zero_of_frequently_mem ({0,1} : Set ℝ)
        (mt Set.Infinite.of_accPt (by simp))
      apply Filter.Eventually.frequently
      exact Filter.Eventually.of_forall (fun y => by
        simp only [f]
        split_ifs <;> simp)
    · apply derivWithin_zero_of_notMem_closure
      rwa [isClosed_Icc.closure_eq]
  refine ⟨f,hzero,?_,by norm_num [f]⟩
  intro t
  simp only [Abel.abelInverse,hzero,hd,zero_mul,intervalIntegral.integral_zero,mul_zero,add_zero]

end CriticalCollapse.GtCore148
