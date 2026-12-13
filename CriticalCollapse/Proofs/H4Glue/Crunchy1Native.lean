module

public import CriticalCollapse.Proofs.H4Glue.BackgroundInitial
public import CriticalCollapse.Proofs.B0ChainB.PaperChart
public import CriticalCollapse.Proofs.RiiOwnerC.TopJets

@[expose] public section
set_option autoImplicit false
namespace CriticalCollapse.H4Glue
open Set B0x287
open scoped ContDiff

/-- Graph nodes H4-RII and H4-AREA, chart calculus (BRANCH-ZERO L160–184):
the source SOL fields give the smooth native solution, its exact chart, and
its normalized centre jet. All derivatives remain within the source domains. -/
theorem h4Background_native_chart
    {n : ℕ} (hn : 4 ≤ n) {Λ uin V0 : ℝ}
    (huin : uin < 0) (hV0 : 0 < V0) {Ω r φ : ℝ × ℝ → ℝ}
    (hSOL :
      IsDoubleNullSolution 3 Λ (B0.b0P n uin V0) Ω r φ ∧
      (∀ k : ℕ, ContDiffOn ℝ k (paperLapse n Ω) (B0.b0D uin) ∧
        ContDiffOn ℝ k (fun p => r (B0.toUV n p)) (B0.b0D uin) ∧
        ContDiffOn ℝ k (fun p => φ (B0.toUV n p)) (B0.b0D uin)) ∧
      ∀ u ∈ Ico uin 0,
        r (u,B0.b0VGamma n u)=0 ∧
        hawkingMass Λ (B0.b0P n uin V0) Ω r (u,B0.b0VGamma n u)=0 ∧
        φ (u,B0.b0VGamma n u) = -Elem.b0c n*Real.log (-u) ∧
        partialV (B0.b0P n uin V0) r (u,B0.b0VGamma n u)/
          (2*(n:ℝ)*|B0.b0VGamma n u|^(2*(n:ℝ)-1))=1/2) :
    let Ωuv := paperLapse n Ω
    let ruv := fun p => r (B0.toUV n p)
    let φuv := fun p => φ (B0.toUV n p)
    (∀ k : ℕ, 2 ≤ k → IsDoubleNullSolution k Λ (B0.b0D uin) Ωuv ruv φuv) ∧
    (∀ q ∈ B0.b0D uin,
      r (B0.toUV n q)=ruv q ∧ φ (B0.toUV n q)=φuv q ∧
      Ω (B0.toUV n q)=2*(n:ℝ)*|B0.b0Vchart n q.2|^(2*(n:ℝ)-1)*Ωuv q) ∧
    (∀ u ∈ Ico uin 0,
      r (u,B0.b0VGamma n u)=0 ∧
      hawkingMass Λ (B0.b0P n uin V0) Ω r (u,B0.b0VGamma n u)=0 ∧
      φ (u,B0.b0VGamma n u) = -Elem.b0c n*Real.log (-u) ∧
      partialV (B0.b0D uin) ruv (u,u)=1/2) ∧
    (ContDiffOn ℝ ∞ Ω (B0.toUV n '' B0.b0D uin) ∧
      ContDiffOn ℝ ∞ r (B0.toUV n '' B0.b0D uin) ∧
      ContDiffOn ℝ ∞ φ (B0.toUV n '' B0.b0D uin)) := by
  dsimp only
  have hpaper := B0ChainB.paperChart_solutionAndPartialV hn huin hV0 hSOL.1
  have hsm : ContDiffOn ℝ ∞ (paperLapse n Ω) (B0.b0D uin) ∧
      ContDiffOn ℝ ∞ (fun p => r (B0.toUV n p)) (B0.b0D uin) ∧
      ContDiffOn ℝ ∞ (fun p => φ (B0.toUV n p)) (B0.b0D uin) :=
    ⟨contDiffOn_infty.mpr (fun k => (hSOL.2.1 k).1),
      contDiffOn_infty.mpr (fun k => (hSOL.2.1 k).2.1),
      contDiffOn_infty.mpr (fun k => (hSOL.2.1 k).2.2)⟩
  have hall := RiiOwnerC.solution_all_orders
    (Trans.isDoubleNullSolution_of_le hpaper.1 (by norm_num : 2 ≤ 2) (by norm_num)) hsm
  have hchart : ∀ q ∈ B0.b0D uin,
      r (B0.toUV n q) = r (B0.toUV n q) ∧ φ (B0.toUV n q) = φ (B0.toUV n q) ∧
      Ω (B0.toUV n q) = 2*(n:ℝ)*|B0.b0Vchart n q.2|^(2*(n:ℝ)-1)*paperLapse n Ω q := by
    intro q hq
    have hnpos : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    have hJ : 2*(n:ℝ)*|B0.b0Vchart n q.2|^(2*(n:ℝ)-1) ≠ 0 := by
      have hv := B0.b0Vchart_neg (n := n) hq.2.2
      exact mul_ne_zero (mul_ne_zero two_ne_zero hnpos.ne')
        (Real.rpow_pos_of_pos (abs_pos.mpr hv.ne) _).ne'
    exact ⟨rfl,rfl,by dsimp only [paperLapse]; exact (mul_div_cancel₀ _ hJ).symm⟩
  refine ⟨hall,hchart,?_,h4Area_background_smooth_chart hn hall hchart⟩
  intro u hu
  exact ⟨(hSOL.2.2 u hu).1,(hSOL.2.2 u hu).2.1,(hSOL.2.2 u hu).2.2.1,
    (hpaper.2 (u,u) ⟨hu.1,le_rfl,hu.2⟩).trans (hSOL.2.2 u hu).2.2.2⟩

end CriticalCollapse.H4Glue
