module

public import CriticalCollapse.Proofs.Mgi284.Algebra

@[expose] public section
namespace CriticalCollapse.Mgi284

/-- Graph node `MG-PSIp#sharp-constants`, MASS-GAP L1134: one common
solution-dependent enlargement controls both global scalar bounds and both finite
H1 energy sums, preserving the source numerical constants. -/
theorem mgPsiPrime_sharp_enlarge {A At C Cw : ℝ} (hA : 0 < A) (hAt : 0 < At) :
    ∃ Asharp ≥ A, ∃ Atsharp ≥ At, 0 < Asharp ∧ 0 < Atsharp ∧
      A ≤ (34 / 1000 : ℝ) * Asharp ∧ (34 / 1000 : ℝ) * Asharp ≤ Asharp / 2 ∧
      A + At ≤ (Asharp + Atsharp) / 30 ∧ (Asharp + Atsharp) / 30 ≤ Asharp + Atsharp ∧
      C ≤ Asharp ^ 2 / 5 ∧ Cw ≤ (Asharp ^ 2 + Atsharp ^ 2) / 50 ∧
      (Asharp ^ 2 + Atsharp ^ 2) / 50 ≤ Asharp ^ 2 + Atsharp ^ 2 := by
  let T := A + At + |C| + |Cw| + 1
  have hsum : A + At ≤ T := by dsimp only [T]; linarith only [abs_nonneg C,abs_nonneg Cw]
  have hT1 : 1 ≤ T := by dsimp only [T]; linarith only [hA,hAt,abs_nonneg C,abs_nonneg Cw]
  have hT0 : 0 < T := by linarith only [hT1]
  have hAT : A ≤ T := by linarith only [hsum,hAt]
  have hAtT : At ≤ T := by linarith only [hsum,hA]
  have hCT : C ≤ T := by dsimp only [T]; linarith only [hA,hAt,abs_nonneg Cw,le_abs_self C]
  have hCwT : Cw ≤ T := by dsimp only [T]; linarith only [hA,hAt,abs_nonneg C,le_abs_self Cw]
  have hTT : T ≤ T ^ 2 := by nlinarith only [mul_nonneg hT0.le (sub_nonneg.mpr hT1)]
  refine ⟨100 * T,by linarith only [hAT,hT0],100 * T,by linarith only [hAtT,hT0],
    by positivity,by positivity,?_,?_,?_,?_,?_,?_,?_⟩
  · linarith only [hAT,hT0]
  · linarith only [hT0]
  · linarith only [hsum,hT0]
  · linarith only [hT0]
  · nlinarith only [hCT,hTT,hT0]
  · nlinarith only [hCwT,hTT,hT0]
  · nlinarith only [sq_nonneg T]

end CriticalCollapse.Mgi284
