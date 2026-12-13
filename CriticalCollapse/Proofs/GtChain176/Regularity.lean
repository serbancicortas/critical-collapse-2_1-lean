module

public import CriticalCollapse.Proofs.GGGou2.Radius
public import CriticalCollapse.Proofs.Model2.Restrict

@[expose] public section
namespace CriticalCollapse.GtChain176
open Set Goursat GGGou2

/-- Graph node C3-HOL, clause (a): a classical C²
solution on a positive-radius characteristic rectangle with tangential C³
edge data and C⁴ radius edge data is a classical C³ solution on the whole
closed rectangle. The landed GG-GOU persistence proves this directly. -/
theorem c3Hol_regularity {Λ r₀ u₀ u₁ v₀ v₁ : ℝ} {Ω r φ : ℝ × ℝ → ℝ}
    (hu : u₀ < u₁) (hv : v₀ < v₁) (hr₀ : 0 < r₀)
    (hsol : IsDoubleNullSolution 2 Λ (Icc u₀ u₁ ×ˢ Icc v₀ v₁) Ω r φ)
    (hr : ∀ p ∈ Icc u₀ u₁ ×ˢ Icc v₀ v₁, r₀ ≤ r p)
    (hB : ContDiffOn ℝ 3 (fun u => (r (u,v₀),Real.log (Ω (u,v₀)),φ (u,v₀))) (Icc u₀ u₁))
    (hL : ContDiffOn ℝ 3 (fun v => (r (u₀,v),Real.log (Ω (u₀,v)),φ (u₀,v))) (Icc v₀ v₁))
    (hrB : ContDiffOn ℝ 4 (fun u => r (u,v₀)) (Icc u₀ u₁))
    (hrL : ContDiffOn ℝ 4 (fun v => r (u₀,v)) (Icc v₀ v₁)) :
    IsDoubleNullSolution 3 Λ (Icc u₀ u₁ ×ˢ Icc v₀ v₁) Ω r φ := by
  have hs : IsDoubleNullSolution 2 Λ (uIcc u₀ u₁ ×ˢ uIcc v₀ v₁) Ω r φ := by
    simpa only [uIcc_of_le hu.le,uIcc_of_le hv.le] using hsol
  have hrad : ∀ p ∈ uIcc u₀ u₁ ×ˢ uIcc v₀ v₁, r₀ ≤ r p := by
    simpa only [uIcc_of_le hu.le,uIcc_of_le hv.le] using hr
  have hwave := isC1WaveSolution_of_doubleNull hr₀ hu.ne hv.ne hs hrad
  have hB' : ContDiffOn ℝ 3 (fun u => (r (u,v₀),Real.log (Ω (u,v₀)),φ (u,v₀))) (uIcc u₀ u₁) := by
    simpa only [uIcc_of_le hu.le] using hB
  have hL' : ContDiffOn ℝ 3 (fun v => (r (u₀,v),Real.log (Ω (u₀,v)),φ (u₀,v))) (uIcc v₀ v₁) := by
    simpa only [uIcc_of_le hv.le] using hL
  obtain ⟨hX,hrC⟩ := ggGou_regularity hu.ne hv.ne hwave
    (fun p hp => hr₀.trans_le (hrad p hp)) 3 (by norm_num) hB' hL'
    (by simpa [uIcc_of_le hu.le] using hrB)
    (by simpa [uIcc_of_le hv.le] using hrL)
  simp only [uIcc_of_le hu.le,uIcc_of_le hv.le] at hX hrC
  have hΩ : ContDiffOn ℝ 3 Ω (Icc u₀ u₁ ×ˢ Icc v₀ v₁) :=
    hX.snd.fst.exp.congr (fun p hp => (Real.exp_log (hsol.2.2.2.2.2.1 p hp)).symm)
  exact ⟨by norm_num,hsol.2.1,hΩ,hrC,hX.snd.snd,hsol.2.2.2.2.2⟩

end CriticalCollapse.GtChain176
