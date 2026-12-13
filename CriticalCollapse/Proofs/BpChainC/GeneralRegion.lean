module

public import CriticalCollapse.Proofs.BpChainC.GeneralData

@[expose] public section
namespace CriticalCollapse.BpChainC.General
open Set Bpx292

/-- BP-INST step 6 (L.768): each vertical segment below a point of P_λ
is contained in P_λ. The zero endpoint is included. -/
theorem perturbedRegion_vertical {p : ℕ} {Λ vStar lam epsPrime v0Prime : ℝ}
    {r0 : ℝ × ℝ → ℝ} {D₀ : Set (ℝ × ℝ)} {Ω0 : ℝ × ℝ → ℝ}
    (heps : 0 ≤ epsPrime) {u v t : ℝ}
    (hq : (u, v) ∈ perturbedRegion p Λ r0 vStar D₀ Ω0 lam epsPrime v0Prime)
    (ht : t ∈ Icc 0 v) :
    (u, t) ∈ perturbedRegion p Λ r0 vStar D₀ Ω0 lam epsPrime v0Prime := by
  obtain ⟨hu, hv, hmax, hweight, hs⟩ := hq
  refine ⟨hu, ht.1, ht.2.trans hmax, ?_, ?_⟩
  · exact (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow ht.1 ht.2 (by positivity : (0 : ℝ) ≤ (p : ℝ) + 1 / 4))
      (abs_nonneg lam)).trans hweight
  · by_cases hs0 : 0 ≤ barS Λ r0 vStar D₀ Ω0 r0 u
    · exact (mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow ht.1 ht.2 (by positivity : (0 : ℝ) ≤ 1 / (10*p))) hs0).trans hs
    · exact (mul_nonpos_of_nonneg_of_nonpos (Real.rpow_nonneg ht.1 _) (le_of_not_ge hs0)).trans heps


end CriticalCollapse.BpChainC.General
