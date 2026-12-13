module

public import CriticalCollapse.Proofs.RrChainA.ClippedInitial
public import CriticalCollapse.Proofs.Rrx294.ParameterCurve
public import CriticalCollapse.Proofs.BnChainA.CommonCoordinate

@[expose] public section
namespace CriticalCollapse.BnChainB
open Set B0 B0x287 Elem NCData RrChainA Rrx294

/-- Graph node BNCD-H5 (LAST6-CLOSE §3.2). The physical second-strip
seam lies strictly between the cone centre and zero. Its position follows
from the source matching curve and the inherited small-cone range. -/
theorem bncdH5_physical_second_strip_seam
    {n : ℕ} (hn : 4 ≤ n) {Λ : ℝ} (hΛ : Λ < 0) :
    ∃ U > 0, U < 1 ∧ ∀ {uIn ε : ℝ},
      uIn < 0 → |uIn| ≤ U → 0 < ε → ε ≤ 1/16 → ε < eps1 uIn →
      uEps ε ∈ Ioo uIn 0 ∧
      epsilonVSeam n (b0c n) Λ ε ∈ Ioo (b0VGamma n (uEps ε)) 0 := by
  obtain ⟨_, _, K, hK, hCoefficient⟩ := rrP_uniformCurveCoefficient hn hΛ
  let U : ℝ := 1 / (K + 1)
  have hU : 0 < U := by dsimp [U]; positivity
  have hUone : U < 1 := (div_lt_one (by positivity)).2 (by linarith)
  refine ⟨U, hU, hUone, ?_⟩
  intro uIn ε hu hSize hε hεmax hCut
  have huOne : -1 < uIn := by
    have habs := hSize.trans_lt hUone
    rw [abs_of_neg hu] at habs
    linarith only [habs]
  have hTime := (bn01_between_iff hu huOne hε).2 hCut
  let c := b0c n
  have hc : c ^ 2 = (2 * (n : ℝ) - 1) / (2 * (n : ℝ)) := b0c_sq_eq n hn
  have hcε : cEps c ε ≠ 0 := by
    change (1 - ε) * c ≠ 0
    exact mul_ne_zero (by linarith) (b0Par_c_pos n hn).ne'
  have hPow : |uIn| ^ ((cEps c ε) ^ 2 + 1) ≤ |uIn| := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge
      (abs_pos.mpr hu.ne) (hSize.trans hUone.le)
      (le_add_of_nonneg_left (sq_nonneg (cEps c ε)) : (1 : ℝ) ≤ (cEps c ε) ^ 2 + 1)
  have hKU : K * U < 1 := by
    dsimp [U]
    rw [mul_one_div, div_lt_iff₀ (by positivity)]
    linarith
  have hSmall : curveCoeffEps c Λ ε * |uIn| ^ ((cEps c ε) ^ 2 + 1) < 1 :=
    (mul_le_mul (hCoefficient c ε hc hε.le hεmax).2 (hPow.trans hSize)
      (Real.rpow_nonneg (abs_nonneg _) _) hK.le).trans_lt hKU
  have hOrder : uEps ε < epsilonSeam c Λ ε :=
    (r63b3_mixedData_le_regionIEps hTime.1.le hTime.2 hΛ hcε hSmall).1
  have hNegative : epsilonSeam c Λ ε < 0 := vCurveEps_neg c Λ ε _ hΛ hcε hTime.2
  exact ⟨hTime, (b0Vchart_lt_iff (by omega : 1 ≤ n) hTime.2 hNegative).2 hOrder,
    b0Vchart_neg hNegative⟩

end CriticalCollapse.BnChainB
