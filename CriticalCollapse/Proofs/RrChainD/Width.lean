module

public import CriticalCollapse.Proofs.Rrx294.BDSmall
public import CriticalCollapse.Proofs.Rrx294.ParameterComparabilities

@[expose] public section
namespace CriticalCollapse.RrChainD
open Set Elem NCData Rrx294

/-- Graph node RR-65-6 (BDFAM-CLOSE section 2.5; BD-V/BD-SMALL):
a fixed positive cutoff power supplies one square-root thinness threshold
before the cone and epsilon. The fixed width multiplier is absorbed into
the threshold, rather than becoming an epsilon-dependent constant. -/
theorem rr656_uniformThinness {K p : ℝ} (hK : 0 ≤ K) (hp : 0 < p) :
    ∃ epsB > 0, epsB ≤ 1 ∧ ∀ eps : ℝ, 0 < eps → eps ≤ epsB →
      ∀ vE : ℝ, |vE| ≤ K * |uEps eps| ^ p → Real.sqrt |vE| ≤ eps := by
  let M := max 1 (Real.sqrt K)
  obtain ⟨epsB, heB, heB1, hsmall⟩ := bdSmall
    (show 0 < p / 2 by positivity) (le_max_left 1 (Real.sqrt K))
  refine ⟨epsB, heB, heB1, ?_⟩
  intro eps he0 he1 vE hv
  have hT : 0 ≤ |uEps eps| := abs_nonneg _
  have H := Real.sqrt_le_sqrt hv
  have hPow : Real.sqrt (|uEps eps| ^ p) = |uEps eps| ^ (p / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hT]
    congr 1
    ring
  rw [Real.sqrt_mul hK, hPow] at H
  have H' := H
  exact H'.trans ((mul_le_mul_of_nonneg_right (le_max_right 1 (Real.sqrt K))
    (Real.rpow_nonneg hT _)).trans (hsmall eps he0 he1))

/-- Graph node RR-65-6 (BDFAM-CLOSE section 2.5): square-root thinness
for the actual epsilon matching curve, uniformly in the background c
with the fixed integer index n. The threshold depends on n and Lambda,
precedes u_in, and is below the inherited 1/16 range. -/
theorem rr656_actualSeamThinness {n : ℕ} {Λ : ℝ}
    (hn : 4 ≤ n) (hΛ : Λ < 0) :
    ∃ epsB > 0, epsB ≤ 1/16 ∧
      ∀ c eps : ℝ, c^2 = (2*(n : ℝ)-1)/(2*(n : ℝ)) →
        0 < eps → eps ≤ epsB → Real.sqrt |epsilonVSeam n c Λ eps| ≤ eps := by
  obtain ⟨L, hL, H, hH, eps0, he0, he016, hseam⟩ := rrP_uniformVSeam hn hΛ
  have hnR : (4 : ℝ) ≤ n := by exact_mod_cast hn
  obtain ⟨eps1, he1, _he11, hthin⟩ := rr656_uniformThinness hH.le
    (show 0 < 1 / (n : ℝ) by positivity)
  refine ⟨min eps0 eps1, lt_min he0 he1, (min_le_left _ _).trans he016, ?_⟩
  intro c eps hc heps hepsB
  have hv := (hseam c eps hc heps (hepsB.trans (min_le_left _ _))).2.1
  have hT : 0 < |uEps eps| := abs_pos.mpr (uEps_neg heps).ne
  have hT1 : |uEps eps| ≤ 1 := by
    rw [abs_uEps]
    exact Real.rpow_le_one_of_one_le_of_nonpos (by norm_num)
      (neg_nonpos.mpr (by positivity))
  have hExp : 1 / (n : ℝ) ≤ ((cEps c eps)^2+2)/(2*(n : ℝ)) := by
    rw [show 1 / (n : ℝ) = 2 / (2*(n : ℝ)) by field_simp]
    exact div_le_div_of_nonneg_right (by nlinarith [sq_nonneg (cEps c eps)])
      (by positivity)
  have hv' : |epsilonVSeam n c Λ eps| ≤ H * |uEps eps| ^ (1 / (n : ℝ)) :=
    hv.trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_ge hT hT1 hExp) hH.le)
  exact hthin eps heps (hepsB.trans (min_le_right _ _)) _ hv'

end CriticalCollapse.RrChainD
