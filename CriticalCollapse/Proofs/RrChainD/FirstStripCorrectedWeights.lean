module

public import Mathlib

@[expose] public section

namespace CriticalCollapse.RrChainD

/-- RR-64-B §3.5. Both outgoing weights used in the first-order
estimates retain uniform comparisons at the real perturbed index. -/
theorem rr64b1_correctedWeight {n k V W : ℝ} (hk : 0 ≤ k) (hkn : k ≤ 2*n)
    (hlo : (1/2 : ℝ)*|V| ≤ |W|) (hhi : |W| ≤ 2*|V|) :
    |V|^k ≤ (2:ℝ)^(2*n)*|W|^k ∧ |W|^k ≤ (2:ℝ)^(2*n)*|V|^k := by
  have hpow := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2) hkn
  have hVW : |V| ≤ 2*|W| := by linarith only [hlo]
  constructor
  · calc
      _ ≤ (2*|W|)^k := Real.rpow_le_rpow (abs_nonneg _) hVW hk
      _ = (2:ℝ)^k*|W|^k := Real.mul_rpow (by norm_num) (abs_nonneg _)
      _ ≤ _ := mul_le_mul_of_nonneg_right hpow (by positivity)
  · calc
      _ ≤ (2*|V|)^k := Real.rpow_le_rpow (abs_nonneg _) hhi hk
      _ = (2:ℝ)^k*|V|^k := Real.mul_rpow (by norm_num) (abs_nonneg _)
      _ ≤ _ := mul_le_mul_of_nonneg_right hpow (by positivity)

/-- RR-64-B §3.5. The same epsilon-independent factors convert the
outgoing radius, lapse and Gamma comparisons from raw to corrected
weights. Gamma itself is invariant under the change of outgoing ray. -/
theorem rr64b1_correctedGeometryWeights {n m α U V W j G R O lo hi gl gh : ℝ}
    (hm : 1 ≤ m) (hmn : m ≤ n) (hU : 0 < U)
    (hWl : (1/2 : ℝ)*|V| ≤ |W|) (hWh : |W| ≤ 2*|V|)
    (hjl : (1/2 : ℝ) ≤ j) (hjh : j ≤ 2)
    (hlo : 0 < lo) (hhi : 0 < hi) (hgl : 0 < gl) (hgh : 0 < gh)
    (hRlo : lo*(U^(α+2)+|V|^(2*m-1)) ≤ R)
    (hRhi : R ≤ hi*(U^(α+2)+|V|^(2*m-1)))
    (hOlo : lo*U^α ≤ O) (hOhi : O ≤ hi*U^α)
    (hGlo : gl*(U^2+|V|^(2*m-1)*U^(-α))⁻¹ ≤ G)
    (hGhi : G ≤ gh*(U^2+|V|^(2*m-1)*U^(-α))⁻¹) :
    let K := (2:ℝ)^(2*n)
    (lo/(2*K))*(U^(α+2)+|W|^(2*m-1)) ≤ j*R ∧
    j*R ≤ (2*K*hi)*(U^(α+2)+|W|^(2*m-1)) ∧
    (lo/2)*U^α ≤ j*O ∧ j*O ≤ (2*hi)*U^α ∧
    (gl/K)*(U^2+|W|^(2*m-1)*U^(-α))⁻¹ ≤ G ∧
    G ≤ (K*gh)*(U^2+|W|^(2*m-1)*U^(-α))⁻¹ := by
  intro K
  have hK : 1 ≤ K := Real.one_le_rpow (by norm_num) (by linarith)
  have hK₀ := zero_lt_one.trans_le hK
  have hj₀ : 0 ≤ j := by linarith only [hjl]
  have ⟨hv,hw⟩ := rr64b1_correctedWeight (n := n) (k := 2*m-1)
    (by linarith) (by linarith) hWl hWh
  have hSum {x y z : ℝ} (hx : 0 ≤ x) (hy : y ≤ K*z) : x+y ≤ K*(x+z) := by
    rw [mul_add]
    exact add_le_add (le_mul_of_one_le_left hx hK) hy
  have hS₁ : U^(α+2)+|W|^(2*m-1) ≤ K*(U^(α+2)+|V|^(2*m-1)) := hSum (by positivity) hw
  have hS₂ : U^(α+2)+|V|^(2*m-1) ≤ K*(U^(α+2)+|W|^(2*m-1)) := hSum (by positivity) hv
  have hT₁ : U^2+|W|^(2*m-1)*U^(-α) ≤ K*(U^2+|V|^(2*m-1)*U^(-α)) :=
    hSum (by positivity) (by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hw (by positivity))
  have hT₂ : U^2+|V|^(2*m-1)*U^(-α) ≤ K*(U^2+|W|^(2*m-1)*U^(-α)) :=
    hSum (by positivity) (by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hv (by positivity))
  have hR₀ : 0 ≤ R := (by positivity : 0 ≤ lo*(U^(α+2)+|V|^(2*m-1))).trans hRlo
  have hO₀ : 0 ≤ O := (by positivity : 0 ≤ lo*U^α).trans hOlo
  have hTV : 0 < U^2+|V|^(2*m-1)*U^(-α) := by positivity
  have hTW : 0 < U^2+|W|^(2*m-1)*U^(-α) := by positivity
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · have hS := mul_le_mul_of_nonneg_left
      ((div_le_iff₀ hK₀).2 (hS₁.trans_eq (mul_comm _ _))) (show 0 ≤ lo/2 by positivity)
    calc
      _ = (lo/2)*((U^(α+2)+|W|^(2*m-1))/K) := by ring
      _ ≤ (lo/2)*(U^(α+2)+|V|^(2*m-1)) := hS
      _ ≤ (1/2)*R := by
        rw [show lo/2 = (1/2)*lo by ring,mul_assoc]
        exact mul_le_mul_of_nonneg_left hRlo (by norm_num)
      _ ≤ j*R := mul_le_mul_of_nonneg_right hjl hR₀
  · calc
      _ ≤ 2*R := mul_le_mul_of_nonneg_right hjh hR₀
      _ ≤ 2*(hi*(U^(α+2)+|V|^(2*m-1))) := mul_le_mul_of_nonneg_left hRhi (by norm_num)
      _ ≤ 2*(hi*(K*(U^(α+2)+|W|^(2*m-1)))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hS₂ hhi.le) (by norm_num)
      _ = _ := by ring
  · rw [show lo/2 = (1/2)*lo by ring,mul_assoc]
    exact (mul_le_mul_of_nonneg_left hOlo (by norm_num)).trans (mul_le_mul_of_nonneg_right hjl hO₀)
  · rw [mul_assoc]
    exact (mul_le_mul_of_nonneg_right hjh hO₀).trans (mul_le_mul_of_nonneg_left hOhi (by norm_num))
  · apply le_trans ?_ hGlo
    have h := inv_anti₀ hTV ((show U^2+|V|^(2*m-1)*U^(-α) ≤ _ from hT₂))
    rw [mul_inv] at h
    calc
      _ = gl*(K⁻¹*(U^2+|W|^(2*m-1)*U^(-α))⁻¹) := by rw [div_eq_mul_inv,mul_assoc]
      _ ≤ _ := mul_le_mul_of_nonneg_left h hgl.le
  · apply hGhi.trans
    have h := inv_anti₀ hTW hT₁
    rw [mul_inv] at h
    have h' := mul_le_mul_of_nonneg_left h hK₀.le
    rw [← mul_assoc,mul_inv_cancel₀ hK₀.ne',one_mul] at h'
    exact (mul_le_mul_of_nonneg_left h' hgh.le).trans_eq (by ring)

/-- RR-64-B §3.5. A signed first-order estimate with the power weight
and one outgoing derivative transfers with one uniform coefficient. -/
theorem rr64b1_correctedJetWeight {n m V W j B x y z : ℝ}
    (hm : 1 ≤ m) (hmn : m ≤ n)
    (hW : (1/2 : ℝ)*|V| ≤ |W|) (hW' : |W| ≤ 2*|V|)
    (hj₀ : 0 ≤ j) (hj : j ≤ 2) (hB : 0 ≤ B) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hz : |z| ≤ B*(|V|^(m-1)*x+y)) :
    |j*z| ≤ (2*(2:ℝ)^(2*n)*B)*(|W|^(m-1)*x+y) := by
  let K := (2:ℝ)^(2*n)
  have hK : 1 ≤ K := Real.one_le_rpow (by norm_num) (by linarith)
  have h := (rr64b1_correctedWeight (n := n) (k := m-1)
    (by linarith) (by linarith) hW hW').1
  have hWeight : |V|^(m-1)*x+y ≤ K*(|W|^(m-1)*x+y) := by
    rw [mul_add,← mul_assoc]
    exact add_le_add (mul_le_mul_of_nonneg_right h hx) (le_mul_of_one_le_left hy hK)
  rw [abs_mul,abs_of_nonneg hj₀]
  calc
    _ ≤ 2*|z| := mul_le_mul_of_nonneg_right hj (abs_nonneg _)
    _ ≤ 2*(B*(|V|^(m-1)*x+y)) := mul_le_mul_of_nonneg_left hz (by norm_num)
    _ ≤ 2*(B*(K*(|W|^(m-1)*x+y))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hWeight hB) (by norm_num)
    _ = _ := by dsimp [K]; ring

end CriticalCollapse.RrChainD
