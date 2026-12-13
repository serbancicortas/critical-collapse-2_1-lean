module

public import CriticalCollapse.Proofs.Prio12.FirstStripWave
public import CriticalCollapse.Proofs.Riia291.CoefficientBounds

@[expose] public section

namespace CriticalCollapse.Prio12
open EpsChainB

/-- Supporting step for RR-64-B1 (RR64B-CLOSE §3.2, rows 4–7). The
actual normalized radius coefficient errors in the negative power chart
have the source weights uniformly across the real-index window. -/
theorem strip2B_realFirstStripCoefficientBounds {n Λ Cr Cu Cd : ℝ}
    (hCr : 0 ≤ Cr) (hCu : 0 ≤ Cu) (hCd : 0 ≤ Cd) :
    ∀ {c m u V r ru rv : ℝ}, 2 ≤ m → m ≤ n → c^2 ≤ 1 → 2*m*(1-c^2) = 1 →
    u < 0 → |u| ≤ 1 → V < 0 → |u|/4 ≤ r →
    |r - |u|/2| ≤ Cr*|u|^(c^2+2) →
    |ru+1/2| ≤ Cu*|u|^2 →
    let α := c^2*(c^2+1)
    let J := 2*m*|V|^(2*m-1)
    let da := J*dvRA c Λ (u,negativePowerChart (2*m) V)
    |rv-da| ≤ Cd*da*|u|^(2-α) →
    |ru/r+|u|⁻¹| ≤ (4*Cu+4*Cr)*|u|^(c^2) ∧
    |(rv/r-2*da/|u|)| ≤ (4*Cd+8*Cr)*(n*(1+|Λ|))*
      |u|^(1-α)*(|V|^(2*m-1)+|u|^(c^2+2)) := by
  intro c m u V r ru rv hm hmN ha hindex hu hu1 hV hr hrErr hru α J da hrv
  have hU0 : 0 < |u| := abs_pos.mpr hu.ne
  have hn0 : 0 ≤ n := by linarith
  have hq : (3 : ℝ)/4 ≤ c^2 := by
    have h := mul_le_mul_of_nonneg_right (show 4 ≤ 2*m by linarith)
      (sub_nonneg.mpr ha)
    linarith only [h,hindex]
  have hα : 1-α ≤ c^2 := by
    dsimp [α]
    nlinarith only [hq,sq_nonneg (c^2)]
  have hJ : 0 ≤ J := by dsimp [J]; positivity
  let κ := m*(4 : ℝ)^(-2*c^2)*|Λ| *(c^2+2)⁻¹
  have hκ : 0 ≤ κ := by dsimp [κ]; positivity
  have hκN : κ ≤ n*|Λ| := by
    have h4 : (4 : ℝ)^(-2*c^2) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos
      (by norm_num) (by nlinarith)
    have hinv : (c^2+2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by nlinarith)
    calc
      κ ≤ n*1*|Λ| *1 := by unfold κ; gcongr
      _ = _ := by ring
  have hdaEq : da = (J+κ*|u|^(c^2+2))/2 := by
    have H : 2*da/|u| = |u|⁻¹*J+κ*|u|^(c^2+1) := by
      simpa only [da,J,κ,mul_assoc] using
        (strip2B_realFirstStripWaveCoefficient (Λ := Λ) hu hV hindex)
    have hpow : |u|^(c^2+1)*|u| = |u|^(c^2+2) := by
      rw [← Real.rpow_add_one hU0.ne']; congr 1; ring
    have h := (div_eq_iff hU0.ne').mp H
    rw [add_mul, mul_assoc κ, hpow] at h
    have hz : |u|⁻¹*J*|u| = J := by field_simp
    rw [hz] at h
    linarith
  have hda : 0 ≤ da := by rw [hdaEq]; positivity
  have hdaN : da ≤ (n*(1+|Λ|))*(|V|^(2*m-1)+|u|^(c^2+2)) := by
    rw [hdaEq]
    have hN1 : n ≤ n*(1+|Λ|) := by nlinarith [mul_nonneg hn0 (abs_nonneg Λ)]
    have hN2 : n*|Λ| ≤ n*(1+|Λ|) := by nlinarith
    have H₁ := mul_le_mul_of_nonneg_right hN1 (Real.rpow_nonneg (abs_nonneg V) (2*m-1))
    have H₂ := mul_le_mul_of_nonneg_right (hκN.trans hN2) (Real.rpow_nonneg hU0.le (c^2+2))
    have H₃ := mul_le_mul_of_nonneg_right hmN (Real.rpow_nonneg (abs_nonneg V) (2*m-1))
    dsimp only [J]
    nlinarith only [H₁,H₂,H₃, mul_nonneg hκ (Real.rpow_nonneg hU0.le (c^2+2))]
  have hi := Riia291.incoming_coefficient_bound hU0 hu1 ha hCr hCu hr hrErr hru
  have ho := Riia291.outgoing_coefficient_bound hU0 hu1 hα hCr hCd hda hr hrErr hrv
  have he₁ : (|u|/2)⁻¹ * (-(1/2)) = -|u|⁻¹ := by field_simp
  have he₂ : (|u|/2)⁻¹ * da = 2*da/|u| := by field_simp
  rw [he₁, sub_neg_eq_add] at hi
  refine ⟨?_,?_⟩
  · simpa only [div_eq_mul_inv, mul_comm ru] using hi
  · rw [he₂] at ho
    calc
      _ ≤ (4*Cd+8*Cr)*da*|u|^(1-α) := by
        simpa only [div_eq_mul_inv, mul_comm rv] using ho
      _ ≤ (4*Cd+8*Cr)*((n*(1+|Λ|))*(|V|^(2*m-1)+|u|^(c^2+2)))*|u|^(1-α) := by gcongr
      _ = _ := by ring

end CriticalCollapse.Prio12
