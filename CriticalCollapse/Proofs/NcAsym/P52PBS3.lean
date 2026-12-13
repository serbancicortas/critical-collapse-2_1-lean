module

public import Mathlib

@[expose] public section

/-!
# Pointwise P52P bootstrap constants

Source: L.237-L.242 and L.346-L.353.
The estimates below are the i=0 preliminary bounds of section 2.3 restricted to
the backward rectangle `J_b(p)`, where `|u_*|≤|u|≤U≤1` and `0≤V≤1`.
-/

namespace CriticalCollapse
namespace NCAsym

/-- P52P-BS3: the constants chosen in the source satisfy its three lower/upper
bounds, from the preliminary estimates and U-1/U-3 smallness conditions. -/
theorem p52pBs3
    {C_H U uStar u V cSq delta1 delta2 r dvR dvR0 omega omega0 Omega2 Omega20 : ℝ}
    (hCH : 0 < C_H) (hUle : U ≤ 1)
    (huStar : uStar < 0) (huRange : u ≤ uStar) (huNeg : u < 0)
    (huSmall : |u| ≤ U) (hVle : V ≤ 1)
    (hcSq : 0 ≤ cSq) (hdelta1 : 0 < delta1) (hdelta2 : 0 < delta2)
    (hU1 : U ^ delta1 ≤ (2 * C_H)⁻¹)
    (hU3 : U ^ delta2 ≤ Real.log 2)
    (hRbase : (2 * C_H)⁻¹ * |u| ≤ r)
    (hA1 : |dvR - dvR0| ≤ V * |u| ^ (cSq + 2 + delta1))
    (hDvBase : C_H⁻¹ * |u| ^ (cSq + 2) ≤ dvR0)
    (hA2 : |omega - omega0| ≤ V * |u| ^ delta2)
    (hOmegaBase : Omega20 ≤ C_H * |u| ^ cSq)
    (hOmega0Def : Omega20 = Real.exp omega0)
    (hOmegaDef : Omega2 = Real.exp omega) :
    let r0 := (2 * C_H)⁻¹ * |uStar|
    let c0 := (2 * C_H)⁻¹ * |uStar| ^ (cSq + 2)
    let M := 2 * C_H
    r0 ≤ r ∧ c0 ≤ dvR ∧ Omega2 ≤ M := by
  dsimp
  have huAbsPos : 0 < |u| := abs_pos.mpr huNeg.ne
  have huStarAbs : |uStar| ≤ |u| := by
    rw [abs_of_neg huNeg, abs_of_neg huStar]
    linarith [huRange]
  have huAbsLe : |u| ≤ 1 := le_trans huSmall hUle
  have hpowPos1 : 0 < cSq + 2 + delta1 := by positivity
  have hpowPos2 : 0 < cSq + 2 := by positivity
  have hpow : |u| ^ (cSq + 2 + delta1) ≤
      |u| ^ (cSq + 2) * U ^ delta1 := by
    rw [show cSq + 2 + delta1 = (cSq + 2) + delta1 by ring,
      Real.rpow_add huAbsPos]
    exact mul_le_mul (le_refl _) (Real.rpow_le_rpow (abs_nonneg _) huSmall hdelta1.le)
      (Real.rpow_nonneg (abs_nonneg _) _) (by positivity)
  have herror : |dvR - dvR0| ≤ (2 * C_H)⁻¹ * |u| ^ (cSq + 2) := by
    calc
      |dvR - dvR0| ≤ V * |u| ^ (cSq + 2 + delta1) := hA1
      _ ≤ |u| ^ (cSq + 2 + delta1) := by
        exact mul_le_of_le_one_left (Real.rpow_nonneg (abs_nonneg _) _) hVle
      _ ≤ |u| ^ (cSq + 2) * U ^ delta1 := hpow
      _ ≤ |u| ^ (cSq + 2) * (2 * C_H)⁻¹ := by
        exact mul_le_mul_of_nonneg_left hU1 (Real.rpow_nonneg (abs_nonneg _) _)
      _ = (2 * C_H)⁻¹ * |u| ^ (cSq + 2) := by ring
  have hbasePow : C_H⁻¹ * |u| ^ (cSq + 2) ≤ dvR0 := hDvBase
  have hpowStar : |uStar| ^ (cSq + 2) ≤ |u| ^ (cSq + 2) :=
    Real.rpow_le_rpow (abs_nonneg _) huStarAbs hpowPos2.le
  have hr0 : (2 * C_H)⁻¹ * |uStar| ≤ r :=
    le_trans (mul_le_mul_of_nonneg_left huStarAbs (by positivity)) hRbase
  have hc0 : (2 * C_H)⁻¹ * |uStar| ^ (cSq + 2) ≤ dvR := by
    have hdiffLower : -(dvR - dvR0) ≤ |dvR - dvR0| := neg_le_abs _
    have hcoef : C_H⁻¹ = 2 * (2 * C_H)⁻¹ := by field_simp
    have hmid : (2 * C_H)⁻¹ * |u| ^ (cSq + 2) ≤ dvR := by
      rw [hcoef] at hDvBase
      nlinarith [hDvBase, herror, hdiffLower]
    exact le_trans (mul_le_mul_of_nonneg_left hpowStar (by positivity)) hmid
  have hpowSmall : |u| ^ delta2 ≤ Real.log 2 :=
    le_trans (Real.rpow_le_rpow (abs_nonneg _) huSmall hdelta2.le) hU3
  have hOmegaBaseLog : omega0 ≤ Real.log C_H + cSq * Real.log |u| := by
    have hbasePos : 0 < Omega20 := by rw [hOmega0Def]; exact Real.exp_pos _
    have hboundPos : 0 < C_H * |u| ^ cSq := mul_pos hCH (Real.rpow_pos_of_pos huAbsPos _)
    have hlog := Real.log_le_log hbasePos hOmegaBase
    rw [hOmega0Def, Real.log_exp,
      Real.log_mul (ne_of_gt hCH) (ne_of_gt (Real.rpow_pos_of_pos huAbsPos _)),
      Real.log_rpow huAbsPos] at hlog
    nlinarith
  have hOmegaDiff : omega - omega0 ≤ |u| ^ delta2 := by
    have hAbs : omega - omega0 ≤ |omega - omega0| := le_abs_self _
    calc
      omega - omega0 ≤ |omega - omega0| := hAbs
      _ ≤ V * |u| ^ delta2 := hA2
      _ ≤ |u| ^ delta2 := by
        exact mul_le_of_le_one_left (Real.rpow_nonneg (abs_nonneg _) _) hVle
  have hOmegaLog : omega ≤ Real.log C_H + cSq * Real.log |u| + |u| ^ delta2 := by
    linarith [hOmegaBaseLog, hOmegaDiff]
  have hOmega : Omega2 ≤ 2 * C_H := by
    rw [hOmegaDef]
    have hlog : omega ≤ Real.log (2 * C_H) := by
      calc
        omega ≤ Real.log C_H + cSq * Real.log |u| + |u| ^ delta2 := hOmegaLog
        _ ≤ Real.log C_H + Real.log 2 := by
          have huLog : Real.log |u| ≤ 0 := Real.log_nonpos (by norm_num) huAbsLe
          nlinarith [mul_nonpos_of_nonneg_of_nonpos hcSq huLog, hpowSmall]
        _ = Real.log (2 * C_H) := by
          rw [Real.log_mul (by norm_num) (ne_of_gt hCH)]
          ring
    rw [← Real.exp_log (by positivity : 0 < 2 * C_H)]
    exact Real.exp_le_exp.mpr hlog
  exact ⟨hr0, hc0, hOmega⟩

end NCAsym
end CriticalCollapse
