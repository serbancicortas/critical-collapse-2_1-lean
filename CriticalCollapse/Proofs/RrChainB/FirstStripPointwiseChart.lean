module

public import CriticalCollapse.Proofs.RrChainB.Chart

@[expose] public section
namespace CriticalCollapse.RrChainB
open Set

/-- Graph node RR-64-B1, RR-64-B §3.5. On the corrected first-strip
chart, the scalar and mixed scalar weight comparisons are uniform over
the real index range. The lapse estimate uses its clean first derivative. -/
theorem rr64B1_pointwiseChartTransfer {H : ℝ → ℝ} {a b V m N x U Uc B : ℝ}
    (hb : b < 0) (hV : V ∈ Icc a b)
    (hH : ContinuousOn H (Icc a b)) (hSmall : ∀ t ∈ Icc a b, |H t| ≤ Real.log 2)
    (hm : 1 ≤ m) (hmN : m ≤ N) (hU : 0 < U) (hUc : 0 < Uc) (hB : 0 ≤ B)
    {φV φuV L Lc : ℝ}
    (hφ : |φV| ≤ B*(|V|^(m-1)*U^(-(1/2):ℝ)+U^(x+1)))
    (hφu : |φuV| ≤ B*(|V|^(m-1)*U^(-(3/2):ℝ)+U^x))
    (hL : |L|+|Lc| ≤ B*(U^(x+1)+|V|^(m-1)*Uc^(-(1/2):ℝ))) :
    let W := |renormalizedV H b V|
    let ρ := Real.exp (-H V)
    let C := 2*B*(2:ℝ)^N
    |ρ*φV| ≤ C*(W^(m-1)*U^(-(1/2):ℝ)+U^(x+1)) ∧
    |ρ*φuV| ≤ C*(W^(m-1)*U^(-(3/2):ℝ)+U^x) ∧
    |ρ*L|+|ρ*Lc| ≤ C*(U^(x+1)+W^(m-1)*Uc^(-(1/2):ℝ)) := by
  intro W ρ C
  have hW := (rrF1ChDef_comparability hb.le hV hH hSmall).1
  have hV₂ : |V| ≤ 2*W := by linarith only [hW]
  have hW₀ : 0 ≤ W := abs_nonneg _
  let J := (2:ℝ)^N
  have hJ : 1 ≤ J := Real.one_le_rpow (by norm_num) (by linarith only [hm,hmN])
  have hPower : |V|^(m-1) ≤ J*W^(m-1) := by
    calc
      _ ≤ (2*W)^(m-1) := Real.rpow_le_rpow (abs_nonneg _) hV₂ (by linarith only [hm])
      _ = (2:ℝ)^(m-1)*W^(m-1) := Real.mul_rpow (by norm_num) hW₀
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith only [hmN])) (by positivity)
  have hρ : ρ ≤ 2 := (rrF1ChDef_jacobianBounds (by simpa only [abs_neg] using hSmall V hV)).2
  have hρ₀ : 0 < ρ := Real.exp_pos _
  have hTransfer {p q k : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (hk : 0 ≤ k)
      (h : k ≤ B*(|V|^(m-1)*p+q)) : ρ*k ≤ C*(W^(m-1)*p+q) := by
    have hScale : |V|^(m-1)*p+q ≤ J*(W^(m-1)*p+q) := by
      have h₁ := mul_le_mul_of_nonneg_right hPower hp
      have h₂ := le_mul_of_one_le_left hq hJ
      nlinarith only [h₁,h₂]
    calc
      _ ≤ 2*k := mul_le_mul_of_nonneg_right hρ hk
      _ ≤ 2*(B*(|V|^(m-1)*p+q)) := mul_le_mul_of_nonneg_left h (by norm_num)
      _ ≤ 2*(B*(J*(W^(m-1)*p+q))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hScale hB) (by norm_num)
      _ = _ := by dsimp [C,J]; ring
  have hLc : |L|+|Lc| ≤ B*(|V|^(m-1)*Uc^(-(1/2):ℝ)+U^(x+1)) := by
    simpa only [add_comm] using hL
  have hLast := hTransfer (Real.rpow_nonneg hUc.le (-(1/2):ℝ))
    (Real.rpow_nonneg hU.le (x+1)) (add_nonneg (abs_nonneg L) (abs_nonneg Lc)) hLc
  rw [abs_mul,abs_mul,abs_mul,abs_mul,abs_of_pos hρ₀,← mul_add]
  exact ⟨hTransfer (Real.rpow_nonneg hU.le _) (Real.rpow_nonneg hU.le _) (abs_nonneg _) hφ,
    hTransfer (Real.rpow_nonneg hU.le _) (Real.rpow_nonneg hU.le _) (abs_nonneg _) hφu,
    by simpa only [add_comm] using hLast⟩

end CriticalCollapse.RrChainB
