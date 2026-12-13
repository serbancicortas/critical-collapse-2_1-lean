module

public import CriticalCollapse.Proofs.BnChainB.CoveringClosedRange

@[expose] public section
namespace CriticalCollapse.BnChainB
open Set Elem

/-- Graph node BN-10 (BRANCH-NEGATIVE L.316–326; COVERING L.33–43).
The canonical covering width and its midpoint are strictly ordered,
with the simplified D6 formula when the exterior cap equals V0. -/
theorem bn10_canonical_width {n : ℕ} {κ C V0 : ℝ}
    (hκ : 0 < κ) (hC : 0 < C) (hV0 : 0 < V0) :
    let k₁ := min 1 (κ/(2*C))*(4 : ℝ)^(-(b0c n^2+2))
    let Vsharp := min (k₁*V0/2) V0
    let Vflat := Vsharp/2
    0 < Vflat ∧ Vflat < Vsharp ∧ Vsharp < V0 ∧ Vsharp = k₁*V0/2 := by
  let exponent : ℝ := -(b0c n ^ (2 : ℕ) + 2)
  let k₁ := min 1 (κ/(2*C))*(4 : ℝ)^exponent
  have hpowPos : 0 < (4 : ℝ)^exponent := Real.rpow_pos_of_pos (by norm_num) _
  have hpowLe : (4 : ℝ)^exponent ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos
    (by norm_num) (neg_nonpos.mpr (by positivity))
  have hmin : 0 < min 1 (κ/(2*C)) := lt_min zero_lt_one (by positivity)
  have hkPos : 0 < k₁ := mul_pos hmin hpowPos
  have hkLe : k₁ ≤ 1 := by
    simpa only [one_mul] using
      mul_le_mul (min_le_left 1 (κ/(2*C))) hpowLe hpowPos.le (zero_le_one : (0:ℝ) ≤ 1)
  have hSharp : k₁*V0/2 < V0 := by
    linarith [mul_le_mul_of_nonneg_right hkLe hV0.le]
  change 0 < min (k₁*V0/2) V0 / 2 ∧ min (k₁*V0/2) V0 / 2 < min (k₁*V0/2) V0 ∧
    min (k₁*V0/2) V0 < V0 ∧ min (k₁*V0/2) V0 = k₁*V0/2
  rw [min_eq_left hSharp.le]
  have hPos : 0 < k₁*V0/2 := by positivity
  exact ⟨by positivity,by linarith,hSharp,rfl⟩

end CriticalCollapse.BnChainB
