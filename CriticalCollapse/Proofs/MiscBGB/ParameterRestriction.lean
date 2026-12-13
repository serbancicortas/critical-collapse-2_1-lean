module

public import CriticalCollapse.Proofs.MiscBGB.ParameterGeometry
public import CriticalCollapse.Proofs.Model2.Restrict
public import CriticalCollapse.Proofs.R1fu287.Main

@[expose] public section

namespace CriticalCollapse.MiscBGB

open Set Ri211

/-- U9-BG source coefficient (RR-63A-CLOSE L265): lowering z by one
divides K by exactly four. -/
theorem u9Bg_enlarged_coefficient (c Lambda : ℝ) :
    (4 : ℝ) ^ (zC c - 1) * |Lambda| ^ (1 / c ^ 2) =
      ((4 : ℝ) ^ zC c * |Lambda| ^ (1 / c ^ 2)) / 4 := by
  rw [Real.rpow_sub (by norm_num : (0 : ℝ) < 4), Real.rpow_one]
  ring

/-- U9-BG original-region restriction (RR-63A-CLOSE L275):
the original Region I lies in the enlarged one. -/
theorem u9Bg_original_subset {c Lambda uIn : ℝ} (hLambda : Lambda < 0) :
    regionK (c ^ 2) ((4 : ℝ) ^ zC c * |Lambda| ^ (1 / c ^ 2)) uIn ⊆
      regionK (c ^ 2) ((4 : ℝ) ^ (zC c - 1) * |Lambda| ^ (1 / c ^ 2)) uIn := by
  intro p hp
  refine ⟨hp.1, hp.2.1, hp.2.2.1, ?_⟩
  have hLp : 0 < |Lambda| := abs_pos.mpr hLambda.ne
  have hK : 0 ≤ (4 : ℝ) ^ zC c * |Lambda| ^ (1 / c ^ 2) := by positivity
  rw [u9Bg_enlarged_coefficient]
  have hpow : 0 ≤ |p.1| ^ (c ^ 2 + 2) := by positivity
  have hh := hp.2.2.2
  nlinarith only [hh, mul_nonneg hK hpow]

end CriticalCollapse.MiscBGB
