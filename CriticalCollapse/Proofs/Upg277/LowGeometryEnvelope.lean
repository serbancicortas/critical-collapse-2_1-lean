module

public import CriticalCollapse.Proofs.BdBondi.Persistence

@[expose] public section
namespace CriticalCollapse.Upg277
open BdBondi

/-- Graph node C3-UPG(iv), low-scale envelope (619–622):
the explicit PERS geometry coefficient is monotone in the triangle scale,
so a numerical upper cap can be used without extending the actual domain. -/
theorem c3Upg_geometryBound_mono {K L a b : ℝ}
    (hK : 0 ≤ K) (hL : 0 ≤ L) (hab : a ≤ b) :
    geometryBound K a L ≤ geometryBound K b L := by
  unfold geometryBound lapseBound
  gcongr

/-- Graph node C3-UPG(iv), numerical low-geometry caps
(619–622): for a<=2CP the canonical radius low cap,
far length cap and second-gauge diameter cap have bounds using CP only.
This is a numerical envelope; no larger development domain is assumed. -/
theorem c3Upg_lowGeometry_envelope {C_P K L C a : ℝ}
    (hK : 0 ≤ K) (hL : 0 ≤ L) (ha : 0 ≤ a) (haP : a ≤ 2*C_P) :
    a*K+K+|geometryBound K a L|+C ≤
      (2*C_P)*K+K+geometryBound K (2*C_P) L+C ∧
    a+1 ≤ 2*C_P+1 ∧ 2*a+1 ≤ 4*C_P+1 := by
  have hg : 0 ≤ geometryBound K a L := by
    unfold geometryBound lapseBound
    positivity
  have hm := c3Upg_geometryBound_mono hK hL haP
  rw [abs_of_nonneg hg]
  refine ⟨?_,by linarith only [haP],by linarith only [haP]⟩
  have hk := mul_le_mul_of_nonneg_right haP hK
  linarith only [hm,hk]

end CriticalCollapse.Upg277
