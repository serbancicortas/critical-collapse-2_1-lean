module

public import CriticalCollapse.Proofs.Pers259.InverseRadius
public import CriticalCollapse.Proofs.Gcc248.Locality
public import CriticalCollapse.Proofs.CextO2.ConeData
public import CriticalCollapse.Proofs.Ctx202.GaugeNorms

@[expose] public section
namespace CriticalCollapse.Pers259
open Set YClass Ctx202 CextO2 ZClass
open scoped ENNReal

/-- Graph node GT-CT-PERS-L, initial-cone base:
the linear model parameter v/2 has C³ norm at most one on intervals of width at most one. -/
theorem halfParameter_ckNorm {ℓ : ℝ} (hℓ : 0 < ℓ) (hℓ1 : ℓ ≤ 1) :
    ckNorm 3 ℓ (fun v : ℝ => v/2) ≤ 1 := by
  apply ckNorm_le (by norm_num)
  intro j hj x hx
  have he : (fun v : ℝ => v/2) = fun v : ℝ => (1/2)*id v := by funext v; simp only [id_eq]; ring
  rw [he,iteratedDerivWithin_const_mul_field,
    iteratedDerivWithin_id (h := uniqueDiffOn_Icc hℓ) (hx := hx)]
  interval_cases j <;> norm_num
  rw [abs_of_nonneg hx.1]
  linarith only [hx.2,hℓ1]

/-- Graph node GT-CT-PERS-L, initial-cone base:
the actual model cone has a uniform Y cap from the source area datum, with no finiteness
premise on a spacetime triangle. The harmless numerical coefficient is independent of width. -/
theorem gtCtPersL_initial_two_cap {Λ R α M ℓ : ℝ} {d : ℝ → ℝ}
    {D : Set (ℝ × ℝ)} {Ω r φ : ℝ × ℝ → ℝ}
    (hdev : IsDevelopment 2 Λ R d D Ω r φ)
    (hα : 1/2 < α ∧ α < 1) (hd : MemY α R d) (hNorm : yNorm α R d ≤ M)
    (hℓ : 0 < ℓ) (hℓ1 : ℓ ≤ 1) (hℓR : ℓ ≤ 2*R) :
    coneYSize α ℓ (modelConeData φ 0) ≤ ENNReal.ofReal (128*M) := by
  have hhalf : ContDiffOn ℝ 3 (fun v : ℝ => v/2) (Icc 0 ℓ) := by fun_prop
  have hdf (x : ℝ) (hx : x ∈ Icc (0:ℝ) ℓ) : derivWithin (fun v : ℝ => v/2) (Icc 0 ℓ) x = 1/2 :=
    ((hasDerivWithinAt_id x (Icc 0 ℓ)).div_const 2).derivWithin (uniqueDiffOn_Icc hℓ x hx)
  have hd' := memY_restrict hd (by positivity : 0 < ℓ/2) (by linarith only [hℓR] : ℓ/2 ≤ R)
  have hc := YClass.gtCtY2_reparam hα hhalf (by norm_num)
    (fun x hx => by rw [hdf x hx]; norm_num) (halfParameter_ckNorm hℓ hℓ1) hd'.1
  have he : EqOn (modelConeData φ 0) (d ∘ (fun v : ℝ => v/2)) (Icc 0 ℓ) := by
    intro v hv
    simpa only [modelConeData,zero_add,Function.comp_apply] using
      (hdev.2.2.2.2.2.2.2.2 (0,v) ⟨rfl,hv.1,hv.2.trans hℓR⟩).2
  rw [Gcc248.coneYSize_congr he,coneYSize_eq hc.1]
  apply ENNReal.ofReal_le_ofReal
  have hh : yNorm α (ℓ/2) d ≤ M := hd'.2.trans hNorm
  norm_num at hc
  exact hc.2.trans (mul_le_mul_of_nonneg_left hh (by norm_num))

end CriticalCollapse.Pers259
