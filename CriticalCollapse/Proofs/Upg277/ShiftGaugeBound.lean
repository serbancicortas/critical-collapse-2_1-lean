module

public import CriticalCollapse.Proofs.Upg277.BottomSupBound

@[expose] public section
namespace CriticalCollapse.Upg277
open Set YClass ZClass
open scoped ENNReal Pointwise

/-- Graph node C3-UPG(iv), physical-to-model gauge bookkeeping
(619–622): translating the physical radius chart
and multiplying by two supplies all model-gauge jets and its fourth
Holder cap with exact numerical factors. -/
theorem c3Upg_shiftGauge_bounds {u l c H T F β : ℝ} {χ : ℝ → ℝ}
    (_hl : 0 < l) (hF : 0 ≤ F) (hχ : ContDiffOn ℝ 4 χ (Icc 0 l))
    (hcap : ∀ x ∈ Icc 0 l,
      c ≤ derivWithin χ (Icc 0 l) x ∧ derivWithin χ (Icc 0 l) x ≤ c⁻¹ ∧
      |iteratedDerivWithin 2 χ (Icc 0 l) x| ≤ H ∧
      |iteratedDerivWithin 3 χ (Icc 0 l) x| ≤ H ∧
      |iteratedDerivWithin 4 χ (Icc 0 l) x| ≤ T)
    (hHol : holderSemi1 β (Icc 0 l) (iteratedDerivWithin 4 χ (Icc 0 l)) ≤ ENNReal.ofReal F) :
    let G := fun v => 2*χ (v-u)
    ContDiffOn ℝ 4 G (Icc u (u+l)) ∧
      (∀ v ∈ Icc u (u+l),
        2*c ≤ derivWithin G (Icc u (u+l)) v ∧ derivWithin G (Icc u (u+l)) v ≤ 2*c⁻¹ ∧
        |iteratedDerivWithin 2 G (Icc u (u+l)) v| ≤ 2*H ∧
        |iteratedDerivWithin 3 G (Icc u (u+l)) v| ≤ 2*H ∧
        |iteratedDerivWithin 4 G (Icc u (u+l)) v| ≤ 2*T) ∧
      holderSemi1 β (Icc u (u+l)) (iteratedDerivWithin 4 G (Icc u (u+l))) ≤ ENNReal.ofReal (2*F) := by
  dsimp only
  have hm : MapsTo (fun v : ℝ => v-u) (Icc u (u+l)) (Icc 0 l) := by
    intro v hv
    exact ⟨by linarith [hv.1],by linarith [hv.2]⟩
  have he : -u +ᵥ Icc u (u+l)=Icc (0:ℝ) l := by
    ext x
    constructor
    · rintro ⟨v,hv,rfl⟩
      simp only [vadd_eq_add]
      exact ⟨by linarith [hv.1],by linarith [hv.2]⟩
    · intro hx
      exact ⟨u+x,⟨by linarith [hx.1],by linarith [hx.2]⟩,by simp [vadd_eq_add]⟩
  have hj (j : ℕ) (v : ℝ) :
      iteratedDerivWithin j (fun v => 2*χ (v-u)) (Icc u (u+l)) v =
        2*iteratedDerivWithin j χ (Icc 0 l) (v-u) := by
    rw [iteratedDerivWithin_const_mul_field,iteratedDerivWithin_comp_sub_const,he]
  refine ⟨contDiffOn_const.mul (hχ.comp (by fun_prop) hm),?_,?_⟩
  · intro v hv
    have hj1 : derivWithin (fun v => 2*χ (v-u)) (Icc u (u+l)) v = 2*derivWithin χ (Icc 0 l) (v-u) := by
      simpa only [iteratedDerivWithin_one] using hj 1 v
    rw [hj1,hj 2 v,hj 3 v,hj 4 v]
    simp only [abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)]
    exact ⟨mul_le_mul_of_nonneg_left (hcap _ (hm hv)).1 (by norm_num),
      mul_le_mul_of_nonneg_left (hcap _ (hm hv)).2.1 (by norm_num),
      mul_le_mul_of_nonneg_left (hcap _ (hm hv)).2.2.1 (by norm_num),
      mul_le_mul_of_nonneg_left (hcap _ (hm hv)).2.2.2.1 (by norm_num),
      mul_le_mul_of_nonneg_left (hcap _ (hm hv)).2.2.2.2 (by norm_num)⟩
  · apply CextO2.holderSemi1_le_of_pair_bound
    intro x hx y hy _
    rw [hj 4 x,hj 4 y,← mul_sub,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)]
    have hh := mul_le_mul_of_nonneg_left (holder1_pairs_of_le hF hHol _ (hm hx) _ (hm hy))
      (by norm_num : (0:ℝ) ≤ 2)
    simpa only [sub_sub_sub_cancel_right,mul_assoc] using hh

end CriticalCollapse.Upg277
