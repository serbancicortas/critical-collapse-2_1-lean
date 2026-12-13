module

public import Mathlib
public import CriticalCollapse.Proofs.CextO2.ConeData

@[expose] public section
namespace CriticalCollapse.Upg277
open Set

/-- Graph node H4-GLUE, one-sided singular derivative estimate
: continuity at zero and a derivative bounded
by C(1+t^(alpha-1)) give the explicit power increment. At alpha=14/23
this is precisely the printed integrable fourth-derivative exponent.
All differentiability hypotheses are within the closed source interval. -/
theorem h4Glue_singular_increment_nonneg {a b α C : ℝ} {f f' : ℝ → ℝ}
    (ha : 0 ≤ a) (hab : a < b) (hα : 0 < α) (hα1 : α ≤ 1) (hC : 0 ≤ C)
    (hf : ContinuousOn f (Icc a b))
    (hd : ∀ t ∈ Ioo a b, HasDerivWithinAt f (f' t) (Icc a b) t)
    (hb : ∀ t ∈ Ioo a b, |f' t| ≤ C*(1+t^(α-1))) :
    |f b-f a| ≤ C*((b-a)+(b-a)^α/α) := by
  let P := fun t : ℝ => C*(t+t^α/α)
  have hP : Continuous P := continuous_const.mul
    (continuous_id.add ((Real.continuous_rpow_const hα.le).div_const α))
  have hPd (t : ℝ) (ht : t ∈ Ioo a b) :
      HasDerivAt P (C*(1+t^(α-1))) t := by
    have ht0 : 0 < t := ha.trans_lt ht.1
    have hp := Real.hasDerivAt_rpow_const (p := α) (Or.inl ht0.ne')
    have hh : HasDerivAt P (C*(1+α*t^(α-1)/α)) t :=
      ((hasDerivAt_id t).add (hp.div_const α)).const_mul C
    convert hh using 1
    field_simp [hα.ne']
  have hUp : AntitoneOn (fun t => f t-P t) (Icc a b) := by
    apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc a b) (hf.sub hP.continuousOn)
      (f' := fun t => f' t-C*(1+t^(α-1)))
    · intro t ht
      have ht' : t ∈ Ioo a b := by simpa only [interior_Icc] using ht
      exact ((hd t ht').mono interior_subset).sub (hPd t ht').hasDerivWithinAt
    · intro t ht
      have ht' : t ∈ Ioo a b := by simpa only [interior_Icc] using ht
      linarith [le_abs_self (f' t),hb t ht']
  have hLo : MonotoneOn (fun t => f t+P t) (Icc a b) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc a b) (hf.add hP.continuousOn)
      (f' := fun t => f' t+C*(1+t^(α-1)))
    · intro t ht
      have ht' : t ∈ Ioo a b := by simpa only [interior_Icc] using ht
      exact ((hd t ht').mono interior_subset).add (hPd t ht').hasDerivWithinAt
    · intro t ht
      have ht' : t ∈ Ioo a b := by simpa only [interior_Icc] using ht
      linarith [neg_abs_le (f' t),hb t ht']
  have hu := hUp (left_mem_Icc.mpr hab.le) (right_mem_Icc.mpr hab.le) hab.le
  have hl := hLo (left_mem_Icc.mpr hab.le) (right_mem_Icc.mpr hab.le) hab.le
  have habs : |f b-f a| ≤ P b-P a := abs_le.mpr ⟨by linarith,by linarith⟩
  have hp := Real.rpow_add_le_add_rpow ha (sub_nonneg.mpr hab.le) hα.le hα1
  rw [add_sub_cancel] at hp
  have hpow : b^α-a^α ≤ (b-a)^α := by linarith
  have hdiv := div_le_div_of_nonneg_right hpow hα.le
  calc |f b-f a| ≤ P b-P a := habs
    _ = C*((b-a)+(b^α-a^α)/α) := by dsimp [P]; ring
    _ ≤ C*((b-a)+(b-a)^α/α) := mul_le_mul_of_nonneg_left (add_le_add le_rfl hdiv) hC

/-- Graph node H4-GLUE, the n=4 endpoint exponent
: the singular fourth-derivative exponent
-9/23 integrates to the source third-jet exponent 14/23 on either
nonnegative one-sided interval, including the zero endpoint. -/
theorem h4Glue_fourth_n4_increment {a b C : ℝ} {f f' : ℝ → ℝ}
    (ha : 0 ≤ a) (hab : a < b) (hC : 0 ≤ C)
    (hf : ContinuousOn f (Icc a b))
    (hd : ∀ t ∈ Ioo a b, HasDerivWithinAt f (f' t) (Icc a b) t)
    (hb : ∀ t ∈ Ioo a b, |f' t| ≤ C*(1+t^(-(9/23:ℝ)))) :
    |f b-f a| ≤ C*((b-a)+(23/14:ℝ)*(b-a)^(14/23:ℝ)) := by
  have h := h4Glue_singular_increment_nonneg ha hab (by norm_num : (0:ℝ)<14/23)
    (by norm_num : (14/23:ℝ)≤1) hC hf hd (by simpa only [show (14/23:ℝ)-1= -(9/23:ℝ) by norm_num] using hb)
  convert h using 1
  ring

/-- Graph node H4-GLUE, one-sided Holder estimate: an integrable power bound for the derivative gives a
uniform pairwise Holder constant on the entire nonnegative interval,
including zero. No derivative at the singular endpoint is assumed. -/
theorem h4Glue_holder_nonneg {L α C : ℝ} {f f' : ℝ → ℝ}
    (hL : 0 < L) (hα : 0 < α) (hα1 : α ≤ 1) (hC : 0 ≤ C)
    (hf : ContinuousOn f (Icc 0 L))
    (hd : ∀ t ∈ Ioc 0 L, HasDerivWithinAt f (f' t) (Icc 0 L) t)
    (hb : ∀ t ∈ Ioc 0 L, |f' t| ≤ C*(1+t^(α-1))) :
    ∀ x ∈ Icc 0 L, ∀ y ∈ Icc 0 L,
      |f x-f y| ≤ C*(L^(1-α)+1/α)*|x-y|^α := by
  have hord : ∀ x ∈ Icc 0 L, ∀ y ∈ Icc 0 L, x < y →
      |f y-f x| ≤ C*(L^(1-α)+1/α)*|y-x|^α := by
    intro x hx y hy hxy
    have hsub : Icc x y ⊆ Icc 0 L := Icc_subset_Icc hx.1 hy.2
    have hi := h4Glue_singular_increment_nonneg hx.1 hxy hα hα1 hC (hf.mono hsub)
      (fun t ht => (hd t ⟨hx.1.trans_lt ht.1,ht.2.le.trans hy.2⟩).mono hsub)
      (fun t ht => hb t ⟨hx.1.trans_lt ht.1,ht.2.le.trans hy.2⟩)
    have hD : 0 < y-x := sub_pos.mpr hxy
    have hDl : y-x ≤ L := by linarith only [hy.2,hx.1]
    have he : y-x=(y-x)^(1-α)*(y-x)^α := by rw [← Real.rpow_add hD]; simp
    have hlin : y-x ≤ L^(1-α)*(y-x)^α := by
      calc y-x=(y-x)^(1-α)*(y-x)^α := he
        _ ≤ L^(1-α)*(y-x)^α := by gcongr
    rw [abs_of_pos hD]
    calc |f y-f x| ≤ C*((y-x)+(y-x)^α/α) := hi
      _ ≤ C*(L^(1-α)*(y-x)^α+(y-x)^α/α) := mul_le_mul_of_nonneg_left (add_le_add hlin le_rfl) hC
      _ = _ := by ring
  intro x hx y hy
  rcases lt_trichotomy x y with hxy | heq | hyx
  · simpa only [abs_sub_comm] using hord x hx y hy hxy
  · rw [heq,sub_self,abs_zero]
    positivity
  · exact hord y hy x hx hyx

end CriticalCollapse.Upg277
