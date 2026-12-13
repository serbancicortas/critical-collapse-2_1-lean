module

public import CriticalCollapse.Proofs.Reg41b.Along

@[expose] public section

namespace CriticalCollapse.B0

open Set

section
variable {R A : Set (ℝ × ℝ)} (hd : Reg41LocalDomain R A)

include hd in
/-- Graph node B0-REG41#S1-mixed-to-pure:
within-domain mixed partials commute at transport points of a locally smooth field. -/
theorem reg41Local_comm {f : ℝ × ℝ → ℝ} (hf : Reg41LocalSmooth R A f) :
    EqOn (partialV R (partialU R f)) (partialU R (partialV R f)) A := by
  intro p hp
  have hsymm : IsSymmSndFDerivWithinAt ℝ f R p :=
    (hf 2 p hp).isSymmSndFDerivWithinAt (by simp) hd.unique
      (hd.interiorDense (hd.subset hp)) (hd.subset hp)
  have hD : DifferentiableWithinAt ℝ (fderivWithin ℝ f R) R p :=
    ((hf 2 p hp).fderivWithin_right hd.unique (m := 1) (by norm_num)
      (hd.subset hp)).differentiableWithinAt one_ne_zero
  have key : ∀ e : ℝ × ℝ, fderivWithin ℝ (fun y => fderivWithin ℝ f R y e) R p =
      (ContinuousLinearMap.apply ℝ ℝ e).comp (fderivWithin ℝ (fderivWithin ℝ f R) R p) := by
    intro e
    exact (((ContinuousLinearMap.apply ℝ ℝ e).hasFDerivAt).comp_hasFDerivWithinAt p
      hD.hasFDerivWithinAt).fderivWithin (hd.unique p (hd.subset hp))
  unfold partialU partialV
  rw [key, key]
  simp only [ContinuousLinearMap.coe_comp, Function.comp_apply, ContinuousLinearMap.apply_apply]
  exact hsymm _ _

include hd in
/-- Graph node B0-REG41#S1-mixed-to-pure:
any two coordinate partials commute at transport points. -/
theorem reg41Local_partial_comm (b c : Bool) {f : ℝ × ℝ → ℝ} (hf : Reg41LocalSmooth R A f) :
    EqOn (reg41Partial b R (reg41Partial c R f))
      (reg41Partial c R (reg41Partial b R f)) A := by
  cases b <;> cases c
  · exact fun _ _ => rfl
  · simpa only [reg41Partial_true, reg41Partial_false] using reg41Local_comm hd hf
  · simpa only [reg41Partial_true, reg41Partial_false] using (reg41Local_comm hd hf).symm
  · exact fun _ _ => rfl

include hd in
/-- Graph node B0-REG41#S2-pure-u-derivatives:
pure words of locally smooth functions are locally smooth. -/
theorem reg41LocalSmooth_along (b : Bool) (j : ℕ) {f : ℝ × ℝ → ℝ}
    (hf : Reg41LocalSmooth R A f) : Reg41LocalSmooth R A (reg41Along R b j f) := by
  induction j with
  | zero => exact hf
  | succ j ih => exact reg41LocalSmooth_partial hd b ih

include hd in
/-- Graph node B0-REG41#S2-pure-u-derivatives:
a coordinate derivative commutes past an arbitrary pure word. -/
theorem reg41Local_along_partial_comm (b c : Bool) (j : ℕ) :
    ∀ {f : ℝ × ℝ → ℝ}, Reg41LocalSmooth R A f →
      EqOn (reg41Along R b j (reg41Partial c R f))
        (reg41Partial c R (reg41Along R b j f)) A := by
  induction j with
  | zero => intro f _; exact fun _ _ => rfl
  | succ j ih =>
    intro f hf
    change EqOn (reg41Partial b R (reg41Along R b j (reg41Partial c R f)))
      (reg41Partial c R (reg41Partial b R (reg41Along R b j f))) A
    exact (reg41Local_partial_congr hd b (ih hf)).trans
      (reg41Local_partial_comm hd b c (reg41LocalSmooth_along hd b j hf))

end

end CriticalCollapse.B0
