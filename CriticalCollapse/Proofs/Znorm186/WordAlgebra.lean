module

public import CriticalCollapse.Proofs.Znorm186.Algebra
public import CriticalCollapse.Proofs.ReadyD179.Words

@[expose] public section
namespace CriticalCollapse.Znorm186
open Set ZClass ReadyD179 Loc4 Loc4b Flat
open scoped ENNReal

/-- Graph nodes C3X-H2 and C3X-H3 (367–370):
ordered within-domain words preserve equality on the domain. -/
theorem flatWord_congr {D : Set (ℝ × ℝ)} {f g : ℝ × ℝ → ℝ}
    (h : EqOn f g D) (w : List Bool) :
    EqOn (flatWordDerivative D w f) (flatWordDerivative D w g) D := by
  induction w generalizing f g with
  | nil => exact h
  | cons b w ih =>
    cases b
    · exact ih (GC3.pd_congr h false)
    · exact ih (GC3.pd_congr h true)

/-- Graph nodes C3X-H2 and C3X-H3 (367–370):
ordered derivative words distribute over sums with exactly the available
within-domain classical regularity. -/
theorem flatWord_add {D : Set (ℝ × ℝ)} (hD : UniqueDiffOn ℝ D)
    (w : List Bool) {f g : ℝ × ℝ → ℝ}
    (hf : ContDiffOn ℝ w.length f D) (hg : ContDiffOn ℝ w.length g D) :
    EqOn (flatWordDerivative D w (fun p => f p+g p))
      (fun p => flatWordDerivative D w f p+flatWordDerivative D w g p) D := by
  induction w generalizing f g with
  | nil => intro p _hp; rfl
  | cons b w ih =>
    have hf' : ContDiffOn ℝ (w.length+1 : ℕ) f D := by simpa only [List.length_cons,Nat.add_comm] using hf
    have hg' : ContDiffOn ℝ (w.length+1 : ℕ) g D := by simpa only [List.length_cons,Nat.add_comm] using hg
    have hlin := GC3.pd_add hD (hf'.differentiableOn (by norm_cast))
      (hg'.differentiableOn (by norm_cast)) b
    have htail := flatWord_congr hlin w
    have hsum := ih (GC3.pd_contDiffOn hD hf' b) (GC3.pd_contDiffOn hD hg' b)
    intro p hp
    cases b <;> exact (htail hp).trans (hsum hp)

/-- Graph nodes C3X-H2 and C3X-H3 (367–370):
the full ordered top Z seminorm is subadditive for C^n functions. -/
theorem zTop_add {D : Set (ℝ × ℝ)} {α : ℝ} {n : ℕ}
    (hD : UniqueDiffOn ℝ D) {f g : ℝ × ℝ → ℝ}
    (hf : ContDiffOn ℝ n f D) (hg : ContDiffOn ℝ n g D) :
    zTop n α D (fun p => f p+g p) ≤ zTop n α D f+zTop n α D g := by
  unfold zTop
  refine iSup_le fun w => ?_
  have hlin := flatWord_add hD (List.ofFn w) (by simpa using hf) (by simpa using hg)
  rw [C3Ab3Full.zSemi_congr hlin]
  exact (zSemi_add_le α D _ _).trans (add_le_add
    (le_iSup (fun v : Fin n → Bool => zSemi α D (flatWordDerivative D (List.ofFn v) f)) w)
    (le_iSup (fun v : Fin n → Bool => zSemi α D (flatWordDerivative D (List.ofFn v) g)) w))

end CriticalCollapse.Znorm186
