module

public import CriticalCollapse.Proofs.Axc3.Algebra
public import CriticalCollapse.Proofs.Elem.LoopBanach

@[expose] public section

namespace CriticalCollapse.Bnc04b

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The order-three loop on `(T₂,T₃)`, as in.
The carrier `E` can be the Banach space of bounded functions on the punctured quadrant. -/
noncomputable def thirdLoop (A23 A32 : E →L[ℝ] E) : (E × E) →L[ℝ] (E × E) :=
  (A23.comp (ContinuousLinearMap.snd ℝ E E)).prod
    (A32.comp (ContinuousLinearMap.fst ℝ E E))

/-- The full block operator on `((T₂,T₃),(T₁,T₀))`,.
Its last two rows are the source's back-substitution maps. -/
noncomputable def thirdBlock (L : (E × E) →L[ℝ] (E × E)) (C D : E →L[ℝ] E) :
    ((E × E) × (E × E)) →L[ℝ] ((E × E) × (E × E)) :=
  (L.comp (ContinuousLinearMap.fst ℝ (E × E) (E × E))).prod
    ((C.comp ((ContinuousLinearMap.fst ℝ E E).comp
      (ContinuousLinearMap.fst ℝ (E × E) (E × E)))).prod
    (D.comp ((ContinuousLinearMap.fst ℝ E E).comp
      (ContinuousLinearMap.snd ℝ (E × E) (E × E)))))

/-- The explicit inverse obtained by solving the loop and back-substituting,
. Here `B` is the inverse of `I-L`. -/
noncomputable def thirdResolvent (B : (E × E) →L[ℝ] (E × E)) (C D : E →L[ℝ] E) :
    ((E × E) × (E × E)) →L[ℝ] ((E × E) × (E × E)) :=
  let F := ContinuousLinearMap.fst ℝ (E × E) (E × E)
  let S := ContinuousLinearMap.snd ℝ (E × E) (E × E)
  let P := ContinuousLinearMap.fst ℝ E E
  let Q := ContinuousLinearMap.snd ℝ E E
  let H := C.comp (P.comp (B.comp F)) + P.comp S
  (B.comp F).prod (H.prod (D.comp H + Q.comp S))

/-- Evaluation of the loop from. -/
@[simp] theorem thirdLoop_apply (A23 A32 : E →L[ℝ] E) (z : E × E) :
    thirdLoop A23 A32 z = (A23 z.2, A32 z.1) := rfl

/-- Evaluation of the block from. -/
@[simp] theorem thirdBlock_apply (L : (E × E) →L[ℝ] (E × E)) (C D : E →L[ℝ] E)
    (z : (E × E) × (E × E)) : thirdBlock L C D z = (L z.1, (C z.1.1, D z.2.1)) := rfl

/-- Evaluation of back-substitution from. -/
@[simp] theorem thirdResolvent_apply (B : (E × E) →L[ℝ] (E × E))
    (C D : E →L[ℝ] E) (z : (E × E) × (E × E)) :
    thirdResolvent B C D z =
      (B z.1, (C (B z.1).1 + z.2.1, D (C (B z.1).1 + z.2.1) + z.2.2)) := rfl

/-- Graph node BNC09-04, block algebra:
a two-sided loop inverse yields a two-sided inverse of the full order-three block. -/
theorem bnc0904_block_inverse (L B : (E × E) →L[ℝ] (E × E)) (C D : E →L[ℝ] E)
    (hLB : (1-L)*B = 1) (hBL : B*(1-L) = 1) :
    (1-thirdBlock L C D)*thirdResolvent B C D = 1 ∧
      thirdResolvent B C D*(1-thirdBlock L C D) = 1 := by
  have hleft (z : E × E) : B z - L (B z) = z := by
    have h := congrArg (fun T : (E × E) →L[ℝ] (E × E) => T z) hLB
    simpa using h
  have hright (z : E × E) : B (z - L z) = z := by
    have h := congrArg (fun T : (E × E) →L[ℝ] (E × E) => T z) hBL
    simpa using h
  constructor
  · apply ContinuousLinearMap.ext
    intro z
    change thirdResolvent B C D z - thirdBlock L C D (thirdResolvent B C D z) = z
    apply Prod.ext
    · change B z.1 - L (B z.1) = z.1
      exact hleft z.1
    · apply Prod.ext <;> simp
  · apply ContinuousLinearMap.ext
    intro z
    change thirdResolvent B C D (z - thirdBlock L C D z) = z
    simp only [thirdBlock_apply, thirdResolvent_apply, Prod.fst_sub, Prod.snd_sub, hright]
    apply Prod.ext
    · rfl
    · apply Prod.ext <;> simp

/-- Graph node BNC09-04: the source one-step row bounds
imply the loop bound `5c` in the product sup norm. -/
theorem bnc0904_loop_norm (A23 A32 : E →L[ℝ] E) {c : ℝ} (hc : 0 ≤ c)
    (h23 : ‖A23‖ ≤ c/5) (h32 : ‖A32‖ ≤ 5*c) : ‖thirdLoop A23 A32‖ ≤ 5*c := by
  apply (thirdLoop A23 A32).opNorm_le_bound (by positivity)
  intro z
  rw [thirdLoop_apply]
  apply norm_prod_le_iff.mpr
  constructor
  · calc
      ‖A23 z.2‖ ≤ ‖A23‖ * ‖z.2‖ := A23.le_opNorm _
      _ ≤ (5*c) * ‖z‖ := mul_le_mul (h23.trans (by linarith))
        (norm_snd_le z) (norm_nonneg _) (by positivity)
  · calc
      ‖A32 z.1‖ ≤ ‖A32‖ * ‖z.1‖ := A32.le_opNorm _
      _ ≤ (5*c) * ‖z‖ := mul_le_mul h32 (norm_fst_le z) (norm_nonneg _) (by positivity)

/-- An explicit permissible `C_*(c)` from the back-substitution of. No geometric or edge-data constant occurs in this expression. -/
def thirdResolventBound (c : ℝ) : ℝ :=
  2*(1+5*c) + (c*(2*(1+5*c))+1) + (5*c*(c*(2*(1+5*c))+1)+1)

/-- Graph node BNC09-04, norm step:
a loop inverse bounded by `2(1+5c)` and the two source row bounds give
the stated full block resolvent bound depending only on `c`. -/
theorem bnc0904_backSubstitution_norm (B : (E × E) →L[ℝ] (E × E)) (C D : E →L[ℝ] E)
    {c : ℝ} (hc : 0 ≤ c) (hB : ‖B‖ ≤ 2*(1+5*c))
    (hC : ‖C‖ ≤ c) (hD : ‖D‖ ≤ 5*c) :
    ‖thirdResolvent B C D‖ ≤ thirdResolventBound c := by
  let K := 2*(1+5*c)
  let H := c*K+1
  let J := 5*c*H+1
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hH : 0 ≤ H := by dsimp [H]; positivity
  have hJ : 0 ≤ J := by dsimp [J]; positivity
  have hbound : thirdResolventBound c = K+H+J := rfl
  rw [hbound]
  apply (thirdResolvent B C D).opNorm_le_bound (by positivity)
  intro z
  have h0 := norm_nonneg z
  have hb : ‖B z.1‖ ≤ K*‖z‖ :=
    (B.le_opNorm _).trans (mul_le_mul hB (norm_fst_le z) (norm_nonneg _) hK)
  have hh : ‖C (B z.1).1 + z.2.1‖ ≤ H*‖z‖ := by
    calc
      _ ≤ ‖C (B z.1).1‖ + ‖z.2.1‖ := norm_add_le _ _
      _ ≤ c*(K*‖z‖) + ‖z‖ := add_le_add
        ((C.le_opNorm _).trans (mul_le_mul hC ((norm_fst_le _).trans hb)
          (norm_nonneg _) hc)) ((norm_fst_le _).trans (norm_snd_le z))
      _ = H*‖z‖ := by dsimp [H]; ring
  have hj : ‖D (C (B z.1).1 + z.2.1) + z.2.2‖ ≤ J*‖z‖ := by
    calc
      _ ≤ ‖D (C (B z.1).1 + z.2.1)‖ + ‖z.2.2‖ := norm_add_le _ _
      _ ≤ (5*c)*(H*‖z‖) + ‖z‖ := add_le_add
        ((D.le_opNorm _).trans (mul_le_mul hD hh (norm_nonneg _) (by positivity)))
        ((norm_snd_le _).trans (norm_snd_le z))
      _ = J*‖z‖ := by dsimp [J]; ring
  rw [thirdResolvent_apply]
  apply norm_prod_le_iff.mpr
  refine ⟨hb.trans ?_, norm_prod_le_iff.mpr ⟨hh.trans ?_, hj.trans ?_⟩⟩ <;> nlinarith

/-- Graph node BNC09-04: the square of the off-diagonal
loop is bounded by the larger of its two composed row norms. -/
theorem bnc0904_loop_square_norm (A23 A32 : E →L[ℝ] E) :
    ‖thirdLoop A23 A32 ^ 2‖ ≤ max ‖A23*A32‖ ‖A32*A23‖ := by
  have hκ : 0 ≤ max ‖A23*A32‖ ‖A32*A23‖ := (norm_nonneg _).trans (le_max_left _ _)
  apply (thirdLoop A23 A32 ^ 2).opNorm_le_bound hκ
  intro z
  change ‖(A23 (A32 z.1),A32 (A23 z.2))‖ ≤ _
  apply norm_prod_le_iff.mpr
  constructor
  · exact ((A23*A32).le_opNorm z.1).trans
      (mul_le_mul (le_max_left _ _) (norm_fst_le z) (norm_nonneg _) hκ)
  · exact ((A32*A23).le_opNorm z.2).trans
      (mul_le_mul (le_max_right _ _) (norm_snd_le z) (norm_nonneg _) hκ)

/-- Graph node BNC09-04: the explicit constant depends
only on c and can be written as this fixed polynomial. -/
theorem bnc0904_resolventBound_polynomial (c : ℝ) :
    thirdResolventBound c = 4+17*c+20*c^2+50*c^3 := by
  unfold thirdResolventBound
  ring

variable [CompleteSpace E]

/-- Graph node BNC09-04, operator assembly only:
from the source's loop and back-substitution bounds, the full block has a
two-sided bounded inverse with a bound depending only on `c`. Proving those
bounds for the actual transport kernels is a separate obligation. -/
theorem bnc0904_block_resolvent_of_bounds
    (A23 A32 C D : E →L[ℝ] E) {c : ℝ}
    (h23 : ‖A23‖ ≤ c/5) (h32 : ‖A32‖ ≤ 5*c)
    (h2 : ‖thirdLoop A23 A32 ^ 2‖ ≤ 1/2) (hC : ‖C‖ ≤ c) (hD : ‖D‖ ≤ 5*c) :
    ∃ R : ((E × E) × (E × E)) →L[ℝ] ((E × E) × (E × E)),
      (1-thirdBlock (thirdLoop A23 A32) C D)*R = 1 ∧
      R*(1-thirdBlock (thirdLoop A23 A32) C D) = 1 ∧
      ‖R‖ ≤ thirdResolventBound c := by
  have hc : 0 ≤ c := (norm_nonneg C).trans hC
  obtain ⟨B, hLB, hBL, hB⟩ := Elem.bnc09_04_loopBanach_exists_inverse
    (thirdLoop A23 A32) (5*c) (1/2) 2 (bnc0904_loop_norm A23 A32 hc h23 h32) h2 (by norm_num)
  have hb : ‖B‖ ≤ 2*(1+5*c) := by
    convert hB using 1
    simp [Finset.sum_range_succ]
    ring
  obtain ⟨hleft, hright⟩ := bnc0904_block_inverse (thirdLoop A23 A32) B C D hLB hBL
  exact ⟨thirdResolvent B C D, hleft, hright, bnc0904_backSubstitution_norm B C D hc hb hC hD⟩

/-- Graph node BNC09-04, resolvent form of the
operator assembly: I-A is invertible, and its canonical ring inverse has
the explicit bound depending only on c. Transport kernel bounds remain inputs
to this intermediate theorem, not additional hypotheses of the full node. -/
theorem bnc0904_block_resolvent_norm_of_bounds
    (A23 A32 C D : E →L[ℝ] E) {c : ℝ}
    (h23 : ‖A23‖ ≤ c/5) (h32 : ‖A32‖ ≤ 5*c)
    (h2 : ‖thirdLoop A23 A32 ^ 2‖ ≤ 1/2) (hC : ‖C‖ ≤ c) (hD : ‖D‖ ≤ 5*c) :
    IsUnit (1-thirdBlock (thirdLoop A23 A32) C D) ∧
      ‖Ring.inverse (1-thirdBlock (thirdLoop A23 A32) C D)‖ ≤ thirdResolventBound c := by
  obtain ⟨R,hleft,hright,hbound⟩ := bnc0904_block_resolvent_of_bounds A23 A32 C D h23 h32 h2 hC hD
  let X := 1-thirdBlock (thirdLoop A23 A32) C D
  have hunit : IsUnit X := ⟨⟨X,R,hleft,hright⟩,rfl⟩
  have heq : Ring.inverse X = R := by
    calc
      Ring.inverse X = Ring.inverse X*(X*R) := by rw [hleft,mul_one]
      _ = (Ring.inverse X*X)*R := (mul_assoc _ _ _).symm
      _ = R := by rw [Ring.inverse_mul_cancel X hunit,one_mul]
  exact ⟨hunit,heq ▸ hbound⟩

/-- Graph node BNC09-04, affine consequence of the
operator bounds: every bounded forcing has exactly one fixed point, with
its uniform bound and canonical resolvent representation. -/
theorem bnc0904_block_affine_of_bounds
    (A23 A32 C D : E →L[ℝ] E) {c : ℝ}
    (h23 : ‖A23‖ ≤ c/5) (h32 : ‖A32‖ ≤ 5*c)
    (h2 : ‖thirdLoop A23 A32 ^ 2‖ ≤ 1/2) (hC : ‖C‖ ≤ c) (hD : ‖D‖ ≤ 5*c)
    (b : (E × E) × (E × E)) :
    ∃! Z : (E × E) × (E × E),
      Z = thirdBlock (thirdLoop A23 A32) C D Z+b ∧
      Z = Ring.inverse (1-thirdBlock (thirdLoop A23 A32) C D) b ∧
      ‖Z‖ ≤ thirdResolventBound c*‖b‖ := by
  let A := thirdBlock (thirdLoop A23 A32) C D
  let R := Ring.inverse (1-A)
  obtain ⟨hunit,hbound⟩ := bnc0904_block_resolvent_norm_of_bounds A23 A32 C D h23 h32 h2 hC hD
  have hleft : (1-A)*R=1 := Ring.mul_inverse_cancel (1-A) hunit
  have hright : R*(1-A)=1 := Ring.inverse_mul_cancel (1-A) hunit
  have hf : R b = A (R b)+b := by
    have h := congrArg (fun T : ((E × E) × (E × E)) →L[ℝ] ((E × E) × (E × E)) => T b) hleft
    change R b-A (R b)=b at h
    calc
      R b = (R b-A (R b))+A (R b) := by abel
      _ = b+A (R b) := by rw [h]
      _ = A (R b)+b := add_comm _ _
  refine ⟨R b,⟨hf,rfl,?_⟩,?_⟩
  · exact (R.le_opNorm b).trans (mul_le_mul_of_nonneg_right hbound (norm_nonneg b))
  · intro Y hY
    have hy : Y-A Y=b := by
      calc Y-A Y = (A Y+b)-A Y := congrArg (fun t => t-A Y) hY.1
           _ = b := by abel
    have h := congrArg (fun T : ((E × E) × (E × E)) →L[ℝ] ((E × E) × (E × E)) => T Y) hright
    change R (Y-A Y)=Y at h
    rw [hy] at h
    exact h.symm

end CriticalCollapse.Bnc04b
