module

public import CriticalCollapse.Proofs.Reg41b.FullJets
public import CriticalCollapse.Proofs.Reg41b.Context

@[expose] public section

namespace CriticalCollapse.B0

open Set

/-- Graph node B0-REG41#S1-mixed-to-pure:
full recursive jets contain every ordered coordinate word. -/
theorem reg41FullGood_word {R A S : Set (ℝ × ℝ)} (j k : ℕ) :
    ∀ {f : ℝ × ℝ → ℝ}, Reg41FullGood R A S (j + k) f → ∀ w : Fin j → Bool,
      Reg41FullGood R A S k (reg41Word R j w f) := by
  induction j generalizing k with
  | zero => intro f hf w; simpa only [Nat.zero_add, reg41Word] using hf
  | succ j ih =>
    intro f hf w
    have he : j + 1 + k = j + (k + 1) := by omega
    rw [he] at hf
    exact (ih (k + 1) hf (Fin.tail w)).2 (w 0)

/-- Graph node B0-REG41#S1-mixed-to-pure:
global smoothness is preserved by either frozen coordinate partial. -/
theorem reg41Smooth_partial {R : Set (ℝ × ℝ)} (hU : UniqueDiffOn ℝ R) (b : Bool)
    {f : ℝ × ℝ → ℝ} (hf : Reg41Smooth R f) : Reg41Smooth R (reg41Partial b R f) := by
  cases b
  · simpa only [reg41Partial_false] using reg41Smooth_partialV hU hf
  · simp only [reg41Partial_true]
    exact fun k => Calc.contDiffOn_partialU hU (hf (k + 1))

/-- Graph node B0-REG41#S1-mixed-to-pure:
coordinate words of globally smooth fields are globally smooth on the original region. -/
theorem reg41Smooth_word {R : Set (ℝ × ℝ)} (hU : UniqueDiffOn ℝ R) (j : ℕ) :
    ∀ {f : ℝ × ℝ → ℝ}, Reg41Smooth R f → ∀ w : Fin j → Bool,
      Reg41Smooth R (reg41Word R j w f) := by
  induction j with
  | zero => intro f hf w; exact hf
  | succ j ih => intro f hf w; exact reg41Smooth_partial hU (w 0) (ih hf (Fin.tail w))

/-- Graph node B0-REG41:
local full jets on the strip give precisely the ordered-word extensions consumed by assembly. -/
theorem reg41_wordExtensions_of_full {n : ℕ} (hn : 1 ≤ n) {Λ uIn : ℝ} (hΛ : Λ < 0)
    {Ω2 r φ : ℝ × ℝ → ℝ} (h : Reg41Inputs n Λ uIn Ω2 r φ) {m : ℕ} {f : ℝ × ℝ → ℝ}
    (hfs : Reg41Smooth (toUV n '' regionII n Λ uIn) f)
    (hf : Reg41FullGood (toUV n '' regionII n Λ uIn) (reg41Above n Λ uIn)
      (reg41Strip n Λ uIn) m f) :
    Reg41WordExtensions (toUV n '' regionII n Λ uIn) (coneC0minus uIn) m f := by
  intro j hj w
  have hf' : Reg41FullGood (toUV n '' regionII n Λ uIn) (reg41Above n Λ uIn)
      (reg41Strip n Λ uIn) (j + (m - j)) f := by
    simpa only [Nat.add_sub_of_le hj] using hf
  have hw := reg41FullGood_ext (reg41FullGood_word j (m - j) hf' w)
  exact reg41_ext_of_localExt hn hΛ
    ((reg41Smooth_word (h.smoothSolution 2 le_rfl).2.1 j hfs w) 0).continuousOn hw

/-- Graph node B0-REG41:
the input scalar, radius and logarithmic lapse are smooth at every finite order. -/
theorem reg41_smooth_inputs {n : ℕ} {Λ uIn : ℝ} {Ω2 r φ : ℝ × ℝ → ℝ}
    (h : Reg41Inputs n Λ uIn Ω2 r φ) :
    Reg41Smooth (toUV n '' regionII n Λ uIn) r ∧
    Reg41Smooth (toUV n '' regionII n Λ uIn) φ ∧
    Reg41Smooth (toUV n '' regionII n Λ uIn) (fun p => Real.log (Ω2 p)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro k
    exact (h.smoothSolution (k + 2) (by omega)).2.2.2.1.of_le (by norm_cast; omega)
  · intro k
    exact (h.smoothSolution (k + 2) (by omega)).2.2.2.2.1.of_le (by norm_cast; omega)
  · intro k
    exact ((h.smoothSolution (k + 2) (by omega)).2.2.1.log
      (fun p hp => ((h.smoothSolution 2 le_rfl).2.2.2.2.2.1 p hp).ne')).of_le (by norm_cast; omega)

/-- Graph node B0-REG41#R0-order01 and S1:
the directional and existing pure-V word carriers agree. -/
theorem reg41Along_false_eq {R : Set (ℝ × ℝ)} (j : ℕ) (f : ℝ × ℝ → ℝ) :
    reg41Along R false j f = reg41PureVWord R j f := by
  induction j with
  | zero => rfl
  | succ j ih => simp only [reg41Along, reg41PureVWord, reg41Partial_false, ih]

/-- Graph node B0-REG41#R0-order01 and S1:
all pure-V jets required by S1 follow from the six input clauses and R0.3. -/
theorem reg41_pureV_local {n : ℕ} (hn : 4 ≤ n) {Λ uIn : ℝ} (hΛ : Λ < 0)
    {Ω2 r φ : ℝ × ℝ → ℝ} (h : Reg41Inputs n Λ uIn Ω2 r φ) :
    Reg41AlongGood (toUV n '' regionII n Λ uIn) (reg41Above n Λ uIn)
      (reg41Strip n Λ uIn) false 3 φ ∧
    Reg41AlongGood (toUV n '' regionII n Λ uIn) (reg41Above n Λ uIn)
      (reg41Strip n Λ uIn) false 3 (fun p => Real.log (Ω2 p)) ∧
    Reg41AlongGood (toUV n '' regionII n Λ uIn) (reg41Above n Λ uIn)
      (reg41Strip n Λ uIn) false 4 r := by
  obtain ⟨l', _, φ', hlc, hle, _, _, _, hpc, hpe⟩ := b0Reg41R0_lapsePhi hn hΛ h
  refine ⟨?_, ?_, ?_⟩
  · intro j hj
    rw [reg41Along_false_eq]
    apply reg41_localExt_of_ext (by omega) hΛ
    cases j with
    | zero => exact ⟨φ', hpc, hpe⟩
    | succ j => exact (h.pureVExtensions (j + 1) (by omega) hj).1
  · intro j hj
    rw [reg41Along_false_eq]
    apply reg41_localExt_of_ext (by omega) hΛ
    cases j with
    | zero => exact ⟨l', hlc, hle⟩
    | succ j => exact (h.pureVExtensions (j + 1) (by omega) hj).2
  · intro j hj
    rw [reg41Along_false_eq]
    exact reg41_localExt_of_ext (by omega) hΛ (b0Reg41R0_radiusPureV hn hΛ h j hj)

end CriticalCollapse.B0
