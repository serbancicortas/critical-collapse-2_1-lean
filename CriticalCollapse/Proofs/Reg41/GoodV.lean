module

public import CriticalCollapse.Proofs.Reg41.Inputs
public import CriticalCollapse.Proofs.Calc.PartialCalc

@[expose] public section

/-!
# B0-REG41: algebra of continuous extensions of pure `∂_V` words

Bookkeeping for R0.3 (: "∂_V²r, ∂_V³r, ∂_V⁴r ... are algebraic in the
extended quantities"): continuous extendability of `∂_V^j f`, `j ≤ m`, is preserved by sums,
negatives and products of smooth functions (Leibniz), and only depends on `f` on the region.
-/

namespace CriticalCollapse
namespace B0

open Set

/-- `f` has a continuous extension from `R` to `R ∪ C`. -/
def Reg41Ext (R C : Set (ℝ × ℝ)) (f : ℝ × ℝ → ℝ) : Prop :=
  ∃ F : ℝ × ℝ → ℝ, ContinuousOn F (R ∪ C) ∧ EqOn F f R

/-- Every pure word `∂_V^j f` (within `R`), `j ≤ m`, has a continuous extension to `R ∪ C`. -/
def Reg41GoodV (R C : Set (ℝ × ℝ)) (m : ℕ) (f : ℝ × ℝ → ℝ) : Prop :=
  ∀ j : ℕ, j ≤ m → Reg41Ext R C (reg41PureVWord R j f)

/-- `f` is `C^k` on `R` for every `k`. -/
def Reg41Smooth (R : Set (ℝ × ℝ)) (f : ℝ × ℝ → ℝ) : Prop := ∀ k : ℕ, ContDiffOn ℝ k f R

section

variable {R C : Set (ℝ × ℝ)}

theorem reg41PureVWord_succ' (j : ℕ) :
    ∀ f, reg41PureVWord R (j + 1) f = reg41PureVWord R j (partialV R f) := by
  induction j with
  | zero => intro f; rfl
  | succ j ih =>
    intro f
    show partialV R (reg41PureVWord R (j + 1) f) = partialV R (reg41PureVWord R j (partialV R f))
    rw [ih]

theorem reg41PureVWord_congr (j : ℕ) :
    ∀ {f g : ℝ × ℝ → ℝ}, EqOn f g R → EqOn (reg41PureVWord R j f) (reg41PureVWord R j g) R := by
  induction j with
  | zero => intro f g h; exact h
  | succ j ih => intro f g h x hx; exact Calc.partialV_congr (ih h) hx

theorem reg41Ext_congr {f g : ℝ × ℝ → ℝ} (h : EqOn f g R) (hf : Reg41Ext R C f) :
    Reg41Ext R C g := by
  obtain ⟨F, hF, hFe⟩ := hf
  exact ⟨F, hF, fun x hx => (hFe hx).trans (h hx)⟩

theorem reg41GoodV_congr {m : ℕ} {f g : ℝ × ℝ → ℝ} (h : EqOn f g R)
    (hf : Reg41GoodV R C m f) : Reg41GoodV R C m g :=
  fun j hj => reg41Ext_congr (reg41PureVWord_congr j h) (hf j hj)

theorem reg41GoodV_mono {m m' : ℕ} {f : ℝ × ℝ → ℝ} (hmm : m' ≤ m)
    (hf : Reg41GoodV R C m f) : Reg41GoodV R C m' f :=
  fun j hj => hf j (hj.trans hmm)

theorem reg41GoodV_zero {f : ℝ × ℝ → ℝ} : Reg41GoodV R C 0 f ↔ Reg41Ext R C f := by
  constructor
  · intro h; exact h 0 le_rfl
  · intro h j hj
    obtain rfl : j = 0 := by omega
    exact h

theorem reg41GoodV_succ {m : ℕ} {f : ℝ × ℝ → ℝ} :
    Reg41GoodV R C (m + 1) f ↔ Reg41Ext R C f ∧ Reg41GoodV R C m (partialV R f) := by
  constructor
  · intro h
    refine ⟨h 0 (Nat.zero_le _), fun j hj => ?_⟩
    rw [← reg41PureVWord_succ']
    exact h (j + 1) (by omega)
  · rintro ⟨h0, h⟩ j hj
    rcases j with _ | j
    · exact h0
    · rw [reg41PureVWord_succ']
      exact h j (by omega)

theorem reg41Ext_add {f g : ℝ × ℝ → ℝ} (hf : Reg41Ext R C f) (hg : Reg41Ext R C g) :
    Reg41Ext R C (fun q => f q + g q) := by
  obtain ⟨F, hF, hFe⟩ := hf
  obtain ⟨G, hG, hGe⟩ := hg
  exact ⟨fun q => F q + G q, hF.add hG, fun x hx => by simp only [hFe hx, hGe hx]⟩

theorem reg41Ext_mul {f g : ℝ × ℝ → ℝ} (hf : Reg41Ext R C f) (hg : Reg41Ext R C g) :
    Reg41Ext R C (fun q => f q * g q) := by
  obtain ⟨F, hF, hFe⟩ := hf
  obtain ⟨G, hG, hGe⟩ := hg
  exact ⟨fun q => F q * G q, hF.mul hG, fun x hx => by simp only [hFe hx, hGe hx]⟩

theorem reg41Ext_neg {f : ℝ × ℝ → ℝ} (hf : Reg41Ext R C f) : Reg41Ext R C (fun q => -f q) := by
  obtain ⟨F, hF, hFe⟩ := hf
  exact ⟨fun q => -F q, hF.neg, fun x hx => by simp only [hFe hx]⟩

theorem reg41Smooth_partialV (hU : UniqueDiffOn ℝ R) {f : ℝ × ℝ → ℝ} (hf : Reg41Smooth R f) :
    Reg41Smooth R (partialV R f) :=
  fun k => Calc.contDiffOn_partialV hU (hf (k + 1))

theorem reg41Smooth_add {f g : ℝ × ℝ → ℝ} (hf : Reg41Smooth R f) (hg : Reg41Smooth R g) :
    Reg41Smooth R (fun q => f q + g q) := fun k => (hf k).add (hg k)

theorem reg41Smooth_mul {f g : ℝ × ℝ → ℝ} (hf : Reg41Smooth R f) (hg : Reg41Smooth R g) :
    Reg41Smooth R (fun q => f q * g q) := fun k => (hf k).mul (hg k)

theorem reg41Smooth_neg {f : ℝ × ℝ → ℝ} (hf : Reg41Smooth R f) :
    Reg41Smooth R (fun q => -f q) := fun k => (hf k).neg

theorem Reg41Smooth.differentiableOn {f : ℝ × ℝ → ℝ} (hf : Reg41Smooth R f) :
    DifferentiableOn ℝ f R := (hf 1).differentiableOn one_ne_zero

theorem reg41_partialV_add (hU : UniqueDiffOn ℝ R) {f g : ℝ × ℝ → ℝ}
    (hf : DifferentiableOn ℝ f R) (hg : DifferentiableOn ℝ g R) :
    EqOn (partialV R (fun q => f q + g q)) (fun q => partialV R f q + partialV R g q) R := by
  intro p hp
  simp only [partialV]
  rw [fderivWithin_fun_add (hU p hp) (hf p hp) (hg p hp)]
  rfl

theorem reg41_partialV_mul (hU : UniqueDiffOn ℝ R) {f g : ℝ × ℝ → ℝ}
    (hf : DifferentiableOn ℝ f R) (hg : DifferentiableOn ℝ g R) :
    EqOn (partialV R (fun q => f q * g q))
      (fun q => f q * partialV R g q + g q * partialV R f q) R := by
  intro p hp
  simp only [partialV]
  rw [fderivWithin_fun_mul (hU p hp) (hf p hp) (hg p hp)]
  simp [smul_eq_mul]

theorem reg41_partialV_neg (hU : UniqueDiffOn ℝ R) {f : ℝ × ℝ → ℝ} :
    EqOn (partialV R (fun q => -f q)) (fun q => -partialV R f q) R := by
  intro p hp
  simp only [partialV]
  rw [fderivWithin_fun_neg (hU p hp)]
  rfl

theorem reg41GoodV_add (hU : UniqueDiffOn ℝ R) (m : ℕ) :
    ∀ {f g : ℝ × ℝ → ℝ}, Reg41Smooth R f → Reg41Smooth R g → Reg41GoodV R C m f →
      Reg41GoodV R C m g → Reg41GoodV R C m (fun q => f q + g q) := by
  induction m with
  | zero =>
    intro f g _ _ hf hg
    exact reg41GoodV_zero.2 (reg41Ext_add (reg41GoodV_zero.1 hf) (reg41GoodV_zero.1 hg))
  | succ m ih =>
    intro f g hfs hgs hf hg
    rw [reg41GoodV_succ] at hf hg ⊢
    exact ⟨reg41Ext_add hf.1 hg.1, reg41GoodV_congr
      (reg41_partialV_add hU hfs.differentiableOn hgs.differentiableOn).symm
      (ih (reg41Smooth_partialV hU hfs) (reg41Smooth_partialV hU hgs) hf.2 hg.2)⟩

theorem reg41GoodV_neg (hU : UniqueDiffOn ℝ R) (m : ℕ) :
    ∀ {f : ℝ × ℝ → ℝ}, Reg41Smooth R f → Reg41GoodV R C m f →
      Reg41GoodV R C m (fun q => -f q) := by
  induction m with
  | zero =>
    intro f _ hf
    exact reg41GoodV_zero.2 (reg41Ext_neg (reg41GoodV_zero.1 hf))
  | succ m ih =>
    intro f hfs hf
    rw [reg41GoodV_succ] at hf ⊢
    exact ⟨reg41Ext_neg hf.1, reg41GoodV_congr (reg41_partialV_neg hU).symm
      (ih (reg41Smooth_partialV hU hfs) hf.2)⟩

theorem reg41GoodV_mul (hU : UniqueDiffOn ℝ R) (m : ℕ) :
    ∀ {f g : ℝ × ℝ → ℝ}, Reg41Smooth R f → Reg41Smooth R g → Reg41GoodV R C m f →
      Reg41GoodV R C m g → Reg41GoodV R C m (fun q => f q * g q) := by
  induction m with
  | zero =>
    intro f g _ _ hf hg
    exact reg41GoodV_zero.2 (reg41Ext_mul (reg41GoodV_zero.1 hf) (reg41GoodV_zero.1 hg))
  | succ m ih =>
    intro f g hfs hgs hf hg
    have hf' := reg41GoodV_mono (Nat.le_succ m) hf
    have hg' := reg41GoodV_mono (Nat.le_succ m) hg
    rw [reg41GoodV_succ] at hf hg ⊢
    have hDf := reg41Smooth_partialV hU hfs
    have hDg := reg41Smooth_partialV hU hgs
    refine ⟨reg41Ext_mul hf.1 hg.1, reg41GoodV_congr
      (reg41_partialV_mul hU hfs.differentiableOn hgs.differentiableOn).symm ?_⟩
    exact reg41GoodV_add hU m (reg41Smooth_mul hfs hDg) (reg41Smooth_mul hgs hDf)
      (ih hfs hDg hf' hg.2) (ih hgs hDf hg' hf.2)

end

end B0
end CriticalCollapse
