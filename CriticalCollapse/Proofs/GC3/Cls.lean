module

public import Mathlib
public import CriticalCollapse.Proofs.Loc4b.C3xGC
public import CriticalCollapse.Proofs.CentreExt.Level1Finite

/-!
# C3X-GC clauses (ii), (iii): an abstract top-order finiteness class

The source proof of C3X-GC (ii), (iii) is "Faà di Bruno for diagonal maps",
plus Hölder product estimates and the weighted chaining. Instead of writing the fourth-order
Faà di Bruno formula out, this file proves it inductively: for a finiteness predicate `P` on a
domain `S` (the Hölder seminorm `[·]_β < ∞`, or the `𝒵` seminorm `⟨·⟩ < ∞`) satisfying two
axioms (`GoodPred`: domination by differences, and finiteness for Lipschitz functions), the class

* `Cls S P 0 f`: `f` continuous on `S` and `P f`;
* `Cls S P (j+1) f`: `f ∈ C^{j+1}(S)` (within `S`) and `Cls S P j (∂_b f)` for `b ∈ {ρ, t}`,

is closed under sums, products, reciprocals and `log` of positive functions, composition
`f ↦ f ∘ Ψ` with a map whose components lie in the class, and lifts `h ↦ h(t ± ρ)` of functions of
one variable. `Cls S P j f` for `f ∈ C^j` is exactly "all order-`j` within-`S` derivatives
satisfy `P`" (`cls_iff_forall`), i.e. finiteness of the C3-X top-order sizes
(`Loc4b.c3xHolderDerivativeSize`, `Loc4b.c3xWeightedDerivativeSize`).

The domain hypotheses used are those of the source's centre triangles: `S` compact, convex, with
unique within-`S` derivatives (: convexity is what makes the Lipschitz/Hölder passage valid).
-/

@[expose] public section

namespace CriticalCollapse
namespace GC3

open Set
open Loc4b (pd)

/-! ### Abstract finiteness predicates -/

/-- The two properties of a top-order finiteness predicate `P` on `S` used below: it is preserved
under domination of differences by a sum of two differences of `P`-functions, and it holds for
Lipschitz functions (for the Euclidean `(ρ,t)` distance). -/
structure GoodPred (S : Set (ℝ × ℝ)) (P : (ℝ × ℝ → ℝ) → Prop) : Prop where
  dom2 : ∀ (f₁ f₂ g : ℝ × ℝ → ℝ) (K : ℝ), 0 ≤ K → P f₁ → P f₂ →
    (∀ x ∈ S, ∀ y ∈ S, |g x - g y| ≤ K * (|f₁ x - f₁ y| + |f₂ x - f₂ y|)) → P g
  lip : ∀ (g : ℝ × ℝ → ℝ) (L : ℝ),
    (∀ x ∈ S, ∀ y ∈ S, |g x - g y| ≤ L * ZClass.zDist x y) → P g

/-- The top-order class of order `j` (see the module docstring); with
within-domain derivatives. -/
def Cls (S : Set (ℝ × ℝ)) (P : (ℝ × ℝ → ℝ) → Prop) : ℕ → (ℝ × ℝ → ℝ) → Prop
  | 0, f => ContinuousOn f S ∧ P f
  | j + 1, f => ContDiffOn ℝ (j + 1 : ℕ) f S ∧ ∀ b : Bool, Cls S P j (pd S b f)

variable {S : Set (ℝ × ℝ)} {P : (ℝ × ℝ → ℝ) → Prop}

theorem cls_zero_iff {f : ℝ × ℝ → ℝ} : Cls S P 0 f ↔ ContinuousOn f S ∧ P f := Iff.rfl

theorem cls_succ_iff {j : ℕ} {f : ℝ × ℝ → ℝ} :
    Cls S P (j + 1) f ↔ ContDiffOn ℝ (j + 1 : ℕ) f S ∧ ∀ b : Bool, Cls S P j (pd S b f) :=
  Iff.rfl

theorem Cls.contDiffOn {j : ℕ} {f : ℝ × ℝ → ℝ} (h : Cls S P j f) :
    ContDiffOn ℝ j f S := by
  cases j with
  | zero => simpa using ((contDiffOn_zero (𝕜 := ℝ)).mpr h.1)
  | succ j => exact h.1

theorem Cls.continuousOn {j : ℕ} {f : ℝ × ℝ → ℝ} (h : Cls S P j f) : ContinuousOn f S :=
  h.contDiffOn.continuousOn

theorem Cls.pd {j : ℕ} {f : ℝ × ℝ → ℝ} (h : Cls S P (j + 1) f) (b : Bool) :
    Cls S P j (pd S b f) := h.2 b

/-! ### Calculus of the within-domain partials `pd` -/

theorem differentiableOn_of_succ {j : ℕ} {f : ℝ × ℝ → ℝ}
    (h : ContDiffOn ℝ (j + 1 : ℕ) f S) : DifferentiableOn ℝ f S :=
  h.differentiableOn (by norm_cast)

theorem pd_apply (b : Bool) (f : ℝ × ℝ → ℝ) (x : ℝ × ℝ) :
    pd S b f x = fderivWithin ℝ f S x (if b then ((1 : ℝ), (0 : ℝ)) else ((0 : ℝ), (1 : ℝ))) := by
  cases b <;> rfl

theorem pd_contDiffOn (hS : UniqueDiffOn ℝ S) {j : ℕ} {f : ℝ × ℝ → ℝ}
    (hf : ContDiffOn ℝ (j + 1 : ℕ) f S) (b : Bool) : ContDiffOn ℝ j (pd S b f) S := by
  have h := (hf.fderivWithin hS (m := (j : WithTop ℕ∞)) (by norm_cast)).clm_apply
    (contDiffOn_const (c := if b then ((1 : ℝ), (0 : ℝ)) else ((0 : ℝ), (1 : ℝ))))
  refine h.congr fun x _ => ?_
  rw [pd_apply]

theorem pd_congr {f g : ℝ × ℝ → ℝ} (h : EqOn f g S) (b : Bool) :
    EqOn (pd S b f) (pd S b g) S := by
  intro x hx
  rw [pd_apply, pd_apply, fderivWithin_congr h.symm (h hx).symm]

theorem pd_const (b : Bool) (c : ℝ) : pd S b (fun _ => c) = fun _ => 0 := by
  funext x
  rw [pd_apply, fderivWithin_const_apply]
  rfl

theorem pd_add (hS : UniqueDiffOn ℝ S) {f g : ℝ × ℝ → ℝ}
    (hf : DifferentiableOn ℝ f S) (hg : DifferentiableOn ℝ g S) (b : Bool) :
    EqOn (pd S b (f + g)) (pd S b f + pd S b g) S := by
  intro x hx
  simp only [Pi.add_apply, pd_apply]
  rw [fderivWithin_add (hS x hx) (hf x hx) (hg x hx)]
  rfl

theorem pd_mul (hS : UniqueDiffOn ℝ S) {f g : ℝ × ℝ → ℝ}
    (hf : DifferentiableOn ℝ f S) (hg : DifferentiableOn ℝ g S) (b : Bool) :
    EqOn (pd S b (f * g)) (f * pd S b g + g * pd S b f) S := by
  intro x hx
  simp only [Pi.add_apply, Pi.mul_apply, pd_apply]
  rw [fderivWithin_mul (hS x hx) (hf x hx) (hg x hx)]
  simp [smul_eq_mul]

theorem pd_inv (hS : UniqueDiffOn ℝ S) {g : ℝ × ℝ → ℝ}
    (hg : DifferentiableOn ℝ g S) (hpos : ∀ x ∈ S, g x ≠ 0) (b : Bool) :
    EqOn (pd S b (fun x => (g x)⁻¹))
      (fun x => (-1 : ℝ) * (pd S b g x * ((g x)⁻¹ * (g x)⁻¹))) S := by
  intro x hx
  have h1 := (hg x hx).hasFDerivWithinAt
  have h2 := (hasDerivAt_inv (hpos x hx)).comp_hasFDerivWithinAt x h1
  have h3 := h2.fderivWithin (hS x hx)
  simp only [pd_apply]
  have he : (fun x => (g x)⁻¹) = (fun y => y⁻¹) ∘ g := rfl
  rw [he, h3]
  simp only [smul_apply, smul_eq_mul]
  have := hpos x hx
  field_simp

theorem pd_log (hS : UniqueDiffOn ℝ S) {g : ℝ × ℝ → ℝ}
    (hg : DifferentiableOn ℝ g S) (hpos : ∀ x ∈ S, g x ≠ 0) (b : Bool) :
    EqOn (pd S b (fun x => Real.log (g x))) (pd S b g * fun x => (g x)⁻¹) S := by
  intro x hx
  simp only [Pi.mul_apply, pd_apply]
  rw [fderivWithin.log (hg x hx) (hpos x hx) (hS x hx)]
  simp only [smul_apply, smul_eq_mul]
  ring

/-- Chain rule for `f ∘ Ψ`, `Ψ = (ψ₁, ψ₂)`, with within-domain derivatives. -/
theorem pd_comp (hS : UniqueDiffOn ℝ S) {T : Set (ℝ × ℝ)} {f ψ₁ ψ₂ : ℝ × ℝ → ℝ}
    (hf : DifferentiableOn ℝ f T) (hψ₁ : DifferentiableOn ℝ ψ₁ S)
    (hψ₂ : DifferentiableOn ℝ ψ₂ S) (hmap : MapsTo (fun q => (ψ₁ q, ψ₂ q)) S T) (b : Bool) :
    EqOn (pd S b (f ∘ fun q => (ψ₁ q, ψ₂ q)))
      (pd S b ψ₁ * (pd T true f ∘ fun q => (ψ₁ q, ψ₂ q)) +
        pd S b ψ₂ * (pd T false f ∘ fun q => (ψ₁ q, ψ₂ q))) S := by
  intro x hx
  have hΨ : DifferentiableWithinAt ℝ (fun q => (ψ₁ q, ψ₂ q)) S x :=
    (hψ₁ x hx).prodMk (hψ₂ x hx)
  simp only [Pi.add_apply, Pi.mul_apply, Function.comp_apply, pd_apply]
  rw [fderivWithin_comp x (hf _ (hmap hx)) hΨ hmap (hS x hx),
    DifferentiableWithinAt.fderivWithin_prodMk (hψ₁ x hx) (hψ₂ x hx) (hS x hx)]
  simp only [ContinuousLinearMap.coe_comp, Function.comp_apply,
    ContinuousLinearMap.prod_apply]
  rw [CentreExt.clm_apply_pair]
  simp

/-! ### Compactness helpers -/

theorem exists_abs_le_of_compact (hcpt : IsCompact S) {f : ℝ × ℝ → ℝ}
    (hf : ContinuousOn f S) : ∃ A, 0 ≤ A ∧ ∀ x ∈ S, |f x| ≤ A := by
  obtain ⟨C, hC⟩ := hcpt.exists_bound_of_continuousOn hf
  refine ⟨max C 0, le_max_right _ _, fun x hx => ?_⟩
  have := hC x hx
  rw [Real.norm_eq_abs] at this
  exact this.trans (le_max_left _ _)

theorem exists_pos_le_of_compact (hcpt : IsCompact S) {f : ℝ × ℝ → ℝ}
    (hf : ContinuousOn f S) (hpos : ∀ x ∈ S, 0 < f x) :
    ∃ m, 0 < m ∧ ∀ x ∈ S, m ≤ f x := by
  rcases S.eq_empty_or_nonempty with hS | hS
  · exact ⟨1, one_pos, by simp [hS]⟩
  obtain ⟨x₀, hx₀, hmin⟩ := hcpt.exists_isMinOn hS hf
  exact ⟨f x₀, hpos x₀ hx₀, fun x hx => hmin hx⟩

theorem exists_zDist_le_of_compact (hcpt : IsCompact S) :
    ∃ d, ∀ x ∈ S, ∀ y ∈ S, ZClass.zDist x y ≤ d ∧ |x.1| ≤ d := by
  obtain ⟨R, hR⟩ := hcpt.isBounded.exists_norm_le
  refine ⟨4 * R, fun x hx y hy => ?_⟩
  have hx := hR x hx
  have hy := hR y hy
  have h1 : |x.1| ≤ R := (norm_fst_le x).trans hx
  have h2 : |x.2| ≤ R := (norm_snd_le x).trans hx
  have h3 : |y.1| ≤ R := (norm_fst_le y).trans hy
  have h4 : |y.2| ≤ R := (norm_snd_le y).trans hy
  have hR0 : 0 ≤ R := (abs_nonneg _).trans h1
  refine ⟨?_, by linarith⟩
  have hsq : ZClass.zDist x y ^ 2 ≤ (4 * R) ^ 2 := by
    rw [ZClass.zDist_sq]
    have e1 : |x.1 - y.1| ≤ 2 * R := (abs_sub _ _).trans (by linarith)
    have e2 : |x.2 - y.2| ≤ 2 * R := (abs_sub _ _).trans (by linarith)
    have f1 : (x.1 - y.1) ^ 2 ≤ (2 * R) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) e1 2
    have f2 : (x.2 - y.2) ^ 2 ≤ (2 * R) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) e2 2
    nlinarith
  nlinarith [ZClass.zDist_nonneg x y]

/-- `C¹` on a compact convex set with unique within-derivatives is Lipschitz (Euclidean). -/
theorem lipschitz_of_contDiffOn_one (hS : UniqueDiffOn ℝ S) (hconv : Convex ℝ S)
    (hcpt : IsCompact S) {f : ℝ × ℝ → ℝ} (hf : ContDiffOn ℝ (0 + 1 : ℕ) f S) :
    ∃ L, ∀ x ∈ S, ∀ y ∈ S, |f x - f y| ≤ L * ZClass.zDist x y := by
  have hc1 := (pd_contDiffOn hS hf true).continuousOn
  have hc2 := (pd_contDiffOn hS hf false).continuousOn
  obtain ⟨A, -, hA⟩ := exists_abs_le_of_compact hcpt hc1
  obtain ⟨B, -, hB⟩ := exists_abs_le_of_compact hcpt hc2
  refine ⟨Real.sqrt 2 * max A B, fun x hx y hy => ?_⟩
  exact ZClass.abs_sub_le_of_partials hconv (differentiableOn_of_succ hf)
    (fun z hz => ⟨(hA z hz).trans (le_max_left _ _), (hB z hz).trans (le_max_right _ _)⟩) hx hy

theorem abs_log_sub_log_le {m a b : ℝ} (hm : 0 < m) (ha : m ≤ a) (hb : m ≤ b) :
    |Real.log a - Real.log b| ≤ m⁻¹ * |a - b| := by
  have ha0 : 0 < a := hm.trans_le ha
  have hb0 : 0 < b := hm.trans_le hb
  have key : ∀ {p q : ℝ}, m ≤ p → m ≤ q → Real.log p - Real.log q ≤ m⁻¹ * |p - q| := by
    intro p q hp hq
    have hp0 : 0 < p := hm.trans_le hp
    have hq0 : 0 < q := hm.trans_le hq
    rw [← Real.log_div hp0.ne' hq0.ne']
    have h1 := Real.log_le_sub_one_of_pos (div_pos hp0 hq0)
    have h2 : p / q - 1 = (p - q) / q := by field_simp
    rw [h2] at h1
    have h3 : (p - q) / q ≤ |p - q| / q := div_le_div_of_nonneg_right (le_abs_self _) hq0.le
    have h4 : |p - q| / q ≤ |p - q| / m := div_le_div_of_nonneg_left (abs_nonneg _) hm hq
    have h5 : |p - q| / m = m⁻¹ * |p - q| := div_eq_inv_mul _ _
    linarith
  rw [abs_le]
  constructor
  · have := key hb ha
    rw [abs_sub_comm] at this
    linarith
  · exact key ha hb

theorem cls_congr (hP : GoodPred S P) {j : ℕ} {f g : ℝ × ℝ → ℝ} (hf : Cls S P j f) (h : EqOn f g S) :
    Cls S P j g := by
  induction j generalizing f g with
  | zero =>
      refine ⟨hf.1.congr fun x hx => (h hx).symm, hP.dom2 f f g 1 zero_le_one hf.2 hf.2 ?_⟩
      intro x hx y hy
      rw [← h hx, ← h hy]
      have := abs_nonneg (f x - f y)
      linarith
  | succ j ih =>
      exact ⟨hf.1.congr fun x hx => (h hx).symm, fun b => ih (hf.2 b) (pd_congr h b)⟩

theorem cls_const (hP : GoodPred S P) (j : ℕ) (c : ℝ) : Cls S P j (fun _ => c) := by
  induction j generalizing c with
  | zero => exact ⟨continuousOn_const, hP.lip _ 0 (by simp)⟩
  | succ j ih =>
      refine ⟨contDiffOn_const, fun b => ?_⟩
      rw [pd_const]
      exact ih 0

/-! ### Closure properties of `Cls` -/

section closure

variable (hP : GoodPred S P) (hS : UniqueDiffOn ℝ S) (hconv : Convex ℝ S) (hcpt : IsCompact S)
include hP hS hconv hcpt

theorem Cls.down {j : ℕ} {f : ℝ × ℝ → ℝ} (h : Cls S P (j + 1) f) : Cls S P j f := by
  induction j generalizing f with
  | zero =>
      obtain ⟨L, hL⟩ := lipschitz_of_contDiffOn_one hS hconv hcpt h.1
      exact ⟨h.1.continuousOn, hP.lip f L hL⟩
  | succ j ih =>
      refine ⟨h.1.of_le (by norm_cast; omega), fun b => ih (h.2 b)⟩

theorem Cls.down' {j k : ℕ} (hjk : j ≤ k) {f : ℝ × ℝ → ℝ} (h : Cls S P k f) :
    Cls S P j f := by
  induction k with
  | zero =>
      have : j = 0 := by omega
      subst this; exact h
  | succ k ih =>
      rcases Nat.lt_or_ge j (k + 1) with hlt | hge
      · exact ih (by omega) (h.down hP hS hconv hcpt)
      · have : j = k + 1 := by omega
        subst this; exact h

omit hconv hcpt in
theorem cls_add {j : ℕ} {f g : ℝ × ℝ → ℝ} (hf : Cls S P j f) (hg : Cls S P j g) :
    Cls S P j (f + g) := by
  induction j generalizing f g with
  | zero =>
      refine ⟨hf.1.add hg.1, hP.dom2 f g _ 1 zero_le_one hf.2 hg.2 ?_⟩
      intro x hx y hy
      simp only [Pi.add_apply, one_mul]
      calc |f x + g x - (f y + g y)| = |(f x - f y) + (g x - g y)| := by ring_nf
        _ ≤ _ := abs_add_le _ _
  | succ j ih =>
      refine ⟨hf.1.add hg.1, fun b => ?_⟩
      refine cls_congr hP (ih (hf.2 b) (hg.2 b)) ?_
      exact (pd_add hS (differentiableOn_of_succ hf.1) (differentiableOn_of_succ hg.1) b).symm

theorem cls_mul {j : ℕ} {f g : ℝ × ℝ → ℝ} (hf : Cls S P j f) (hg : Cls S P j g) :
    Cls S P j (f * g) := by
  induction j generalizing f g with
  | zero =>
      obtain ⟨A, hA0, hA⟩ := exists_abs_le_of_compact hcpt hf.1
      obtain ⟨B, hB0, hB⟩ := exists_abs_le_of_compact hcpt hg.1
      refine ⟨hf.1.mul hg.1, hP.dom2 f g _ (max A B) (le_max_of_le_left hA0) hf.2 hg.2 ?_⟩
      intro x hx y hy
      simp only [Pi.mul_apply]
      have e : f x * g x - f y * g y = f x * (g x - g y) + g y * (f x - f y) := by ring
      rw [e]
      calc |f x * (g x - g y) + g y * (f x - f y)|
          ≤ |f x| * |g x - g y| + |g y| * |f x - f y| := by
            rw [← abs_mul, ← abs_mul]; exact abs_add_le _ _
        _ ≤ max A B * |g x - g y| + max A B * |f x - f y| := by
            gcongr
            · exact (hA x hx).trans (le_max_left _ _)
            · exact (hB y hy).trans (le_max_right _ _)
        _ = max A B * (|f x - f y| + |g x - g y|) := by ring
  | succ j ih =>
      refine ⟨hf.1.mul hg.1, fun b => ?_⟩
      have hf' := hf.down hP hS hconv hcpt
      have hg' := hg.down hP hS hconv hcpt
      refine cls_congr hP
        (cls_add hP hS (ih hf' (hg.2 b)) (ih hg' (hf.2 b))) ?_
      exact (pd_mul hS (differentiableOn_of_succ hf.1) (differentiableOn_of_succ hg.1) b).symm

theorem cls_const_mul {j : ℕ} (c : ℝ) {f : ℝ × ℝ → ℝ} (hf : Cls S P j f) :
    Cls S P j (fun x => c * f x) :=
  cls_mul hP hS hconv hcpt (cls_const hP j c) hf

theorem cls_inv {j : ℕ} {g : ℝ × ℝ → ℝ} (hg : Cls S P j g) (hpos : ∀ x ∈ S, 0 < g x) :
    Cls S P j (fun x => (g x)⁻¹) := by
  have hne : ∀ x ∈ S, g x ≠ 0 := fun x hx => (hpos x hx).ne'
  induction j generalizing g with
  | zero =>
      obtain ⟨m, hm, hmle⟩ := exists_pos_le_of_compact hcpt hg.1 hpos
      refine ⟨hg.1.inv₀ hne, hP.dom2 g g _ ((m ^ 2)⁻¹) (by positivity) hg.2 hg.2 ?_⟩
      intro x hx y hy
      have hx0 := hpos x hx
      have hy0 := hpos y hy
      rw [inv_sub_inv hx0.ne' hy0.ne', abs_div, abs_of_pos (mul_pos hx0 hy0)]
      have hm2 : m ^ 2 ≤ g x * g y := by
        have := mul_le_mul (hmle x hx) (hmle y hy) hm.le hx0.le
        nlinarith
      have hd : |g y - g x| / (g x * g y) ≤ |g y - g x| / m ^ 2 :=
        div_le_div_of_nonneg_left (abs_nonneg _) (by positivity) hm2
      rw [abs_sub_comm] at hd
      calc |g y - g x| / (g x * g y) ≤ |g x - g y| / m ^ 2 := by rwa [abs_sub_comm (g y)]
        _ ≤ (m ^ 2)⁻¹ * (|g x - g y| + |g x - g y|) := by
            rw [div_eq_inv_mul]
            have := abs_nonneg (g x - g y)
            have : 0 ≤ (m ^ 2)⁻¹ := by positivity
            nlinarith
  | succ j ih =>
      refine ⟨hg.1.inv hne, fun b => ?_⟩
      have hg' := hg.down hP hS hconv hcpt
      have hrec := ih hg' hpos hne
      refine cls_congr hP (cls_const_mul hP hS hconv hcpt (-1)
        (cls_mul hP hS hconv hcpt (hg.2 b) (cls_mul hP hS hconv hcpt hrec hrec))) ?_
      exact (pd_inv hS (differentiableOn_of_succ hg.1) hne b).symm

theorem cls_log {j : ℕ} {g : ℝ × ℝ → ℝ} (hg : Cls S P j g) (hpos : ∀ x ∈ S, 0 < g x) :
    Cls S P j (fun x => Real.log (g x)) := by
  have hne : ∀ x ∈ S, g x ≠ 0 := fun x hx => (hpos x hx).ne'
  cases j with
  | zero =>
      obtain ⟨m, hm, hmle⟩ := exists_pos_le_of_compact hcpt hg.1 hpos
      refine ⟨hg.1.log hne, hP.dom2 g g _ m⁻¹ (by positivity) hg.2 hg.2 ?_⟩
      intro x hx y hy
      have := abs_log_sub_log_le hm (hmle x hx) (hmle y hy)
      have h0 := abs_nonneg (g x - g y)
      have : 0 ≤ m⁻¹ := by positivity
      nlinarith
  | succ j =>
      refine ⟨hg.1.log hne, fun b => ?_⟩
      have hrec := cls_inv hP hS hconv hcpt (hg.down hP hS hconv hcpt) hpos
      exact cls_congr hP (cls_mul hP hS hconv hcpt (hg.2 b) hrec)
        (pd_log hS (differentiableOn_of_succ hg.1) hne b).symm

/-- Composition `f ↦ f ∘ Ψ` (the inductive form of Faà di Bruno): if the
components of `Ψ` lie in the class on `S`, `Ψ` maps `S` into `T`, and the order-0 predicate is
preserved by composition with `Ψ`, then composition with `Ψ` preserves the order-`j` class. -/
theorem cls_comp {T : Set (ℝ × ℝ)} {PT : (ℝ × ℝ → ℝ) → Prop} {ψ₁ ψ₂ : ℝ × ℝ → ℝ}
    (hmap : MapsTo (fun q => (ψ₁ q, ψ₂ q)) S T)
    (h0 : ∀ f, ContinuousOn f T → PT f → P (f ∘ fun q => (ψ₁ q, ψ₂ q)))
    {j : ℕ} (hψ₁ : Cls S P j ψ₁) (hψ₂ : Cls S P j ψ₂) {f : ℝ × ℝ → ℝ} (hf : Cls T PT j f) :
    Cls S P j (f ∘ fun q => (ψ₁ q, ψ₂ q)) := by
  induction j generalizing f with
  | zero =>
      exact ⟨hf.1.comp (hψ₁.1.prodMk hψ₂.1) hmap, h0 f hf.1 hf.2⟩
  | succ j ih =>
      refine ⟨hf.1.comp (hψ₁.1.prodMk hψ₂.1) hmap, fun b => ?_⟩
      have hψ₁' := hψ₁.down hP hS hconv hcpt
      have hψ₂' := hψ₂.down hP hS hconv hcpt
      have e1 := ih hψ₁' hψ₂' (hf.2 true)
      have e2 := ih hψ₁' hψ₂' (hf.2 false)
      refine cls_congr hP (cls_add hP hS
        (cls_mul hP hS hconv hcpt (hψ₁.2 b) e1) (cls_mul hP hS hconv hcpt (hψ₂.2 b) e2)) ?_
      exact (pd_comp hS (differentiableOn_of_succ hf.1) (differentiableOn_of_succ hψ₁.1)
        (differentiableOn_of_succ hψ₂.1) hmap b).symm

end closure

/-! ### Lifts of one-variable functions -/

/-- The linear form `(ρ,t) ↦ t + s ρ`. -/
noncomputable def lineForm (s : ℝ) : (ℝ × ℝ) →L[ℝ] ℝ :=
  ContinuousLinearMap.snd ℝ ℝ ℝ + s • ContinuousLinearMap.fst ℝ ℝ ℝ

theorem lineForm_apply (s : ℝ) (q : ℝ × ℝ) : lineForm s q = q.2 + s * q.1 := by
  simp [lineForm]

theorem pd_lift (hS : UniqueDiffOn ℝ S) {I : Set ℝ} {s : ℝ} {h : ℝ → ℝ}
    (hmap : ∀ q ∈ S, q.2 + s * q.1 ∈ I) (hh : DifferentiableOn ℝ h I) (b : Bool) :
    EqOn (pd S b (fun q => h (q.2 + s * q.1)))
      (fun q => (if b then s else 1) * derivWithin h I (q.2 + s * q.1)) S := by
  intro x hx
  have hL : HasFDerivWithinAt (fun q : ℝ × ℝ => q.2 + s * q.1) (lineForm s) S x := by
    have := (lineForm s).hasFDerivAt.hasFDerivWithinAt (s := S) (x := x)
    rwa [show (⇑(lineForm s)) = fun q : ℝ × ℝ => q.2 + s * q.1 from
      funext (lineForm_apply s)] at this
  have hd : HasDerivWithinAt h (derivWithin h I (x.2 + s * x.1)) I (x.2 + s * x.1) :=
    (hh _ (hmap x hx)).hasDerivWithinAt
  have hc := hd.comp_hasFDerivWithinAt x hL (fun q hq => hmap q hq)
  have he : (fun q : ℝ × ℝ => h (q.2 + s * q.1)) = h ∘ fun q => q.2 + s * q.1 := rfl
  simp only [pd_apply]
  rw [he, hc.fderivWithin (hS x hx)]
  cases b <;> simp [lineForm_apply, mul_comm]

theorem cls_lift (hP : GoodPred S P) (hS : UniqueDiffOn ℝ S) (hconv : Convex ℝ S)
    (hcpt : IsCompact S) {I : Set ℝ} (hI : UniqueDiffOn ℝ I) {s : ℝ}
    (hmap : ∀ q ∈ S, q.2 + s * q.1 ∈ I) :
    ∀ (j : ℕ) (h : ℝ → ℝ), ContDiffOn ℝ j h I →
      P (fun q => iteratedDerivWithin j h I (q.2 + s * q.1)) →
      Cls S P j (fun q => h (q.2 + s * q.1)) := by
  have hcont : ∀ {h : ℝ → ℝ}, ContinuousOn h I → ContinuousOn (fun q => h (q.2 + s * q.1)) S :=
    fun hh => hh.comp (by fun_prop) (fun q hq => hmap q hq)
  intro j
  induction j with
  | zero =>
      intro h hh htop
      refine ⟨hcont hh.continuousOn, ?_⟩
      simpa using htop
  | succ j ih =>
      intro h hh htop
      have hlin : ContDiffOn ℝ (j + 1 : ℕ) (fun q : ℝ × ℝ => q.2 + s * q.1) S := by
        have := (lineForm s).contDiff (n := ((j + 1 : ℕ) : WithTop ℕ∞)) |>.contDiffOn (s := S)
        rwa [show (⇑(lineForm s)) = fun q : ℝ × ℝ => q.2 + s * q.1 from
          funext (lineForm_apply s)] at this
      refine ⟨hh.comp hlin (fun q hq => hmap q hq), fun b => ?_⟩
      have hd : ContDiffOn ℝ j (derivWithin h I) I := hh.derivWithin hI (by norm_cast)
      have htop' : P (fun q => iteratedDerivWithin j (derivWithin h I) I (q.2 + s * q.1)) := by
        rw [← iteratedDerivWithin_succ']; exact htop
      have := ih (derivWithin h I) hd htop'
      exact cls_congr hP (cls_const_mul hP hS hconv hcpt _ this)
        (pd_lift hS hmap (hh.differentiableOn (by norm_cast)) b).symm

/-! ### `Cls` versus the source's order-`j` derivative families -/

theorem foldr_ofFn_succ {j : ℕ} (d : Fin (j + 1) → Bool) (f : ℝ × ℝ → ℝ) :
    (List.ofFn d).foldr (fun b g => pd S b g) f =
      (List.ofFn fun i : Fin j => d i.castSucc).foldr (fun b g => pd S b g)
        (pd S (d (Fin.last j)) f) := by
  rw [List.ofFn_succ', List.concat_eq_append, List.foldr_concat]

/-- For `f ∈ C^j(S)`, `Cls S P j f` holds iff every order-`j` within-`S` derivative
`∂^γ f` (`γ ∈ {ρ,t}^j`) satisfies `P`. -/
theorem cls_iff_forall (hS : UniqueDiffOn ℝ S) :
    ∀ (j : ℕ) (f : ℝ × ℝ → ℝ), ContDiffOn ℝ j f S →
      (Cls S P j f ↔ ∀ d : Fin j → Bool, P ((List.ofFn d).foldr (fun b g => pd S b g) f)) := by
  intro j
  induction j with
  | zero =>
      intro f hf
      constructor
      · intro h d; simpa using h.2
      · intro h; exact ⟨hf.continuousOn, by simpa using h Fin.elim0⟩
  | succ j ih =>
      intro f hf
      have hpd : ∀ b, ContDiffOn ℝ j (pd S b f) S := pd_contDiffOn hS hf
      constructor
      · intro h d
        rw [foldr_ofFn_succ]
        exact (ih _ (hpd _)).1 (h.2 _) _
      · intro h
        refine ⟨hf, fun b => (ih _ (hpd b)).2 fun d => ?_⟩
        have := h (Fin.snoc d b)
        rw [foldr_ofFn_succ] at this
        simpa [Fin.snoc_castSucc, Fin.snoc_last] using this

end GC3
end CriticalCollapse
