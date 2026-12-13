module

public import CriticalCollapse.Proofs.Trans.H4Trans
public import CriticalCollapse.Proofs.Calc.Schwarz

@[expose] public section

/-!
# H4-TRANS, the three-times-commuted transport identity

Graph node H4-TRANS ( L.63-L.79, candidate table L.279).
Clause 1 (`∂_u(√r φ_V) = -Q`, `Q = r_V φ_u / (2√r)`) is `h4Trans_transport` in `H4Trans.lean`.
This file proves the commuted clause `∂_u ∂_V³(√r φ_V) = -∂_V³ Q` and the eleven-term expansion
of `2 ∂_V³ Q` (H4-CHECK L.75-L.79), with the frozen within-domain partials `partialU D`,
`partialV D`.

* `h4Trans_expansion` (`k ≥ 4`): the eleven-term expansion.
* `h4Trans_commuted` (`k ≥ 5`, `D ⊆ closure (interior D)`): the commuted identity with the frozen
  outer `partialU D`; Schwarz is applied to `√r φ_V ∈ C⁴`.
* `h4Trans_commutedTransport`: all three clauses together.
* `h4Trans_commuted_slice` (`D = I ×ˢ J`, `1 ≤ j ≤ k - 1`): the B0-SCHWARZ reading, with the outer
  `∂_u` a one-variable slice derivative; for `j = 3` it needs only `k ≥ 4`.
-/

namespace CriticalCollapse
namespace Trans

open Set

variable {D : Set (ℝ × ℝ)}

/-- Lowering the regularity index of a double-null solution (the equations do not depend on
`k`). -/
theorem isDoubleNullSolution_of_le {k j : ℕ} {Λ : ℝ} {Ω2 r φ : ℝ × ℝ → ℝ}
    (h : IsDoubleNullSolution k Λ D Ω2 r φ) (hj : 2 ≤ j) (hjk : j ≤ k) :
    IsDoubleNullSolution j Λ D Ω2 r φ := by
  obtain ⟨_, hU, hΩ, hr, hφ, hpos, heq⟩ := h
  refine ⟨hj, hU, hΩ.of_le (by exact_mod_cast hjk), hr.of_le ?_, hφ.of_le (by exact_mod_cast hjk),
    hpos, heq⟩
  exact_mod_cast (show j + 1 ≤ k + 1 by omega)

/-- Differentiability within `D` from `C^n`, `n ≥ 1`. -/
lemma h4c_dw {f : ℝ × ℝ → ℝ} {n : ℕ} (hf : ContDiffOn ℝ n f D) (hn : 1 ≤ n) {q : ℝ × ℝ}
    (hq : q ∈ D) : DifferentiableWithinAt ℝ f D q :=
  DoubleNull.differentiableWithinAt_of_contDiffOn
    (hf.of_le (by exact_mod_cast hn) : ContDiffOn ℝ 1 f D) one_ne_zero hq

/-- Differentiability of a product, in lambda form. -/
lemma h4c_dmul {f g : ℝ × ℝ → ℝ} {q : ℝ × ℝ} (hf : DifferentiableWithinAt ℝ f D q)
    (hg : DifferentiableWithinAt ℝ g D q) :
    DifferentiableWithinAt ℝ (fun x => f x * g x) D q := hf.mul hg

/-- Differentiability of a sum, in lambda form. -/
lemma h4c_dadd {f g : ℝ × ℝ → ℝ} {q : ℝ × ℝ} (hf : DifferentiableWithinAt ℝ f D q)
    (hg : DifferentiableWithinAt ℝ g D q) :
    DifferentiableWithinAt ℝ (fun x => f x + g x) D q := hf.add hg

/-- Differentiability of a constant multiple, in lambda form. -/
lemma h4c_dcmul {f : ℝ × ℝ → ℝ} {q : ℝ × ℝ} (c : ℝ) (hf : DifferentiableWithinAt ℝ f D q) :
    DifferentiableWithinAt ℝ (fun x => c * f x) D q := hf.const_mul c

/-- Differentiability of a power, in lambda form. -/
lemma h4c_dpow {f : ℝ × ℝ → ℝ} {q : ℝ × ℝ} (m : ℕ) (hf : DifferentiableWithinAt ℝ f D q) :
    DifferentiableWithinAt ℝ (fun x => f x ^ m) D q := hf.pow m

/-- `∂_V` of a `C^{n+1}` function is `C^n`. -/
lemma h4c_cdV {f : ℝ × ℝ → ℝ} {n : ℕ} (hD : UniqueDiffOn ℝ D) (hf : ContDiffOn ℝ (n + 1 : ℕ) f D) :
    ContDiffOn ℝ n (partialV D f) D :=
  Calc.contDiffOn_partialV hD hf

/-- Constant-multiple rule for `partialV`. -/
lemma h4c_partialV_const_mul (hD : UniqueDiffOn ℝ D) {f : ℝ × ℝ → ℝ} (c : ℝ) {q : ℝ × ℝ}
    (hq : q ∈ D) (hf : DifferentiableWithinAt ℝ f D q) :
    partialV D (fun x => c * f x) q = c * partialV D f q := by
  simp [partialV, fderivWithin_const_mul (hD q hq) hf c]

/-- Power rule for `partialV`. -/
lemma h4c_partialV_pow (hD : UniqueDiffOn ℝ D) {f : ℝ × ℝ → ℝ} (m : ℕ) {q : ℝ × ℝ}
    (hq : q ∈ D) (hf : DifferentiableWithinAt ℝ f D q) :
    partialV D (fun x => f x ^ m) q = m * f q ^ (m - 1) * partialV D f q := by
  simp [partialV, fderivWithin_fun_pow (hD q hq) m hf, nsmul_eq_mul, mul_assoc]

/-- Iterated constant-multiple rule. -/
lemma h4c_iter_const_mul (hD : UniqueDiffOn ℝ D) (c : ℝ) (j : ℕ) :
    ∀ {f : ℝ × ℝ → ℝ}, ContDiffOn ℝ j f D →
      EqOn ((partialV D)^[j] (fun x => c * f x)) (fun x => c * (partialV D)^[j] f x) D := by
  induction j with
  | zero => intro f _ x _; rfl
  | succ j ih =>
    intro f hf x hx
    simp only [Function.iterate_succ_apply']
    rw [DoubleNull.partialV_congr (ih (hf.of_le (by exact_mod_cast Nat.le_succ j))) hx]
    have h1 : ContDiffOn ℝ 1 ((partialV D)^[j] f) D :=
      Calc.contDiffOn_iterate_partialV hD j 1 (by simpa [Nat.add_comm] using hf)
    exact h4c_partialV_const_mul hD c hx (h4c_dw h1 le_rfl hx)

/-- Leibniz rule, order 1, as an identity on `D`. -/
lemma h4c_leib1 (hD : UniqueDiffOn ℝ D) {f g : ℝ × ℝ → ℝ} {n : ℕ} (hn : 1 ≤ n)
    (hf : ContDiffOn ℝ n f D) (hg : ContDiffOn ℝ n g D) :
    EqOn (partialV D (fun x => f x * g x))
      (fun x => partialV D f x * g x + f x * partialV D g x) D :=
  fun q hq => DoubleNull.partialV_mul (hD q hq) (h4c_dw hf hn hq) (h4c_dw hg hn hq)

/-- Leibniz rule, order 2, as an identity on `D`. -/
lemma h4c_leib2 (hD : UniqueDiffOn ℝ D) {f g : ℝ × ℝ → ℝ} {n : ℕ} (hn : 2 ≤ n)
    (hf : ContDiffOn ℝ n f D) (hg : ContDiffOn ℝ n g D) :
    EqOn (partialV D (partialV D (fun x => f x * g x)))
      (fun x => partialV D (partialV D f) x * g x + 2 * (partialV D f x * partialV D g x) +
        f x * partialV D (partialV D g) x) D := by
  intro q hq
  have hf2 : ContDiffOn ℝ 2 f D := hf.of_le (by exact_mod_cast hn)
  have hg2 : ContDiffOn ℝ 2 g D := hg.of_le (by exact_mod_cast hn)
  have hf1 : ContDiffOn ℝ 1 (partialV D f) D := h4c_cdV hD hf2
  have hg1 : ContDiffOn ℝ 1 (partialV D g) D := h4c_cdV hD hg2
  rw [DoubleNull.partialV_congr (h4c_leib1 hD (by norm_num : 1 ≤ 2) hf2 hg2) hq]
  have df := h4c_dw hf2 (by norm_num) hq
  have dg := h4c_dw hg2 (by norm_num) hq
  have df1 := h4c_dw hf1 le_rfl hq
  have dg1 := h4c_dw hg1 le_rfl hq
  rw [DoubleNull.partialV_add (hD q hq) (h4c_dmul df1 dg) (h4c_dmul df dg1),
    DoubleNull.partialV_mul (hD q hq) df1 dg, DoubleNull.partialV_mul (hD q hq) df dg1]
  ring

/-- Leibniz rule, order 3, at a point of `D`. -/
lemma h4c_leib3 (hD : UniqueDiffOn ℝ D) {f g : ℝ × ℝ → ℝ} {n : ℕ} (hn : 3 ≤ n)
    (hf : ContDiffOn ℝ n f D) (hg : ContDiffOn ℝ n g D) :
    EqOn (partialV D (partialV D (partialV D (fun x => f x * g x))))
      (fun x => partialV D (partialV D (partialV D f)) x * g x +
        3 * (partialV D (partialV D f) x * partialV D g x) +
        3 * (partialV D f x * partialV D (partialV D g) x) +
        f x * partialV D (partialV D (partialV D g)) x) D := by
  intro q hq
  have hf3 : ContDiffOn ℝ 3 f D := hf.of_le (by exact_mod_cast hn)
  have hg3 : ContDiffOn ℝ 3 g D := hg.of_le (by exact_mod_cast hn)
  have hf2 : ContDiffOn ℝ 2 (partialV D f) D := h4c_cdV hD hf3
  have hg2 : ContDiffOn ℝ 2 (partialV D g) D := h4c_cdV hD hg3
  have hf1 : ContDiffOn ℝ 1 (partialV D (partialV D f)) D := h4c_cdV hD hf2
  have hg1 : ContDiffOn ℝ 1 (partialV D (partialV D g)) D := h4c_cdV hD hg2
  rw [DoubleNull.partialV_congr (h4c_leib2 hD (by norm_num : 2 ≤ 3) hf3 hg3) hq]
  have df := h4c_dw hf3 (by norm_num) hq
  have dg := h4c_dw hg3 (by norm_num) hq
  have df1 := h4c_dw hf2 (by norm_num) hq
  have dg1 := h4c_dw hg2 (by norm_num) hq
  have df2 := h4c_dw hf1 le_rfl hq
  have dg2 := h4c_dw hg1 le_rfl hq
  have hq' := hD q hq
  rw [DoubleNull.partialV_add hq'
      (h4c_dadd (h4c_dmul df2 dg) (h4c_dcmul 2 (h4c_dmul df1 dg1))) (h4c_dmul df dg2),
    DoubleNull.partialV_add hq' (h4c_dmul df2 dg) (h4c_dcmul 2 (h4c_dmul df1 dg1)),
    h4c_partialV_const_mul hD 2 hq (h4c_dmul df1 dg1),
    DoubleNull.partialV_mul hq' df2 dg, DoubleNull.partialV_mul hq' df1 dg1,
    DoubleNull.partialV_mul hq' df dg2]
  ring

section Root

variable {r : ℝ × ℝ → ℝ}

/-- First `V`-derivative of `r^{-1/2} = (√r)⁻¹`: `∂_V r^{-1/2} = -(1/2) r_V r^{-3/2}`. -/
lemma h4c_root1 (hD : UniqueDiffOn ℝ D) (hr : ContDiffOn ℝ 1 r D) (hrpos : ∀ q ∈ D, 0 < r q)
    {q : ℝ × ℝ} (hq : q ∈ D) :
    partialV D (fun x => (Real.sqrt (r x))⁻¹) q =
      -(1 / 2) * partialV D r q * (Real.sqrt (r q))⁻¹ ^ 3 := by
  have hne : r q ≠ 0 := (hrpos q hq).ne'
  have hs : Real.sqrt (r q) ≠ 0 := (Real.sqrt_pos.2 (hrpos q hq)).ne'
  have hg : HasDerivAt (fun t => (Real.sqrt t)⁻¹)
      (-(1 / (2 * Real.sqrt (r q))) / Real.sqrt (r q) ^ 2) (r q) :=
    (Real.hasDerivAt_sqrt hne).inv hs
  have hrd := (h4c_dw hr le_rfl hq).hasFDerivWithinAt
  have hc := hg.comp_hasFDerivWithinAt q hrd
  have e := DoubleNull.partialV_eq_of_hasFDerivWithinAt hc (hD q hq)
  have e2 : partialV D (fun x => (Real.sqrt (r x))⁻¹) q =
      partialV D ((fun t => (Real.sqrt t)⁻¹) ∘ r) q := rfl
  rw [e2, e]
  simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
  have : fderivWithin ℝ r D q (0, 1) = partialV D r q := rfl
  rw [this]
  field_simp

/-- Regularity of `(√r)⁻¹`. -/
lemma h4c_root_cd {n : ℕ} (hr : ContDiffOn ℝ n r D) (hrpos : ∀ q ∈ D, 0 < r q) :
    ContDiffOn ℝ n (fun x => (Real.sqrt (r x))⁻¹) D :=
  (hr.sqrt (fun q hq => (hrpos q hq).ne')).inv
    (fun q hq => (Real.sqrt_pos.2 (hrpos q hq)).ne')

/-- `∂_V` of a power of `r^{-1/2}`: `∂_V (r^{-1/2})^m = -(m/2) r_V (r^{-1/2})^{m+2}`. -/
lemma h4c_rootPow (hD : UniqueDiffOn ℝ D) (hr : ContDiffOn ℝ 1 r D) (hrpos : ∀ q ∈ D, 0 < r q)
    (m : ℕ) (hm : 1 ≤ m) {q : ℝ × ℝ} (hq : q ∈ D) :
    partialV D (fun x => (Real.sqrt (r x))⁻¹ ^ m) q =
      -(m / 2) * partialV D r q * (Real.sqrt (r q))⁻¹ ^ (m + 2) := by
  rw [h4c_partialV_pow hD m hq (h4c_dw (h4c_root_cd hr hrpos) le_rfl hq),
    h4c_root1 hD hr hrpos hq]
  obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  push_cast
  ring

/-- Second `V`-derivative of `r^{-1/2}` on `D`. -/
lemma h4c_root2 (hD : UniqueDiffOn ℝ D) (hr : ContDiffOn ℝ 2 r D) (hrpos : ∀ q ∈ D, 0 < r q) :
    EqOn (partialV D (partialV D (fun x => (Real.sqrt (r x))⁻¹)))
      (fun x => -(1 / 2) * partialV D (partialV D r) x * (Real.sqrt (r x))⁻¹ ^ 3 +
        (3 / 4) * partialV D r x ^ 2 * (Real.sqrt (r x))⁻¹ ^ 5) D := by
  intro q hq
  have hr1 : ContDiffOn ℝ 1 r D := hr.of_le (by norm_num)
  rw [DoubleNull.partialV_congr (fun x hx => h4c_root1 hD hr1 hrpos hx) hq]
  have hA : ContDiffOn ℝ 1 (partialV D r) D := h4c_cdV hD hr
  have dA := h4c_dw hA le_rfl hq
  have dC3 : DifferentiableWithinAt ℝ (fun x => (Real.sqrt (r x))⁻¹ ^ 3) D q :=
    h4c_dpow 3 (h4c_dw (h4c_root_cd hr1 hrpos) le_rfl hq)
  rw [DoubleNull.partialV_mul (hD q hq) (h4c_dcmul (-(1 / 2)) dA) dC3,
    h4c_partialV_const_mul hD _ hq dA, h4c_rootPow hD hr1 hrpos 3 (by norm_num) hq]
  push_cast
  ring

/-- Third `V`-derivative of `r^{-1/2}` at a point of `D`. -/
lemma h4c_root3 (hD : UniqueDiffOn ℝ D) (hr : ContDiffOn ℝ 3 r D) (hrpos : ∀ q ∈ D, 0 < r q)
    {q : ℝ × ℝ} (hq : q ∈ D) :
    partialV D (partialV D (partialV D (fun x => (Real.sqrt (r x))⁻¹))) q =
      -(1 / 2) * partialV D (partialV D (partialV D r)) q * (Real.sqrt (r q))⁻¹ ^ 3 +
        (9 / 4) * partialV D r q * partialV D (partialV D r) q * (Real.sqrt (r q))⁻¹ ^ 5 -
        (15 / 8) * partialV D r q ^ 3 * (Real.sqrt (r q))⁻¹ ^ 7 := by
  have hr1 : ContDiffOn ℝ 1 r D := hr.of_le (by norm_num)
  have hr2 : ContDiffOn ℝ 2 r D := hr.of_le (by norm_num)
  rw [DoubleNull.partialV_congr (h4c_root2 hD hr2 hrpos) hq]
  have hA : ContDiffOn ℝ 2 (partialV D r) D := h4c_cdV hD hr
  have hA1 : ContDiffOn ℝ 1 (partialV D (partialV D r)) D := h4c_cdV hD hA
  have dA := h4c_dw hA (by norm_num) hq
  have dA1 := h4c_dw hA1 le_rfl hq
  have dC := h4c_dw (h4c_root_cd hr1 hrpos) le_rfl hq
  have hq' := hD q hq
  rw [DoubleNull.partialV_add hq' (h4c_dmul (h4c_dcmul (-(1 / 2)) dA1) (h4c_dpow 3 dC))
      (h4c_dmul (h4c_dcmul (3 / 4) (h4c_dpow 2 dA)) (h4c_dpow 5 dC)),
    DoubleNull.partialV_mul hq' (h4c_dcmul (-(1 / 2)) dA1) (h4c_dpow 3 dC),
    DoubleNull.partialV_mul hq' (h4c_dcmul (3 / 4) (h4c_dpow 2 dA)) (h4c_dpow 5 dC),
    h4c_partialV_const_mul hD _ hq dA1, h4c_partialV_const_mul hD _ hq (h4c_dpow 2 dA),
    h4c_partialV_pow hD 2 hq dA,
    h4c_rootPow hD hr1 hrpos 3 (by norm_num) hq, h4c_rootPow hD hr1 hrpos 5 (by norm_num) hq]
  push_cast
  ring

end Root

/-- Graph node H4-TRANS: the eleven-term expansion of the
commuted source, `2 ∂_V³ Q = r_VVVV φ_u r^{-1/2} + r_V φ_uVVV r^{-1/2} + 3 r_VVV φ_uV r^{-1/2}
+ 3 r_VV φ_uVV r^{-1/2} - (3/2) r_V² φ_uVV r^{-3/2} - (3/2) r_VV² φ_u r^{-3/2}
- 2 r_V r_VVV φ_u r^{-3/2} - (9/2) r_V r_VV φ_uV r^{-3/2} + (9/4) r_V³ φ_uV r^{-5/2}
+ (9/2) r_V² r_VV φ_u r^{-5/2} - (15/8) r_V⁴ φ_u r^{-7/2}`, with `Q = r_V φ_u / (2√r)`,
`r^{-j/2} = 1/(√r)^j`, `φ_uV^j := ∂_V^j ∂_u φ` and all partials the frozen within-`D` ones.
Needs `IsDoubleNullSolution k` with `k ≥ 4` (`φ_u ∈ C³`). Chart-agnostic: the same statement
is the `(u,v)` form (H4-CHECK L.146). -/
theorem h4Trans_expansion {k : ℕ} {Λ : ℝ} {Ω2 r φ : ℝ × ℝ → ℝ}
    (hsol : IsDoubleNullSolution k Λ D Ω2 r φ) (hk : 4 ≤ k) (hrpos : ∀ q ∈ D, 0 < r q)
    {p : ℝ × ℝ} (hp : p ∈ D) :
    2 * (partialV D)^[3]
        (fun q => partialV D r q * partialU D φ q / (2 * Real.sqrt (r q))) p =
      (partialV D)^[4] r p * partialU D φ p / Real.sqrt (r p) +
      partialV D r p * (partialV D)^[3] (partialU D φ) p / Real.sqrt (r p) +
      3 * (partialV D)^[3] r p * partialV D (partialU D φ) p / Real.sqrt (r p) +
      3 * (partialV D)^[2] r p * (partialV D)^[2] (partialU D φ) p / Real.sqrt (r p) -
      3 / 2 * partialV D r p ^ 2 * (partialV D)^[2] (partialU D φ) p / Real.sqrt (r p) ^ 3 -
      3 / 2 * (partialV D)^[2] r p ^ 2 * partialU D φ p / Real.sqrt (r p) ^ 3 -
      2 * partialV D r p * (partialV D)^[3] r p * partialU D φ p / Real.sqrt (r p) ^ 3 -
      9 / 2 * partialV D r p * (partialV D)^[2] r p * partialV D (partialU D φ) p /
        Real.sqrt (r p) ^ 3 +
      9 / 4 * partialV D r p ^ 3 * partialV D (partialU D φ) p / Real.sqrt (r p) ^ 5 +
      9 / 2 * partialV D r p ^ 2 * (partialV D)^[2] r p * partialU D φ p / Real.sqrt (r p) ^ 5 -
      15 / 8 * partialV D r p ^ 4 * partialU D φ p / Real.sqrt (r p) ^ 7 := by
  obtain ⟨_, hD, _, hr, hφ, _, _⟩ := hsol
  have hr4 : ContDiffOn ℝ (3 + 1 : ℕ) r D :=
    hr.of_le (by exact_mod_cast (show 3 + 1 ≤ k + 1 by omega))
  have hr3 : ContDiffOn ℝ 3 r D := hr4.of_le (by norm_num)
  have hA : ContDiffOn ℝ 3 (partialV D r) D := h4c_cdV hD hr4
  have hB : ContDiffOn ℝ 3 (partialU D φ) D :=
    Calc.contDiffOn_partialU hD (n := 3) (hφ.of_le (by exact_mod_cast (show 3 + 1 ≤ k by omega)))
  have hC : ContDiffOn ℝ 3 (fun x => (Real.sqrt (r x))⁻¹) D := h4c_root_cd hr3 hrpos
  have hAB : ContDiffOn ℝ 3 (fun x => partialV D r x * partialU D φ x) D := hA.mul hB
  have hP : ContDiffOn ℝ 3
      (fun x => (partialV D r x * partialU D φ x) * (Real.sqrt (r x))⁻¹) D := hAB.mul hC
  have hQ : (fun q => partialV D r q * partialU D φ q / (2 * Real.sqrt (r q))) =
      fun q => (1 / 2) * ((partialV D r q * partialU D φ q) * (Real.sqrt (r q))⁻¹) := by
    funext q
    rw [div_eq_mul_inv, mul_inv]
    ring
  rw [hQ, h4c_iter_const_mul hD (1 / 2) 3 hP hp]
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [h4c_leib3 hD le_rfl hAB hC hp]
  simp only []
  rw [h4c_leib3 hD le_rfl hA hB hp, h4c_leib2 hD (by norm_num) hA hB hp,
    h4c_leib1 hD (by norm_num) hA hB hp, h4c_root3 hD hr3 hrpos hp,
    h4c_root2 hD (hr3.of_le (by norm_num)) hrpos hp,
    h4c_root1 hD (hr3.of_le (by norm_num)) hrpos hp]
  have hs : Real.sqrt (r p) ≠ 0 := (Real.sqrt_pos.2 (hrpos p hp)).ne'
  field_simp
  ring

/-- Graph node H4-TRANS: the commuted transport identity
`∂_u ∂_V³(√r φ_V) = -∂_V³ Q`, `Q = r_V φ_u / (2√r)`, with the frozen within-`D` partials.
Commuting `∂_u` past `∂_V³` (Schwarz, `Calc.iterate_partialV_partialU_comm`) needs
`√r φ_V ∈ C⁴`, i.e. `IsDoubleNullSolution k` with `k ≥ 5`, and the typing premise
`D ⊆ closure (interior D)` (every point of `D` a limit of interior points, as in). -/
theorem h4Trans_commuted {k : ℕ} {Λ : ℝ} {Ω2 r φ : ℝ × ℝ → ℝ}
    (hsol : IsDoubleNullSolution k Λ D Ω2 r φ) (hk : 5 ≤ k) (hrpos : ∀ q ∈ D, 0 < r q)
    (hint : D ⊆ closure (interior D)) {p : ℝ × ℝ} (hp : p ∈ D) :
    partialU D ((partialV D)^[3] (fun q => Real.sqrt (r q) * partialV D φ q)) p =
      -(partialV D)^[3]
        (fun q => partialV D r q * partialU D φ q / (2 * Real.sqrt (r q))) p := by
  have hsol4 := isDoubleNullSolution_of_le hsol (by norm_num) (by omega : 4 ≤ k)
  obtain ⟨_, hD, _, hr, hφ, _, _⟩ := hsol
  have hr4 : ContDiffOn ℝ 4 r D :=
    hr.of_le (by exact_mod_cast (show 4 ≤ k + 1 by omega))
  have hφV : ContDiffOn ℝ 4 (partialV D φ) D :=
    h4c_cdV hD (n := 4) (hφ.of_le (by exact_mod_cast (show 4 + 1 ≤ k by omega)))
  have hroot : ContDiffOn ℝ 4 (fun q => Real.sqrt (r q)) D :=
    hr4.sqrt (fun q hq => (hrpos q hq).ne')
  have hF : ContDiffOn ℝ (3 + 1 : ℕ) (fun q => Real.sqrt (r q) * partialV D φ q) D :=
    hroot.mul hφV
  have hA : ContDiffOn ℝ 3 (partialV D r) D := h4c_cdV hD (n := 3) hr4
  have hB : ContDiffOn ℝ 3 (partialU D φ) D :=
    Calc.contDiffOn_partialU hD (n := 3) (hφ.of_le (by exact_mod_cast (show 3 + 1 ≤ k by omega)))
  have hQ : ContDiffOn ℝ 3
      (fun q => partialV D r q * partialU D φ q / (2 * Real.sqrt (r q))) D :=
    (hA.mul hB).div (contDiffOn_const.mul (hroot.of_le (by norm_num)))
      (fun q hq => mul_ne_zero two_ne_zero (Real.sqrt_pos.2 (hrpos q hq)).ne')
  rw [← Calc.iterate_partialV_partialU_comm hD hint 3 hF hp]
  have htr : EqOn (partialU D (fun q => Real.sqrt (r q) * partialV D φ q))
      (fun q => -1 * (partialV D r q * partialU D φ q / (2 * Real.sqrt (r q)))) D := by
    intro q hq
    rw [h4Trans_transport hsol4 hrpos hq]
    ring
  rw [Calc.iterate_partialV_congr 3 htr hp, h4c_iter_const_mul hD (-1) 3 hQ hp]
  ring

/-- Graph node H4-TRANS, all clauses on a `C^k`
double-null solution with `k ≥ 5` and `r > 0`, on a domain each of whose points is a limit of
interior points: (1) `∂_u(√r φ_V) = -r_V φ_u/(2√r) = -Q`; (2) `∂_u ∂_V³(√r φ_V) = -∂_V³ Q`;
(3) the eleven-term expansion of `2 ∂_V³ Q`. Chart-agnostic, hence also the `(u,v)` form. -/
theorem h4Trans_commutedTransport {k : ℕ} {Λ : ℝ} {Ω2 r φ : ℝ × ℝ → ℝ}
    (hsol : IsDoubleNullSolution k Λ D Ω2 r φ) (hk : 5 ≤ k) (hrpos : ∀ q ∈ D, 0 < r q)
    (hint : D ⊆ closure (interior D)) {p : ℝ × ℝ} (hp : p ∈ D) :
    partialU D (fun q => Real.sqrt (r q) * partialV D φ q) p =
        -(partialV D r p * partialU D φ p) / (2 * Real.sqrt (r p)) ∧
      partialU D ((partialV D)^[3] (fun q => Real.sqrt (r q) * partialV D φ q)) p =
        -(partialV D)^[3]
          (fun q => partialV D r q * partialU D φ q / (2 * Real.sqrt (r q))) p ∧
      2 * (partialV D)^[3]
          (fun q => partialV D r q * partialU D φ q / (2 * Real.sqrt (r q))) p =
        (partialV D)^[4] r p * partialU D φ p / Real.sqrt (r p) +
        partialV D r p * (partialV D)^[3] (partialU D φ) p / Real.sqrt (r p) +
        3 * (partialV D)^[3] r p * partialV D (partialU D φ) p / Real.sqrt (r p) +
        3 * (partialV D)^[2] r p * (partialV D)^[2] (partialU D φ) p / Real.sqrt (r p) -
        3 / 2 * partialV D r p ^ 2 * (partialV D)^[2] (partialU D φ) p / Real.sqrt (r p) ^ 3 -
        3 / 2 * (partialV D)^[2] r p ^ 2 * partialU D φ p / Real.sqrt (r p) ^ 3 -
        2 * partialV D r p * (partialV D)^[3] r p * partialU D φ p / Real.sqrt (r p) ^ 3 -
        9 / 2 * partialV D r p * (partialV D)^[2] r p * partialV D (partialU D φ) p /
          Real.sqrt (r p) ^ 3 +
        9 / 4 * partialV D r p ^ 3 * partialV D (partialU D φ) p / Real.sqrt (r p) ^ 5 +
        9 / 2 * partialV D r p ^ 2 * (partialV D)^[2] r p * partialU D φ p /
          Real.sqrt (r p) ^ 5 -
        15 / 8 * partialV D r p ^ 4 * partialU D φ p / Real.sqrt (r p) ^ 7 :=
  ⟨h4Trans_transport (isDoubleNullSolution_of_le hsol (by norm_num) (by omega)) hrpos hp,
    h4Trans_commuted hsol hk hrpos hint hp,
    h4Trans_expansion hsol (by omega) hrpos hp⟩

/-- Graph node H4-TRANS clause 1 for every regularity index `k` (the landed
`h4Trans_transport` fixes `k = 4`; recommends the general form): on a `C^k`
double-null solution with `r > 0`, `∂_u(√r φ_V) = -r_V φ_u/(2√r)`. Same proof. -/
theorem h4Trans_transport_anyK {k : ℕ} {Λ : ℝ} {Ω2 r φ : ℝ × ℝ → ℝ}
    (hsol : IsDoubleNullSolution k Λ D Ω2 r φ) (hrpos : ∀ p ∈ D, 0 < r p)
    {p : ℝ × ℝ} (hp : p ∈ D) :
    partialU D (fun q => Real.sqrt (r q) * partialV D φ q) p =
      -(partialV D r p * partialU D φ p) / (2 * Real.sqrt (r p)) := by
  rcases hsol with ⟨hk, hD, _, hr, hφ, _, hwave⟩
  have hD' := hD p hp
  have hr1 : ContDiffOn ℝ 1 r D := hr.of_le (by exact_mod_cast (show 1 ≤ k + 1 by omega))
  have hφ2 : ContDiffOn ℝ 2 φ D := hφ.of_le (by exact_mod_cast hk)
  have hrDiff := DoubleNull.differentiableWithinAt_of_contDiffOn hr1 (by norm_num) hp
  have hφVDiff := DoubleNull.differentiableWithinAt_partialV hφ2 hD hp
  have hrootDiff : DifferentiableWithinAt ℝ (fun q => Real.sqrt (r q)) D p :=
    hrDiff.sqrt (ne_of_gt (hrpos p hp))
  have hrootD : partialU D (fun q => Real.sqrt (r q)) p =
      partialU D r p / (2 * Real.sqrt (r p)) := by
    rw [DoubleNull.partialU_eq_of_hasFDerivWithinAt
      ((hrDiff.hasFDerivWithinAt.sqrt (ne_of_gt (hrpos p hp)))) hD']
    simp [partialU, smul_eq_mul, mul_comm]
    field_simp [ne_of_gt (Real.sqrt_pos.2 (hrpos p hp))]
  rw [DoubleNull.partialU_mul hD' hrootDiff hφVDiff, hrootD]
  have hw := (hwave p hp).1
  have hs : Real.sqrt (r p) ≠ 0 := ne_of_gt (Real.sqrt_pos.2 (hrpos p hp))
  have hsq : Real.sqrt (r p) ^ 2 = r p := Real.sq_sqrt (hrpos p hp).le
  field_simp [hs]
  rw [hsq]
  nlinarith [hw]

section Slice

variable {I J : Set ℝ}

/-- A product of nontrivial intervals is contained in the closure of its interior. -/
lemma h4c_prod_subset_closure_interior (hI : I.OrdConnected) (hInt : I.Nontrivial)
    (hJ : J.OrdConnected) (hJnt : J.Nontrivial) : I ×ˢ J ⊆ closure (interior (I ×ˢ J)) := by
  have h1 : ∀ {K : Set ℝ}, K.OrdConnected → K.Nontrivial → K ⊆ closure (interior K) := by
    intro K hK hKnt
    rw [(hK.convex (𝕜 := ℝ)).closure_interior_eq_closure_of_nonempty_interior
      (Calc.interior_nonempty_of_ordConnected hK hKnt)]
    exact subset_closure
  rw [interior_prod_eq, closure_prod_eq]
  exact prod_mono (h1 hI hInt) (h1 hJ hJnt)

/-- A derivative within `I ×ˢ J` gives the `u`-slice derivative within `I`. -/
lemma h4c_sliceU {f : ℝ × ℝ → ℝ} {p : ℝ × ℝ} (hp : p ∈ I ×ˢ J)
    (hD : UniqueDiffWithinAt ℝ (I ×ˢ J) p) (hf : DifferentiableWithinAt ℝ f (I ×ˢ J) p) :
    HasDerivWithinAt (fun s => f (s, p.2)) (partialU (I ×ˢ J) f p) I p.1 := by
  have hl : HasDerivWithinAt (fun s : ℝ => (s, p.2)) ((1 : ℝ), (0 : ℝ)) I p.1 :=
    (hasDerivWithinAt_id p.1 I).prodMk (hasDerivWithinAt_const p.1 I p.2)
  have hmap : MapsTo (fun s : ℝ => (s, p.2)) I (I ×ˢ J) := fun s hs => ⟨hs, hp.2⟩
  have h := hf.hasFDerivWithinAt.comp_hasDerivWithinAt (x := p.1) hl hmap
  rw [DoubleNull.partialU_eq_of_hasFDerivWithinAt hf.hasFDerivWithinAt hD]
  exact h

/-- A derivative within `I ×ˢ J` gives the `V`-slice derivative within `J`. -/
lemma h4c_sliceV {f : ℝ × ℝ → ℝ} {p : ℝ × ℝ} (hp : p ∈ I ×ˢ J)
    (hD : UniqueDiffWithinAt ℝ (I ×ˢ J) p) (hf : DifferentiableWithinAt ℝ f (I ×ˢ J) p) :
    HasDerivWithinAt (fun t => f (p.1, t)) (partialV (I ×ˢ J) f p) J p.2 := by
  have hl : HasDerivWithinAt (fun t : ℝ => (p.1, t)) ((0 : ℝ), (1 : ℝ)) J p.2 :=
    (hasDerivWithinAt_const p.2 J p.1).prodMk (hasDerivWithinAt_id p.2 J)
  have hmap : MapsTo (fun t : ℝ => (p.1, t)) J (I ×ˢ J) := fun t ht => ⟨hp.1, ht⟩
  have h := hf.hasFDerivWithinAt.comp_hasDerivWithinAt (x := p.2) hl hmap
  rw [DoubleNull.partialV_eq_of_hasFDerivWithinAt hf.hasFDerivWithinAt hD]
  exact h

/-- Graph node H4-TRANS, slice reading ( "in ℛ_Ext as an identity of
continuous functions via B0-SCHWARZ"; L.237-L.243): on a product `I ×ˢ J` of nontrivial
intervals, for a `C^k` double-null solution with `r > 0` and `1 ≤ j ≤ k - 1`, the `u`-slice
derivative (one-sided at endpoints) of `∂_V^j(√r φ_V)` exists and equals `-∂_V^j Q`,
`Q = r_V φ_u / (2√r)`. Here `∂_V^j` is the frozen within-domain partial; the outer `∂_u` is the
one-variable derivative of `s ↦ ∂_V^j(√r φ_V)(s, V)` within `I`, as in B0-SCHWARZ. For `j = 3`
this is the three-times-commuted form under `k ≥ 4`; for `j = 2`, `k = 3` it is the identity
`∂_u G = -∂_V² Q` of H4-CHECK L.239. -/
theorem h4Trans_commuted_slice (hI : I.OrdConnected) (hInt : I.Nontrivial)
    (hJ : J.OrdConnected) (hJnt : J.Nontrivial) {k j : ℕ} {Λ : ℝ} {Ω2 r φ : ℝ × ℝ → ℝ}
    (hsol : IsDoubleNullSolution k Λ (I ×ˢ J) Ω2 r φ) (hj : 1 ≤ j) (hjk : j + 1 ≤ k)
    (hrpos : ∀ q ∈ I ×ˢ J, 0 < r q) {p : ℝ × ℝ} (hp : p ∈ I ×ˢ J) :
    HasDerivWithinAt
      (fun s => (partialV (I ×ˢ J))^[j]
        (fun q => Real.sqrt (r q) * partialV (I ×ˢ J) φ q) (s, p.2))
      (-(partialV (I ×ˢ J))^[j]
        (fun q => partialV (I ×ˢ J) r q * partialU (I ×ˢ J) φ q /
          (2 * Real.sqrt (r q))) p) I p.1 := by
  obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
  have hsol2 := isDoubleNullSolution_of_le hsol (le_refl 2) (by omega : 2 ≤ k)
  obtain ⟨_, hD, _, hr, hφ, _, _⟩ := hsol
  have hint : I ×ˢ J ⊆ closure (interior (I ×ˢ J)) :=
    h4c_prod_subset_closure_interior hI hInt hJ hJnt
  have hrk : ContDiffOn ℝ k r (I ×ˢ J) := hr.of_le (by exact_mod_cast Nat.le_succ k)
  have hroot : ContDiffOn ℝ k (fun q => Real.sqrt (r q)) (I ×ˢ J) :=
    hrk.sqrt (fun q hq => (hrpos q hq).ne')
  have hφV : ContDiffOn ℝ (i + 1 : ℕ) (partialV (I ×ˢ J) φ) (I ×ˢ J) :=
    h4c_cdV hD (hφ.of_le (by exact_mod_cast (show i + 1 + 1 ≤ k by omega)))
  have hF : ContDiffOn ℝ (i + 1 : ℕ)
      (fun q => Real.sqrt (r q) * partialV (I ×ˢ J) φ q) (I ×ˢ J) :=
    (hroot.of_le (by exact_mod_cast (show i + 1 ≤ k by omega))).mul hφV
  have hA : ContDiffOn ℝ (i + 1 : ℕ) (partialV (I ×ˢ J) r) (I ×ˢ J) :=
    h4c_cdV hD (hr.of_le (by exact_mod_cast (show i + 1 + 1 ≤ k + 1 by omega)))
  have hB : ContDiffOn ℝ (i + 1 : ℕ) (partialU (I ×ˢ J) φ) (I ×ˢ J) :=
    Calc.contDiffOn_partialU hD (hφ.of_le (by exact_mod_cast (show i + 1 + 1 ≤ k by omega)))
  have hQ : ContDiffOn ℝ (i + 1 : ℕ) (fun q => partialV (I ×ˢ J) r q * partialU (I ×ˢ J) φ q /
      (2 * Real.sqrt (r q))) (I ×ˢ J) :=
    (hA.mul hB).div (contDiffOn_const.mul
      (hroot.of_le (by exact_mod_cast (show i + 1 ≤ k by omega))))
      (fun q hq => mul_ne_zero two_ne_zero (Real.sqrt_pos.2 (hrpos q hq)).ne')
  have hg : ContDiffOn ℝ (0 + 1 : ℕ) ((partialV (I ×ˢ J))^[i]
      (fun q => Real.sqrt (r q) * partialV (I ×ˢ J) φ q)) (I ×ˢ J) :=
    Calc.contDiffOn_iterate_partialV hD i (0 + 1) (by simpa [Nat.add_comm] using hF)
  have hgQ : ContDiffOn ℝ 1 ((partialV (I ×ˢ J))^[i] (fun q => partialV (I ×ˢ J) r q *
      partialU (I ×ˢ J) φ q / (2 * Real.sqrt (r q)))) (I ×ˢ J) :=
    Calc.contDiffOn_iterate_partialV hD i 1 (by simpa [Nat.add_comm] using hQ)
  have hQj : ContDiffOn ℝ 0 ((partialV (I ×ˢ J))^[i + 1] (fun q => partialV (I ×ˢ J) r q *
      partialU (I ×ˢ J) φ q / (2 * Real.sqrt (r q)))) (I ×ˢ J) :=
    Calc.contDiffOn_iterate_partialV hD (i + 1) 0 (by simpa using hQ)
  have htr : EqOn (partialU (I ×ˢ J) (fun q => Real.sqrt (r q) * partialV (I ×ˢ J) φ q))
      (fun q => -1 * (partialV (I ×ˢ J) r q * partialU (I ×ˢ J) φ q /
        (2 * Real.sqrt (r q)))) (I ×ˢ J) := by
    intro q hq
    rw [h4Trans_transport_anyK hsol2 hrpos hq]
    ring
  have hcomm := Calc.iterate_partialV_partialU_comm hD hint i hF
  have hgu : EqOn (partialU (I ×ˢ J) ((partialV (I ×ˢ J))^[i]
        (fun q => Real.sqrt (r q) * partialV (I ×ˢ J) φ q)))
      (fun x => -1 * (partialV (I ×ˢ J))^[i] (fun q => partialV (I ×ˢ J) r q *
        partialU (I ×ˢ J) φ q / (2 * Real.sqrt (r q))) x) (I ×ˢ J) := by
    intro q hq
    rw [← hcomm hq, Calc.iterate_partialV_congr i htr hq,
      h4c_iter_const_mul hD (-1) i (hQ.of_le (by exact_mod_cast Nat.le_succ i)) hq]
  have key := Calc.b0Schwarz_mixedPartials hI hJ hJnt
    (g := (partialV (I ×ˢ J))^[i] (fun q => Real.sqrt (r q) * partialV (I ×ˢ J) φ q))
    (gu := partialU (I ×ˢ J) ((partialV (I ×ˢ J))^[i]
      (fun q => Real.sqrt (r q) * partialV (I ×ˢ J) φ q)))
    (gv := partialV (I ×ˢ J) ((partialV (I ×ˢ J))^[i]
      (fun q => Real.sqrt (r q) * partialV (I ×ˢ J) φ q)))
    (gvu := fun q => -(partialV (I ×ˢ J))^[i + 1] (fun q => partialV (I ×ˢ J) r q *
      partialU (I ×ˢ J) φ q / (2 * Real.sqrt (r q))) q)
    hg.continuousOn (Calc.contDiffOn_partialU hD hg).continuousOn
    (Calc.contDiffOn_partialV hD hg).continuousOn hQj.continuousOn.neg
    (fun q hq => h4c_sliceU hq (hD q hq) (h4c_dw hg (by norm_num) hq))
    (fun q hq => h4c_sliceV hq (hD q hq) (h4c_dw hg (by norm_num) hq))
    (by
      intro q hq
      have hq' : (q.1, q.2) ∈ I ×ˢ J := hq
      have dQ := h4c_dw hgQ le_rfl hq
      have h1 := h4c_sliceV hq (hD q hq) (h4c_dcmul (-1) dQ)
      rw [h4c_partialV_const_mul hD (-1) hq dQ] at h1
      have h2 := h1.congr (fun t ht => hgu ⟨hq.1, ht⟩) (hgu hq')
      convert h2 using 1
      rw [Function.iterate_succ_apply']
      ring)
    p hp
  simpa only [Function.iterate_succ_apply'] using key

end Slice

end Trans
end CriticalCollapse
