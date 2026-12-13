module

public import CriticalCollapse.Proofs.NonColl.LapseJets

@[expose] public section

namespace CriticalCollapse.NonColl

open Set Finset
open scoped Pointwise

/-- Graph node P:non-collapsing-data-definition#jet-compatibility
(BN-06(iii), conversion to the physical lapse): equality of finite
within-domain jets is preserved by the exponential function. The two
one-sided domains may differ. -/
theorem nonCollapsingData_expJets
    {S T : Set ℝ} {p : ℝ} {k : ℕ} {f g : ℝ → ℝ}
    (hS : UniqueDiffOn ℝ S) (hT : UniqueDiffOn ℝ T)
    (hpS : p ∈ S) (hpT : p ∈ T)
    (hf : ContDiffOn ℝ k f S) (hg : ContDiffOn ℝ k g T)
    (hjet : ∀ j ≤ k, iteratedDerivWithin j f S p = iteratedDerivWithin j g T p) :
    ∀ j ≤ k, iteratedDerivWithin j (fun x => Real.exp (f x)) S p =
      iteratedDerivWithin j (fun x => Real.exp (g x)) T p := by
  intro j
  induction j using Nat.strong_induction_on with
  | h j ih =>
    intro hj
    cases j with
    | zero => exact congrArg Real.exp (hjet 0 (by omega))
    | succ n =>
      have hf1 : ContDiffOn ℝ 1 f S := hf.of_le (by exact_mod_cast (show 1 ≤ k by omega))
      have hg1 : ContDiffOn ℝ 1 g T := hg.of_le (by exact_mod_cast (show 1 ≤ k by omega))
      have heS : EqOn (derivWithin (fun x => Real.exp (f x)) S)
          (fun x => Real.exp (f x)*derivWithin f S x) S := by
        intro x hx
        exact ((hf1.differentiableOn (by norm_num) x hx).hasDerivWithinAt.exp).derivWithin (hS x hx)
      have heT : EqOn (derivWithin (fun x => Real.exp (g x)) T)
          (fun x => Real.exp (g x)*derivWithin g T x) T := by
        intro x hx
        exact ((hg1.differentiableOn (by norm_num) x hx).hasDerivWithinAt.exp).derivWithin (hT x hx)
      have hfn : ContDiffOn ℝ n f S := hf.of_le (by exact_mod_cast (show n ≤ k by omega))
      have hgn : ContDiffOn ℝ n g T := hg.of_le (by exact_mod_cast (show n ≤ k by omega))
      have hfd : ContDiffOn ℝ n (derivWithin f S) S :=
        hf.derivWithin hS (by exact_mod_cast hj)
      have hgd : ContDiffOn ℝ n (derivWithin g T) T :=
        hg.derivWithin hT (by exact_mod_cast hj)
      rw [iteratedDerivWithin_succ',iteratedDerivWithin_succ',
        iteratedDerivWithin_congr heS hpS,iteratedDerivWithin_congr heT hpT]
      change iteratedDerivWithin n ((fun x => Real.exp (f x))*derivWithin f S) S p =
        iteratedDerivWithin n ((fun x => Real.exp (g x))*derivWithin g T) T p
      rw [iteratedDerivWithin_mul hpS hS (hfn.exp p hpS) (hfd p hpS),
        iteratedDerivWithin_mul hpT hT (hgn.exp p hpT) (hgd p hpT)]
      apply sum_congr rfl
      intro i hi
      have hi' : i ≤ n := by have := mem_range.mp hi; omega
      rw [ih i (by omega) (by omega)]
      simp only [← iteratedDerivWithin_succ']
      rw [hjet (n-i+1) (by omega)]

/-- Graph node P:non-collapsing-data-definition#jet-compatibility
(source L.2381–2382, BN-06(iii)): matching log-squared-lapse jets imply
matching physical-lapse jets. The positive square root is the actual
metric lapse Omega; no extra compatibility premise for Omega is needed. -/
theorem nonCollapsingData_physicalLapseJets
    {S T : Set ℝ} {p : ℝ} {k : ℕ} {C O : ℝ → ℝ}
    (hS : UniqueDiffOn ℝ S) (hT : UniqueDiffOn ℝ T)
    (hpS : p ∈ S) (hpT : p ∈ T)
    (hC : ContDiffOn ℝ k C S) (hO : ContDiffOn ℝ k O T)
    (hCp : ∀ x ∈ S, 0 < C x) (hOp : ∀ x ∈ T, 0 < O x)
    (hlog : ∀ j ≤ k,
      iteratedDerivWithin j (fun x => Real.log (C x)) S p =
        iteratedDerivWithin j (fun x => Real.log (O x)) T p) :
    ∀ j ≤ k, iteratedDerivWithin j (fun x => Real.sqrt (C x)) S p =
      iteratedDerivWithin j (fun x => Real.sqrt (O x)) T p := by
  have hf : ContDiffOn ℝ k (fun x => (1/2:ℝ)*Real.log (C x)) S :=
    contDiffOn_const.mul (hC.log (fun x hx => (hCp x hx).ne'))
  have hg : ContDiffOn ℝ k (fun x => (1/2:ℝ)*Real.log (O x)) T :=
    contDiffOn_const.mul (hO.log (fun x hx => (hOp x hx).ne'))
  have hj := nonCollapsingData_expJets hS hT hpS hpT hf hg (by
    intro j hj
    rw [iteratedDerivWithin_const_mul_field,iteratedDerivWithin_const_mul_field,hlog j hj])
  have heC : EqOn (fun x => Real.sqrt (C x))
      (fun x => Real.exp ((1/2:ℝ)*Real.log (C x))) S := by
    intro x hx
    dsimp only
    rw [show (1/2:ℝ)*Real.log (C x) = Real.log (C x)/2 by ring,
      Real.exp_half,Real.exp_log (hCp x hx)]
  have heO : EqOn (fun x => Real.sqrt (O x))
      (fun x => Real.exp ((1/2:ℝ)*Real.log (O x))) T := by
    intro x hx
    dsimp only
    rw [show (1/2:ℝ)*Real.log (O x) = Real.log (O x)/2 by ring,
      Real.exp_half,Real.exp_log (hOp x hx)]
  intro j hjk
  rw [iteratedDerivWithin_congr heC hpS,iteratedDerivWithin_congr heO hpT]
  exact hj j hjk

/-- Graph node P:non-collapsing-data-definition#jet-compatibility
(BN-06, source outgoing coordinate): translating the vertex to zero
preserves every actual one-sided outgoing derivative. -/
theorem nonCollapsingData_translateConeJets (t δ : ℝ) (f : ℝ → ℝ) (j : ℕ) :
    iteratedDerivWithin j (fun h => f (t+h)) (Icc 0 δ) 0 =
      iteratedDerivWithin j f (Icc t (t+δ)) t := by
  have he : t +ᵥ Icc (0:ℝ) δ = Icc t (t+δ) := by
    ext x
    constructor
    · rintro ⟨y,hy,rfl⟩
      change t ≤ t+y ∧ t+y ≤ t+δ
      exact ⟨by linarith [hy.1],by linarith [hy.2]⟩
    · intro hx
      refine ⟨x-t,⟨by linarith [hx.1],by linarith [hx.2]⟩,?_⟩
      change t+(x-t)=x
      ring
  simpa only [he,add_zero] using
    congrFun (iteratedDerivWithin_comp_const_add (n := j) (f := f) (s := Icc 0 δ) t) 0

end CriticalCollapse.NonColl
