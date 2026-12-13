module

public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import CriticalCollapse.Proofs.P66ExtA.Jacobian
public import CriticalCollapse.Proofs.P66ExtA.Taylor

@[expose] public section
namespace CriticalCollapse.P66ExtA
open Set

/-- Graph node P66-JAC (P66-CLOSE §2.2 Steps 3–4): differentiate the
first inverse-coordinate equation twice within the original domains.
Here shift+s*l is -s log G, with l=log gamma and s=epsilon(2-epsilon).
Neither higher inverse-derivative identity is assumed. -/
theorem inverseJacobian_secondThird {S T : Set ℝ}
    (hS : UniqueDiffOn ℝ S) (hT : UniqueDiffOn ℝ T)
    {V l : ℝ → ℝ} {s shift : ℝ}
    (hV : ContDiffOn ℝ 3 V S) (hl : ContDiffOn ℝ 2 l T)
    (hmap : MapsTo V S T)
    (hFirst : ∀ w ∈ S, derivWithin V S w = Real.exp (shift+s*l (V w))) :
    ∀ w ∈ S,
      iteratedDerivWithin 2 V S w =
        s*(derivWithin V S w)^2*derivWithin l T (V w) ∧
      iteratedDerivWithin 3 V S w =
        s*(derivWithin V S w)^3*
          (2*s*(derivWithin l T (V w))^2+iteratedDerivWithin 2 l T (V w)) := by
  have hV1 : ContDiffOn ℝ 2 (derivWithin V S) S := hV.derivWithin hS (by norm_num)
  have hdV (w : ℝ) (hw : w ∈ S) :=
    (hV.differentiableOn (by norm_num) w hw).hasDerivWithinAt
  have hdl (v : ℝ) (hv : v ∈ T) :=
    (hl.differentiableOn (by norm_num) v hv).hasDerivWithinAt
  have hSecond (w : ℝ) (hw : w ∈ S) :
      iteratedDerivWithin 2 V S w = s*(derivWithin V S w)^2*derivWithin l T (V w) := by
    have hd := ((((hdl (V w) (hmap hw)).comp w (hdV w hw) hmap).const_mul s).const_add shift).exp
    have heq : HasDerivWithinAt (fun z => Real.exp (shift+s*l (V z)))
        (iteratedDerivWithin 2 V S w) S w := by
      have hd₂ := (hV1.differentiableOn (by norm_num) w hw).hasDerivWithinAt
      rw [show iteratedDerivWithin 2 V S = derivWithin (derivWithin V S) S by
        rw [show 2=1+1 from rfl, iteratedDerivWithin_succ, iteratedDerivWithin_one]]
      exact hd₂.congr_of_mem (fun z hz => (hFirst z hz).symm) hw
    have he := (heq.derivWithin (hS w hw)).symm.trans (hd.derivWithin (hS w hw))
    simp only [Function.comp_apply] at he
    rw [← hFirst w hw] at he
    exact he.trans (by ring)
  intro w hw
  refine ⟨hSecond w hw,?_⟩
  have hdl₁ : HasDerivWithinAt (derivWithin l T)
      (iteratedDerivWithin 2 l T (V w)) T (V w) := by
    have h := ((hl.derivWithin hT (m := 1) (by norm_num)).differentiableOn (by norm_num) (V w) (hmap hw)).hasDerivWithinAt
    simpa only [iteratedDerivWithin_succ, iteratedDerivWithin_zero] using h
  have hdV₁ : HasDerivWithinAt (derivWithin V S) (iteratedDerivWithin 2 V S w) S w := by
    have h := (hV1.differentiableOn (by norm_num) w hw).hasDerivWithinAt
    simpa only [iteratedDerivWithin_succ, iteratedDerivWithin_zero] using h
  have hd := (((hdV₁.pow 2).const_mul s).mul (hdl₁.comp w (hdV w hw) hmap))
  have heq : HasDerivWithinAt
      (fun z => s*(derivWithin V S z)^2*derivWithin l T (V z))
      (iteratedDerivWithin 3 V S w) S w := by
    have hd₃ := (hV.differentiableOn_iteratedDerivWithin (m := 2) (by norm_num) hS w hw).hasDerivWithinAt
    have he : derivWithin (iteratedDerivWithin 2 V S) S w = iteratedDerivWithin 3 V S w := by
      exact (congrFun (iteratedDerivWithin_succ (n := 2) (f := V) (s := S)) w).symm
    rw [he] at hd₃
    exact hd₃.congr_of_mem (fun z hz => (hSecond z hz).symm) hw
  have he := (heq.derivWithin (hS w hw)).symm.trans (hd.derivWithin (hS w hw))
  rw [hSecond w hw] at he
  simp only [Pi.pow_apply, Function.comp_apply] at he
  exact he.trans (by ring)

/-- Graph node P66-JAC (P66-CLOSE §2.2 J2/J3): the two sharp inverse
Jacobian estimates from the first coordinate equation and background
log-gamma rows. This proves the identities and estimates together, with
the improved coefficient 22 in J3. -/
theorem inverseJacobian_secondThird_bounds {S T : Set ℝ}
    (hS : UniqueDiffOn ℝ S) (hT : UniqueDiffOn ℝ T)
    {V l : ℝ → ℝ} {ε shift A κ t : ℝ}
    (hV : ContDiffOn ℝ 3 V S) (hl : ContDiffOn ℝ 2 l T) (hmap : MapsTo V S T)
    (hε : 0 ≤ ε) (hε1 : ε ≤ 1) (hA : 0 ≤ A) (hκ : 0 ≤ κ) (ht : 0 ≤ t)
    (hFirst : ∀ w ∈ S, derivWithin V S w = Real.exp (shift+ε*(2-ε)*l (V w)))
    (hJ : ∀ w ∈ S, |derivWithin V S w| ≤ κ)
    (hl₁ : ∀ v ∈ T, |derivWithin l T v| ≤ 2*A^2*t)
    (hl₂ : ∀ v ∈ T, |iteratedDerivWithin 2 l T v| ≤ 3*A^4*t^2) :
    ∀ w ∈ S,
      |iteratedDerivWithin 2 V S w| ≤ 4*ε*κ^2*A^2*t ∧
      |iteratedDerivWithin 3 V S w| ≤ 22*ε*κ^3*A^4*t^2 := by
  have hIds := inverseJacobian_secondThird hS hT hV hl hmap hFirst
  intro w hw
  have hs : 0 ≤ ε*(2-ε) := mul_nonneg hε (by linarith)
  have hs2 : ε*(2-ε) ≤ 2*ε := by nlinarith [sq_nonneg ε]
  rw [(hIds w hw).1, (hIds w hw).2]
  refine ⟨?_,jacobianThird_bound hε hε1 hκ hA ht (hJ w hw) (hl₁ _ (hmap hw)) (hl₂ _ (hmap hw))⟩
  simp only [abs_mul, abs_pow, abs_of_nonneg hs]
  calc
    _ ≤ (2*ε)*κ^2*(2*A^2*t) := by gcongr; exact hJ w hw; exact hl₁ _ (hmap hw)
    _ = _ := by ring

end CriticalCollapse.P66ExtA
