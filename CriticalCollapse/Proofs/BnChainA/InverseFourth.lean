module

public import CriticalCollapse.Proofs.P66ExtB.InverseJacobian

@[expose] public section
namespace CriticalCollapse.BnChainA
open Set

/-- Graph node BNC-02(iv), fourth inverse-coordinate derivative
(TeX L.2686): differentiating the actual
first inverse-coordinate equation gives its fourth derivative using
only three background log-gamma derivatives, including endpoints. -/
theorem bnc02_inverse_fourth_derivative {S T : Set ℝ}
    (hS : UniqueDiffOn ℝ S) (hT : UniqueDiffOn ℝ T)
    {V l : ℝ → ℝ} {s shift : ℝ}
    (hV : ContDiffOn ℝ 4 V S) (hl : ContDiffOn ℝ 3 l T)
    (hmap : MapsTo V S T)
    (hFirst : ∀ w ∈ S, derivWithin V S w = Real.exp (shift+s*l (V w))) :
    ∀ w ∈ S, iteratedDerivWithin 4 V S w =
      s*(derivWithin V S w)^4*
        (6*s^2*(derivWithin l T (V w))^3+
          7*s*derivWithin l T (V w)*iteratedDerivWithin 2 l T (V w)+
            iteratedDerivWithin 3 l T (V w)) := by
  have hIds := P66ExtB.inverseJacobian_secondThird hS hT
    (hV.of_le (by norm_num)) (hl.of_le (by norm_num)) hmap hFirst
  have hJ : ContDiffOn ℝ 3 (derivWithin V S) S := hV.derivWithin hS (by norm_num)
  have hL : ContDiffOn ℝ 2 (derivWithin l T) T := hl.derivWithin hT (by norm_num)
  have hL2 : ContDiffOn ℝ 1 (iteratedDerivWithin 2 l T) T := by
    rw [show (2:ℕ)=1+1 from rfl,iteratedDerivWithin_succ,iteratedDerivWithin_one]
    exact hL.derivWithin hT (by norm_num)
  intro w hw
  have hdV := (hV.differentiableOn (by norm_num) w hw).hasDerivWithinAt
  have hdJ : HasDerivWithinAt (derivWithin V S) (iteratedDerivWithin 2 V S w) S w := by
    simpa only [iteratedDerivWithin_succ,iteratedDerivWithin_zero] using
      (hJ.differentiableOn (by norm_num) w hw).hasDerivWithinAt
  have hdL : HasDerivWithinAt (derivWithin l T)
      (iteratedDerivWithin 2 l T (V w)) T (V w) := by
    simpa only [iteratedDerivWithin_succ,iteratedDerivWithin_zero] using
      (hL.differentiableOn (by norm_num) (V w) (hmap hw)).hasDerivWithinAt
  have hdL2 : HasDerivWithinAt (iteratedDerivWithin 2 l T)
      (iteratedDerivWithin 3 l T (V w)) T (V w) := by
    simpa only [iteratedDerivWithin_succ] using
      (hL2.differentiableOn (by norm_num) (V w) (hmap hw)).hasDerivWithinAt
  have hd := (((hdJ.pow 3).const_mul s).mul
    ((((hdL.comp w hdV hmap).pow 2).const_mul (2*s)).add (hdL2.comp w hdV hmap)))
  have hder := (hV.differentiableOn_iteratedDerivWithin (m := 3) (by norm_num) hS w hw).hasDerivWithinAt
  have he : derivWithin (iteratedDerivWithin 3 V S) S w = iteratedDerivWithin 4 V S w := by
    exact (congrFun (iteratedDerivWithin_succ (n := 3) (f := V) (s := S)) w).symm
  rw [he] at hder
  have hform : HasDerivWithinAt
      (fun z => s*(derivWithin V S z)^3*
        (2*s*(derivWithin l T (V z))^2+iteratedDerivWithin 2 l T (V z)))
      (iteratedDerivWithin 4 V S w) S w :=
    hder.congr_of_mem (fun z hz => (hIds z hz).2.symm) hw
  have heq := (hform.derivWithin (hS w hw)).symm.trans (hd.derivWithin (hS w hw))
  rw [(hIds w hw).1] at heq
  simp only [Pi.pow_apply,Pi.add_apply,Function.comp_apply] at heq
  exact heq.trans (by ring)

/-- Graph node BNC-02(iv), quantitative fourth inverse derivative
: fixed bounds for the inverse first
Jacobian and the three background log-gamma derivatives supply a
fixed fourth-derivative bound, independent of the particular chart. -/
theorem bnc02_inverse_fourth_bound {S T : Set ℝ}
    (hS : UniqueDiffOn ℝ S) (hT : UniqueDiffOn ℝ T)
    {V l : ℝ → ℝ} {s shift K B : ℝ}
    (hV : ContDiffOn ℝ 4 V S) (hl : ContDiffOn ℝ 3 l T) (hmap : MapsTo V S T)
    (hFirst : ∀ w ∈ S, derivWithin V S w = Real.exp (shift+s*l (V w)))
    (hs : |s| ≤ 1) (hB : 0 ≤ B)
    (hJ : ∀ w ∈ S, |derivWithin V S w| ≤ K)
    (hL : ∀ j : ℕ, 1 ≤ j → j ≤ 3 → ∀ v ∈ T, |iteratedDerivWithin j l T v| ≤ B) :
    ∀ w ∈ S, |iteratedDerivWithin 4 V S w| ≤ K^4*(6*B^3+7*B^2+B) := by
  intro w hw
  rw [bnc02_inverse_fourth_derivative hS hT hV hl hmap hFirst w hw,abs_mul,abs_mul,abs_pow]
  have h1 := hL 1 (by omega) (by omega) (V w) (hmap hw)
  have h2 := hL 2 (by omega) (by omega) (V w) (hmap hw)
  have h3 := hL 3 (by omega) (by omega) (V w) (hmap hw)
  simp only [iteratedDerivWithin_one] at h1
  have hsum : |6*s^2*(derivWithin l T (V w))^3+
      7*s*derivWithin l T (V w)*iteratedDerivWithin 2 l T (V w)+
      iteratedDerivWithin 3 l T (V w)| ≤ 6*B^3+7*B^2+B := by
    calc
      _ ≤ |6*s^2*(derivWithin l T (V w))^3|+
          |7*s*derivWithin l T (V w)*iteratedDerivWithin 2 l T (V w)|+
          |iteratedDerivWithin 3 l T (V w)| :=
        (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
      _ ≤ 6*(1:ℝ)^2*B^3+7*1*B*B+B := by
        simp only [abs_mul,abs_pow,show |(6:ℝ)|=6 by norm_num,show |(7:ℝ)|=7 by norm_num]
        gcongr
      _ = _ := by ring
  calc
    _ ≤ 1*K^4*(6*B^3+7*B^2+B) := by gcongr; exact hJ w hw
    _ = _ := by ring

end CriticalCollapse.BnChainA
