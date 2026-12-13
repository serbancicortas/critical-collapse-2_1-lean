module

public import CriticalCollapse.Proofs.Upg277.GaugeLiftWords
public import CriticalCollapse.Proofs.Upg277.BottomSupBound

@[expose] public section
namespace CriticalCollapse.Upg277
open Set Loc4b ZClass
open _root_.CriticalCollapse.Inv
open scoped ENNReal

/-- Graph node C3-UPG(iv), line-coefficient bookkeeping
: all products of the source line coefficients
have absolute value at most one for |s|<=1. -/
theorem c3Upg_lift_coefficient_le {s : ℝ} (hs : |s| ≤ 1) (w : List Bool) :
    |(w.map (fun b => if b then s else 1)).prod| ≤ 1 := by
  induction w with
  | nil => norm_num
  | cons b w ih =>
    simp only [List.map_cons,List.prod_cons,abs_mul]
    have hb : |if b then s else (1:ℝ)| ≤ 1 := by cases b <;> simp_all
    simpa only [one_mul] using mul_le_mul hb ih (abs_nonneg _) (by norm_num : (0:ℝ) ≤ 1)

/-- Graph node C3-UPG(iv), numerical chart lift Holder estimate
(619–622): the one-dimensional top Holder cap
controls the full lifted tensor increment, with coefficient 2^(n+beta).
The cap is linear in the chart's fourth tracked size at n=4. -/
theorem c3Upg_lift_tensor_holder_le {n : ℕ} {S : Set (ℝ × ℝ)} {I : Set ℝ}
    {G : ℝ → ℝ} {s H β : ℝ}
    (hS : UniqueDiffOn ℝ S) (hI : UniqueDiffOn ℝ I) (hs : |s| ≤ 1)
    (hH : 0 ≤ H) (hβ : 0 ≤ β)
    (hm : ∀ q ∈ S, q.2+s*q.1 ∈ I) (hG : ContDiffOn ℝ n G I)
    (hHol : holderSemi1 β I (iteratedDerivWithin n G I) ≤ ENNReal.ofReal H)
    {x y : ℝ × ℝ} (hx : x ∈ S) (hy : y ∈ S) :
    ‖iteratedFDerivWithin ℝ n (fun q : ℝ × ℝ => G (q.2+s*q.1)) S x-
      iteratedFDerivWithin ℝ n (fun q : ℝ × ℝ => G (q.2+s*q.1)) S y‖ ≤
        (2:ℝ)^n*(H*2^β)*zDist x y^β := by
  have hf : ContDiffOn ℝ n (fun q : ℝ × ℝ => G (q.2+s*q.1)) S := hG.comp (by fun_prop) hm
  apply (c3Upg_multilinear_norm_le _
    (mul_nonneg (mul_nonneg hH (by positivity : (0:ℝ) ≤ 2^β))
      (Real.rpow_nonneg (zDist_nonneg _ _) _)) ?_).trans_eq (by ring)
  intro d
  let w := List.ofFn (fun i => decide (d i=0))
  have hw : w.length=n := List.length_ofFn
  have he (p : ℝ × ℝ) (hp : p ∈ S) :
      iteratedFDerivWithin ℝ n (fun q : ℝ × ℝ => G (q.2+s*q.1)) S p (fun i => coordDir (d i)) =
        (w.map (fun b => if b then s else 1)).prod*iteratedDerivWithin n G I (p.2+s*p.1) := by
    have hh := Cxt273.fieldPartial_eq_foldr hS hf d hp
    change fieldPartial n S (fun q => G (q.2+s*q.1)) p d = _ at hh
    change _ = w.foldr (fun b f => pd S b f) (fun q => G (q.2+s*q.1)) p at hh
    exact hh.trans (by simpa only [hw] using c3Upg_lift_word hS hI hm w (by simpa only [hw] using hG) hp)
  simp only [sub_apply]
  rw [he x hx,he y hy,← mul_sub,abs_mul]
  have hpair := holder1_pairs_of_le hH hHol _ (hm x hx) _ (hm y hy)
  have hdist := GC3.abs_line_sub_le hs x y
  calc
    _ ≤ 1*(H*(2*zDist x y)^β) := mul_le_mul (c3Upg_lift_coefficient_le hs w)
      (hpair.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (abs_nonneg _) hdist hβ) hH))
      (abs_nonneg _) (by norm_num)
    _ = _ := by rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) (zDist_nonneg _ _)]; ring

end CriticalCollapse.Upg277
