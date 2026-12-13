module

public import CriticalCollapse.Proofs.Cxt273.ConeLapseHolder
public import CriticalCollapse.Proofs.CextO2.ConeHolder

@[expose] public section
namespace CriticalCollapse.Upg277
open Set Cxt273 CextO2 GtChain176 ZClass
open scoped ENNReal

/-- Graph node C3-UPG(iv), tame cone constraint (619–622): the third log-lapse Holder cap is affine in the scalar
third sup T and Holder cap H. All other coefficients use only the
first two scalar jets and the interval size. -/
theorem third_lapse_holder_bound {a b β K T H ell : ℝ} {f w : ℝ → ℝ}
    (hab : a < b) (hβ : 0 ≤ β) (hβ1 : β ≤ 1) (hell : 1 ≤ ell)
    (hlen : b-a ≤ ell) (hcoord : ∀ x ∈ Icc a b, |x| ≤ ell)
    (hK : 0 ≤ K) (hT : 0 ≤ T) (_hH : 0 ≤ H)
    (hf : ContDiffOn ℝ 3 f (Icc a b))
    (hlow : ∀ x ∈ Icc a b, |derivWithin f (Icc a b) x| ≤ K ∧
      |iteratedDerivWithin 2 f (Icc a b) x| ≤ K)
    (htop : ∀ x ∈ Icc a b, |iteratedDerivWithin 3 f (Icc a b) x| ≤ T)
    (hholder : ∀ x ∈ Icc a b, ∀ y ∈ Icc a b,
      |iteratedDerivWithin 3 f (Icc a b) x-iteratedDerivWithin 3 f (Icc a b) y| ≤ H*|x-y|^β)
    (hfirst : ∀ x ∈ Icc a b, derivWithin w (Icc a b) x = x*(derivWithin f (Icc a b) x)^2) :
    holderSemi1 β (Icc a b) (iteratedDerivWithin 3 w (Icc a b)) ≤
      ENNReal.ofReal (
        4*(K*(ell*T)+(ell*K)*K)+
        2*(ell*(K*(ell*T)+(ell*T)*K)+ell*(K*K))+
        2*((ell*K)*H+(ell*(ell*K)+ell*K)*T)) := by
  let I := Icc a b
  let p := derivWithin f I
  let q := iteratedDerivWithin 2 f I
  let s := iteratedDerivWithin 3 f I
  have hd (j : ℕ) (hj : j < 3) (x : ℝ) (hx : x ∈ I) :
      HasDerivWithinAt (iteratedDerivWithin j f I) (iteratedDerivWithin (j+1) f I x) I x := by
    rw [iteratedDerivWithin_succ]
    exact (hf.differentiableOn_iteratedDerivWithin (by exact_mod_cast hj) (uniqueDiffOn_Icc hab) x hx).hasDerivWithinAt
  have dp : ∀ x ∈ I, HasDerivWithinAt p (q x) I x := by
    intro x hx
    simpa only [iteratedDerivWithin_one] using hd 1 (by norm_num) x hx
  have dq : ∀ x ∈ I, HasDerivWithinAt q (s x) I x := hd 2 (by norm_num)
  have lip {g g' : ℝ → ℝ} {B : ℝ}
      (hd : ∀ x ∈ I, HasDerivWithinAt g (g' x) I x)
      (hb : ∀ x ∈ I, |g' x| ≤ B) :
      ∀ x ∈ I, ∀ y ∈ I, |g x-g y| ≤ B*|x-y| := by
    intro x hx y hy
    have hh := (convex_Icc a b).norm_image_sub_le_of_norm_hasDerivWithin_le hd
      (fun z hz => by simpa only [Real.norm_eq_abs] using hb z hz) hy hx
    simpa only [Real.norm_eq_abs] using hh
  have hp := c3Hol_edge_lower (f := p) (α := 1) hell hlen hK hβ hβ1 le_rfl
    (by simpa only [Real.rpow_one] using lip dp (fun x hx => (hlow x hx).2))
  have hq := c3Hol_edge_lower (f := q) (α := 1) hell hlen hT hβ hβ1 le_rfl
    (by simpa only [Real.rpow_one] using lip dq htop)
  have hxid : ∀ x ∈ I, ∀ y ∈ I, |x-y| ≤ ell*|x-y|^β := by
    have hh := c3Hol_edge_lower (f := id) hell hlen (by norm_num : (0:ℝ) ≤ 1) hβ hβ1 le_rfl
      (fun x _ y _ => by simp)
    simpa only [I,id_eq,one_mul,mul_one] using hh
  apply CextO2.holderSemi1_le_of_pair_bound
  intro x hx y hy _
  have hpq := holder_product_pair (f := p) (g := q) (hlow x hx).1 (hlow y hy).2 (hp x hx y hy) (hq x hx y hy) hK hK
  have hqq := holder_product_pair (f := q) (g := q) (hlow x hx).2 (hlow y hy).2 (hq x hx y hy) (hq x hx y hy) hK hK
  have hqqval : |q y*q y| ≤ K*K := by rw [abs_mul]; exact mul_le_mul (hlow y hy).2 (hlow y hy).2 (abs_nonneg _) hK
  have hxqq := holder_product_pair (f := id) (g := fun z => q z*q z) (x := x) (y := y) (hcoord x hx) hqqval (hxid x hx y hy) hqq (by linarith) (mul_nonneg hK hK)
  have hxP := holder_product_pair (f := id) (g := p) (x := x) (y := y) (hcoord x hx) (hlow y hy).1 (hxid x hx y hy) (hp x hx y hy) (by linarith) hK
  have hxPval : |x*p x| ≤ ell*K := by rw [abs_mul]; exact mul_le_mul (hcoord x hx) (hlow x hx).1 (abs_nonneg _) (by linarith)
  have hxPs := holder_product_pair (f := fun z => z*p z) (g := s) (x := x) (y := y) hxPval (htop y hy) hxP (hholder x hx y hy) (by positivity) hT
  rw [third_lapse_formula hab hf hfirst x hx,third_lapse_formula hab hf hfirst y hy]
  have he :
      (4*p x*q x+2*x*(q x)^2+2*x*p x*s x)-(4*p y*q y+2*y*(q y)^2+2*y*p y*s y) =
      4*(p x*q x-p y*q y)+2*(x*(q x*q x)-y*(q y*q y))+2*((x*p x)*s x-(y*p y)*s y) := by ring
  change |(4*p x*q x+2*x*(q x)^2+2*x*p x*s x)-(4*p y*q y+2*y*(q y)^2+2*y*p y*s y)| ≤ _
  rw [he]
  have hb := (abs_add_le (4*(p x*q x-p y*q y)+2*(x*(q x*q x)-y*(q y*q y)))
    (2*((x*p x)*s x-(y*p y)*s y))).trans
    (add_le_add (abs_add_le (4*(p x*q x-p y*q y)) (2*(x*(q x*q x)-y*(q y*q y)))) le_rfl)
  simp only [abs_mul,show |(4:ℝ)|=4 by norm_num,show |(2:ℝ)|=2 by norm_num] at hb
  simp only [id_eq] at hxqq
  nlinarith

end CriticalCollapse.Upg277
