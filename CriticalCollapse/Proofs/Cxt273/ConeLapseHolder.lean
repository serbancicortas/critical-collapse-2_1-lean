module

public import CriticalCollapse.Proofs.Cext206.HolderOne
public import CriticalCollapse.Proofs.GtChain176.Edges

@[expose] public section
namespace CriticalCollapse.Cxt273
open Set DoubleNull YClass ZClass Cext206
open scoped ENNReal

/-- Graph node C3-UPG#far-rectangle, tangential lapse identity
(T0): differentiating w'=v(f')^2 twice gives the
third lapse jet, with all derivatives within the closed cone edge. -/
theorem third_lapse_formula {a b : ℝ} {f w : ℝ → ℝ}
    (hab : a < b) (hf : ContDiffOn ℝ 3 f (Icc a b))
    (hfirst : ∀ x ∈ Icc a b, derivWithin w (Icc a b) x = x*(derivWithin f (Icc a b) x)^2) :
    ∀ x ∈ Icc a b, iteratedDerivWithin 3 w (Icc a b) x =
      4*derivWithin f (Icc a b) x*iteratedDerivWithin 2 f (Icc a b) x +
      2*x*(iteratedDerivWithin 2 f (Icc a b) x)^2 +
      2*x*derivWithin f (Icc a b) x*iteratedDerivWithin 3 f (Icc a b) x := by
  let I := Icc a b
  let p := derivWithin f I
  let q := iteratedDerivWithin 2 f I
  let s := iteratedDerivWithin 3 f I
  have hd (j : ℕ) (hj : j < 3) (x : ℝ) (hx : x ∈ I) :
      HasDerivWithinAt (iteratedDerivWithin j f I) (iteratedDerivWithin (j+1) f I x) I x := by
    rw [iteratedDerivWithin_succ]
    exact (hf.differentiableOn_iteratedDerivWithin (by exact_mod_cast hj) (uniqueDiffOn_Icc hab) x hx).hasDerivWithinAt
  have dp (x : ℝ) (hx : x ∈ I) : HasDerivWithinAt p (q x) I x := by
    simpa only [iteratedDerivWithin_one] using hd 1 (by norm_num) x hx
  have dq (x : ℝ) (hx : x ∈ I) : HasDerivWithinAt q (s x) I x := hd 2 (by norm_num) x hx
  have he2 : EqOn (iteratedDerivWithin 2 w I) (fun x => (p x)^2+2*x*p x*q x) I := by
    intro x hx
    rw [iteratedDerivWithin_succ,iteratedDerivWithin_one,
      derivWithin_congr hfirst (hfirst x hx)]
    have hh := (hasDerivWithinAt_id x I).mul ((dp x hx).pow 2)
    change HasDerivWithinAt (fun x => x*(p x)^2) _ I x at hh
    rw [hh.derivWithin (uniqueDiffOn_Icc hab x hx)]
    simp only [Nat.cast_ofNat,Nat.reduceSub,pow_one,Pi.pow_apply,id_eq]
    ring
  intro x hx
  rw [iteratedDerivWithin_succ,derivWithin_congr he2 (he2 hx)]
  have hh := ((dp x hx).pow 2).add
    ((((hasDerivWithinAt_id x I).const_mul 2).mul (dp x hx)).mul (dq x hx))
  change HasDerivWithinAt (fun x => (p x)^2+2*x*p x*q x) _ I x at hh
  rw [hh.derivWithin (uniqueDiffOn_Icc hab x hx)]
  change _ = 4*p x*q x+2*x*(q x)^2+2*x*p x*s x
  simp only [Nat.cast_ofNat,Nat.reduceSub,pow_one,Pi.mul_apply,id_eq]
  ring

/-- Graph node C3-UPG#far-rectangle, exponent restriction
: an alpha Holder cone jet is beta Holder on the
finite edge whenever 0≤beta≤alpha≤1. -/
theorem holder1_lower_finite {a b α β : ℝ} {f : ℝ → ℝ}
    (hβ : 0 ≤ β) (hβα : β ≤ α) (hα : α ≤ 1)
    (hf : holderSemi1 α (Icc a b) f < ⊤) : holderSemi1 β (Icc a b) f < ⊤ := by
  let ell := max 1 (b-a)
  have hh := GtChain176.c3Hol_edge_lower (le_max_left _ _ : 1 ≤ ell)
    (le_max_right _ _ : b-a ≤ ell) ENNReal.toReal_nonneg hβ hβα hα
    (fun x hx y hy => abs_sub_le_holderSemi1 hf.ne hx hy)
  exact (CextO2.holderSemi1_le_of_pair_bound (fun x hx y hy _ => hh x hx y hy)).trans_lt ENNReal.ofReal_lt_top

/-- Graph node C3-UPG#far-rectangle, cone lapse Holder jet
(T0): the tangential lapse third derivative has
finite beta Holder seminorm whenever the scalar third jet does.
Lower jets enter only through their compact-interval C1 regularity. -/
theorem third_lapse_holder {a b β : ℝ} {f w : ℝ → ℝ}
    (hab : a < b) (hβ : β ≤ 1) (hf : ContDiffOn ℝ 3 f (Icc a b))
    (hF : holderSemi1 β (Icc a b) (iteratedDerivWithin 3 f (Icc a b)) < ⊤)
    (hfirst : ∀ x ∈ Icc a b, derivWithin w (Icc a b) x = x*(derivWithin f (Icc a b) x)^2) :
    holderSemi1 β (Icc a b) (iteratedDerivWithin 3 w (Icc a b)) < ⊤ := by
  let I := Icc a b
  let p := derivWithin f I
  let q := iteratedDerivWithin 2 f I
  let s := iteratedDerivWithin 3 f I
  have hp : ContDiffOn ℝ 1 p I := (hf.derivWithin (m := 2) (uniqueDiffOn_Icc hab) (by norm_num)).of_le (by norm_num)
  have hq : ContDiffOn ℝ 1 q I :=
    ((contDiffOn_nat_succ_iff_contDiffOn_one_iteratedDerivWithin (n := 2) (uniqueDiffOn_Icc hab)).mp hf).2
  have hs : ContinuousOn s I := hf.continuousOn_iteratedDerivWithin (by norm_num) (uniqueDiffOn_Icc hab)
  have hA : ContDiffOn ℝ 1 (fun x => 4*p x*q x+2*x*(q x)^2) I :=
    ((contDiffOn_const.mul hp).mul hq).add ((contDiffOn_const.mul contDiffOn_id).mul (hq.pow 2))
  have hB : ContDiffOn ℝ 1 (fun x => 2*x*p x) I := (contDiffOn_const.mul contDiffOn_id).mul hp
  have hprod := ctxGc_holder_mul_finite isCompact_Icc hB.continuousOn hs
    (ctxGc_c1_holder_finite hab hβ hB) hF
  have hsum := ctxGc_holder_add_finite (ctxGc_c1_holder_finite hab hβ hA) hprod
  have heq := third_lapse_formula hab hf hfirst
  have he : holderSemi1 β I (iteratedDerivWithin 3 w I) =
      holderSemi1 β I (fun x => (4*p x*q x+2*x*(q x)^2)+(2*x*p x)*s x) := by
    unfold holderSemi1
    refine iSup_congr fun x => iSup_congr fun hx => iSup_congr fun y => iSup_congr fun hy => ?_
    rw [heq x hx,heq y hy]
  rw [he]
  exact hsum

end CriticalCollapse.Cxt273
