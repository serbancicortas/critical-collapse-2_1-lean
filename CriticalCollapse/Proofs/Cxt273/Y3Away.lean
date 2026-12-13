module

public import CriticalCollapse.Proofs.CextO2.ConeData
public import CriticalCollapse.Proofs.CextO2.AwayHolder
public import CriticalCollapse.Proofs.MiscSmall.WeightedGlue

@[expose] public section
namespace CriticalCollapse.Cxt273
open Set DoubleNull YClass ZClass
open scoped ENNReal

/-- Graph node C3-UPG#far-rectangle, outgoing datum away from its
vertex (568,596): a Y3 datum has ordinary alpha Holder
third derivative on every positive-radius closed subinterval. -/
theorem y3_third_pairs_away {α R s t : ℝ} {f : ℝ → ℝ}
    (hα : 0 ≤ α ∧ α ≤ 1) (hs : 0 < s) (_hst : s ≤ t) (htR : t ≤ R)
    (hf : MemY3 α R f) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ Icc s t, ∀ y ∈ Icc s t,
      |iteratedDerivWithin 3 f (Icc 0 R) x-iteratedDerivWithin 3 f (Icc 0 R) y| ≤ C*|x-y|^α := by
  let F := iteratedDerivWithin 3 f (Icc 0 R)
  let B := supNorm R F
  let W := y3Semi α R f
  let S : Set (ℝ × ℝ) := Icc s t ×ˢ ({0} : Set ℝ)
  let C := s^(-(1/2:ℝ))*W+4*s^(-α)*B
  have hB : 0 ≤ B := supNorm_nonneg
  have hW : 0 ≤ W := wSemi_nonneg
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hdist (p q : ℝ × ℝ) (hp : p ∈ S) (hq : q ∈ S) : zDist p q = |p.1-q.1| := by
    have hp2 : p.2=0 := hp.2
    have hq2 : q.2=0 := hq.2
    simp only [zDist,hp2,hq2,sub_self,zero_pow (by norm_num : (2:ℕ) ≠ 0),add_zero,Real.sqrt_sq_eq_abs]
  have hpair := CextO2.awayHolder_pair_bound hs hα.1 hα.2 hB hW
    (show ∀ p ∈ S, s ≤ p.1 from fun _ hp => hp.1.1)
    (show ∀ p ∈ S, |F p.1| ≤ B from fun _ hp => abs_le_supNorm hf.1 le_rfl ⟨hs.le.trans hp.1.1,hp.1.2.trans htR⟩)
    (show ∀ p ∈ S, ∀ q ∈ S, 0 < zDist p q → zDist p q ≤ p.1/2 →
      p.1^(1/2:ℝ)*|F p.1-F q.1| ≤ W*zDist p q^α from by
        intro p hp q hq hpos hsmall
        rw [hdist p q hp hq] at hpos hsmall ⊢
        exact le_wSemi hf.2 (hs.trans_le hp.1.1) (hp.1.2.trans htR)
          (hs.le.trans hq.1.1) (hq.1.2.trans htR) hpos hsmall)
  refine ⟨C,hC,?_⟩
  intro x hx y hy
  have hh := hpair (x,0) ⟨hx,rfl⟩ (y,0) ⟨hy,rfl⟩
  rw [hdist (x,0) (y,0) ⟨hx,rfl⟩ ⟨hy,rfl⟩] at hh
  exact hh

/-- Graph node C3-UPG#far-rectangle, model cone calculus
(GT-06): every within-edge derivative of d(v/2)
through its classical order is the corresponding scaled within-datum jet. -/
theorem half_derivative_eq {k n : ℕ} {R a b : ℝ} {f : ℝ → ℝ}
    (hR : 0 < R) (hab : a < b) (ha : 0 ≤ a) (hbR : b ≤ 2*R)
    (hf : ContDiffOn ℝ k f (Icc 0 R)) (hn : n ≤ k) :
    ∀ x ∈ Icc a b, iteratedDerivWithin n (fun v => f (v/2)) (Icc a b) x =
      (1/2:ℝ)^n*iteratedDerivWithin n f (Icc 0 R) (x/2) := by
  have hmap : MapsTo (fun v : ℝ => v/2) (Icc a b) (Icc 0 R) := by
    intro v hv
    constructor <;> linarith [hv.1,hv.2]
  induction n with
  | zero => intro x hx; simp
  | succ n ih =>
    intro x hx
    have he : EqOn (iteratedDerivWithin n (fun v => f (v/2)) (Icc a b))
        (fun v => (1/2:ℝ)^n*iteratedDerivWithin n f (Icc 0 R) (v/2)) (Icc a b) :=
      ih (by omega)
    rw [iteratedDerivWithin_succ,derivWithin_congr he (he hx)]
    have hh := ((hasDerivWithinAt_iter hf hR (by omega : n < k) (hmap hx)).comp x
      ((hasDerivAt_id x).div_const 2).hasDerivWithinAt hmap).const_mul ((1/2:ℝ)^n)
    change HasDerivWithinAt (fun v => (1/2:ℝ)^n*iteratedDerivWithin n f (Icc 0 R) (v/2))
      _ (Icc a b) x at hh
    rw [hh.derivWithin (uniqueDiffOn_Icc hab x hx)]
    ring

/-- Graph node C3-UPG#far-rectangle, scalar cone edge
: Y3 data supply the actual alpha Holder third
within-edge derivative of the model scalar trace on any edge away from zero. -/
theorem y3_model_cone_third_holder {α R a b : ℝ} {f : ℝ → ℝ}
    (hα : 0 ≤ α ∧ α ≤ 1) (ha : 0 < a) (hab : a < b) (hbR : b ≤ 2*R)
    (hf : MemY3 α R f) :
    holderSemi1 α (Icc a b) (iteratedDerivWithin 3 (fun v => f (v/2)) (Icc a b)) < ⊤ := by
  have hR : 0 < R := by linarith
  obtain ⟨C,hC,hpairs⟩ := y3_third_pairs_away hα (by linarith : 0 < a/2)
    (by linarith : a/2 ≤ b/2) (by linarith : b/2 ≤ R) hf
  apply lt_of_le_of_lt (b := ENNReal.ofReal C) _ ENNReal.ofReal_lt_top
  apply CextO2.holderSemi1_le_of_pair_bound
  intro x hx y hy _
  rw [half_derivative_eq hR hab ha.le hbR hf.1 (show 3 ≤ 3 from le_rfl) x hx,
    half_derivative_eq hR hab ha.le hbR hf.1 (show 3 ≤ 3 from le_rfl) y hy]
  have hh := hpairs (x/2) ⟨by linarith [hx.1],by linarith [hx.2]⟩
    (y/2) ⟨by linarith [hy.1],by linarith [hy.2]⟩
  have hd : |x/2-y/2| ≤ |x-y| := by rw [← sub_div,abs_div]; norm_num
  have hpow := Real.rpow_le_rpow (abs_nonneg (x/2-y/2)) hd hα.1
  have hh' := hh.trans (mul_le_mul_of_nonneg_left hpow hC)
  rw [← mul_sub,abs_mul]
  norm_num
  nlinarith [abs_nonneg (iteratedDerivWithin 3 f (Icc 0 R) (x/2)-iteratedDerivWithin 3 f (Icc 0 R) (y/2))]

end CriticalCollapse.Cxt273
