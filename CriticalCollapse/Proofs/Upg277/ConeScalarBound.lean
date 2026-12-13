module

public import CriticalCollapse.Proofs.Cxt273.Y3Away

@[expose] public section
namespace CriticalCollapse.Upg277
open Set DoubleNull YClass ZClass Cxt273
open scoped ENNReal

/-- Graph node C3-UPG(iv), original cone scalar cap (619–622): the actual Y3 norm gives an explicit alpha Holder
third-jet bound on every positive-radius subinterval. -/
theorem y3_third_pairs_away_bound {α R s t : ℝ} {f : ℝ → ℝ}
    (hα : 0 ≤ α ∧ α ≤ 1) (hs : 0 < s) (_hst : s ≤ t) (htR : t ≤ R)
    (hf : MemY3 α R f) :
    ∀ x ∈ Icc s t, ∀ y ∈ Icc s t,
      |iteratedDerivWithin 3 f (Icc 0 R) x-iteratedDerivWithin 3 f (Icc 0 R) y| ≤
        (s^(-(1/2:ℝ))+4*s^(-α))*y3Norm α R f*|x-y|^α := by
  let F := iteratedDerivWithin 3 f (Icc 0 R)
  let S : Set (ℝ × ℝ) := Icc s t ×ˢ ({0} : Set ℝ)
  let M := y3Norm α R f
  have hM : 0 ≤ M := y3Norm_nonneg
  have hdist (p q : ℝ × ℝ) (hp : p ∈ S) (hq : q ∈ S) : zDist p q = |p.1-q.1| := by
    have hp2 : p.2=0 := hp.2
    have hq2 : q.2=0 := hq.2
    simp only [zDist,hp2,hq2,sub_self,zero_pow (by norm_num : (2:ℕ) ≠ 0),add_zero,Real.sqrt_sq_eq_abs]
  have hb : ∀ x ∈ Icc 0 R, |F x| ≤ M := by
    intro x hx
    exact (abs_le_ckNorm hf.1 le_rfl hx).trans (le_add_of_nonneg_right wSemi_nonneg)
  have hw : y3Semi α R f ≤ M := le_add_of_nonneg_left ckNorm_nonneg
  have hpairs := CextO2.awayHolder_pair_bound hs hα.1 hα.2 hM hM
    (S := S) (f := fun p => F p.1)
    (fun _ hp => hp.1.1)
    (fun _ hp => hb _ ⟨hs.le.trans hp.1.1,hp.1.2.trans htR⟩)
    (by
      intro p hp q hq hpos hsmall
      rw [hdist p q hp hq] at hpos hsmall ⊢
      exact (le_wSemi hf.2 (hs.trans_le hp.1.1) (hp.1.2.trans htR)
        (hs.le.trans hq.1.1) (hq.1.2.trans htR) hpos hsmall).trans
        (mul_le_mul_of_nonneg_right hw (Real.rpow_nonneg (abs_nonneg _) _)))
  intro x hx y hy
  have hh := hpairs (x,0) ⟨hx,rfl⟩ (y,0) ⟨hy,rfl⟩
  rw [hdist (x,0) (y,0) ⟨hx,rfl⟩ ⟨hy,rfl⟩] at hh
  convert hh using 1
  dsimp [M]
  ring

/-- Graph node C3-UPG(iv), actual model cone scalar input
(619–622): the half-radius model trace has explicit
third-order sup and alpha Holder bounds linear in the original Y3 norm. -/
theorem c3Upg_cone_scalar_bound {Λ R α v0 v1 : ℝ} {d : ℝ → ℝ}
    {D : Set (ℝ × ℝ)} {Ω r φ : ℝ × ℝ → ℝ}
    (hdev : IsDevelopment 2 Λ R d D Ω r φ) (hd : MemY3 α R d)
    (hα : 0 ≤ α ∧ α ≤ 1) (hv0 : 0 < v0) (hv : v0 < v1) (hvR : v1 ≤ 2*R) :
    (∀ v ∈ Icc v0 v1,
      |iteratedDerivWithin 3 (fun v => φ (0,v)) (Icc v0 v1) v| ≤ y3Norm α R d/8) ∧
    holderSemi1 α (Icc v0 v1) (iteratedDerivWithin 3 (fun v => φ (0,v)) (Icc v0 v1)) ≤
      ENNReal.ofReal (((v0/2)^(-(1/2:ℝ))+4*(v0/2)^(-α))*y3Norm α R d/8) := by
  have hR : 0 < R := by linarith
  have hdata : EqOn (fun v => φ (0,v)) (fun v => d (v/2)) (Icc v0 v1) := by
    intro v hv'
    exact (hdev.2.2.2.2.2.2.2.2 (0,v) ⟨rfl,hv0.le.trans hv'.1,hv'.2.trans hvR⟩).2
  have heq (v : ℝ) (hv' : v ∈ Icc v0 v1) :
      iteratedDerivWithin 3 (fun v => φ (0,v)) (Icc v0 v1) v =
        (1/8:ℝ)*iteratedDerivWithin 3 d (Icc 0 R) (v/2) := by
    rw [iteratedDerivWithin_congr hdata hv',half_derivative_eq hR hv hv0.le hvR hd.1 le_rfl v hv']
    norm_num
  constructor
  · intro v hv'
    rw [heq v hv',abs_mul]
    have hh := abs_le_ckNorm hd.1 (show 3 ≤ 3 from le_rfl)
      (show v/2 ∈ Icc 0 R from ⟨by linarith [hv'.1],by linarith [hv'.2]⟩)
    have hm : ckNorm 3 R d ≤ y3Norm α R d := le_add_of_nonneg_right wSemi_nonneg
    norm_num
    linarith
  · apply CextO2.holderSemi1_le_of_pair_bound
    intro x hx y hy _
    rw [heq x hx,heq y hy,← mul_sub,abs_mul]
    have hh := y3_third_pairs_away_bound hα (by linarith : 0 < v0/2)
      (by linarith : v0/2 ≤ v1/2) (by linarith : v1/2 ≤ R) hd
      (x/2) ⟨by linarith [hx.1],by linarith [hx.2]⟩
      (y/2) ⟨by linarith [hy.1],by linarith [hy.2]⟩
    have hdist : |x/2-y/2| ≤ |x-y| := by rw [← sub_div,abs_div]; norm_num
    have hcoef : 0 ≤ ((v0/2)^(-(1/2:ℝ))+4*(v0/2)^(-α))*y3Norm α R d := by
      exact mul_nonneg (add_nonneg (Real.rpow_nonneg (by linarith) _) (mul_nonneg (by norm_num) (Real.rpow_nonneg (by linarith) _))) y3Norm_nonneg
    have hh' := hh.trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (abs_nonneg _) hdist hα.1) hcoef)
    norm_num
    linarith

end CriticalCollapse.Upg277
