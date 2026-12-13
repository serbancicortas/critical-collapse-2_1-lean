module

public import CriticalCollapse.Proofs.CextO2.AwayHolder
public import CriticalCollapse.Proofs.YClass.Basic

@[expose] public section

namespace CriticalCollapse.CextO2

open Set ZClass

/-- Graph node CTX-STRIP, initial edge input:
Y data have a uniform unweighted alpha Holder second derivative on every
closed interval away from the vertex. The coefficient depends only on
rho0, alpha and the source Y-norm bound M. Derivatives stay within [0,R]. -/
theorem ctxStrip_initialData_second_holder {ρ₀ α R M : ℝ} {d : ℝ → ℝ}
    (hρ₀ : 0 < ρ₀) (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hM : 0 ≤ M)
    (hd : YClass.MemY α R d) (hNorm : YClass.yNorm α R d ≤ M) :
    ∀ x ∈ Icc ρ₀ R, ∀ y ∈ Icc ρ₀ R,
      |iteratedDerivWithin 2 d (Icc 0 R) x-iteratedDerivWithin 2 d (Icc 0 R) y| ≤
        ((ρ₀^(-(1/2:ℝ))+4*ρ₀^(-α))*M)*|x-y|^α := by
  let F := iteratedDerivWithin 2 d (Icc 0 R)
  let S : Set (ℝ × ℝ) := Icc ρ₀ R ×ˢ {0}
  have hC2 : YClass.ckNorm 2 R d ≤ M := by
    have hY := YClass.ySemi_nonneg (α := α) (ℓ := R) (f := d)
    dsimp [YClass.yNorm] at hNorm
    linarith
  have hY : YClass.ySemi α R d ≤ M := by
    have hC := YClass.ckNorm_nonneg (k := 2) (ℓ := R) (f := d)
    dsimp [YClass.yNorm] at hNorm
    linarith
  have hval : ∀ p ∈ S, |F p.1| ≤ M := by
    intro p hp
    exact (YClass.abs_le_ckNorm hd.1 (by norm_num)
      ⟨hρ₀.le.trans hp.1.1,hp.1.2⟩).trans hC2
  have hw : ∀ p ∈ S, ∀ q ∈ S, 0 < zDist p q → zDist p q ≤ p.1/2 →
      p.1^(1/2:ℝ)*|F p.1-F q.1| ≤ M*zDist p q^α := by
    intro p hp q hq hz hzρ
    have hp2 : p.2 = 0 := hp.2
    have hq2 : q.2 = 0 := hq.2
    have he : zDist p q = |p.1-q.1| := by simp [zDist,hp2,hq2,Real.sqrt_sq_eq_abs]
    rw [he] at hz hzρ ⊢
    exact (YClass.le_wSemi hd.2 (hρ₀.trans_le hp.1.1) hp.1.2
      (hρ₀.le.trans hq.1.1) hq.1.2 hz hzρ).trans
      (mul_le_mul_of_nonneg_right hY (Real.rpow_nonneg (abs_nonneg _) _))
  intro x hx y hy
  have hh := awayHolder_pair_bound (S := S) (f := fun p => F p.1) hρ₀ hα0 hα1 hM hM
    (fun _ hp => hp.1.1) hval hw (x,0) ⟨hx,rfl⟩ (y,0) ⟨hy,rfl⟩
  change |F x-F y| ≤ _
  simp only [zDist,sub_self,zero_pow,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,
    add_zero,Real.sqrt_sq_eq_abs] at hh
  convert hh using 1; ring

end CriticalCollapse.CextO2
