module

public import CriticalCollapse.Proofs.Prio12.FirstStripFubini

@[expose] public section

namespace CriticalCollapse.Prio12

open Set

/-- RR64B-CLOSE §§3.2–3.3, rows 1, 2 and 11 (L.1631, L.1634, L.1673):
the geometric outgoing and incoming bulk products at the actual real
index. One coefficient depends only on the fixed index and curve caps. -/
theorem strip2B_realFirstStripGeometricBulk {n Kmax : ℝ}
    (hKmax : 1 ≤ Kmax) :
    ∀ {uIn uE K m a δ₁ δ₂ : ℝ}, uE < 0 → 0 < K → K ≤ Kmax →
    (15 : ℝ)/4 ≤ m → m ≤ n → 2*m*(1-a) = 1 →
    ∀ {p : ℝ × ℝ} {f g : ℝ × ℝ → ℝ},
    let α := a*(a+1)
    let β := 2-α
    let VC := fun u : ℝ => -(K*|u|^β)
    let uC := fun V : ℝ => -(|V|/K)^(1/β)
    let D := {z : ℝ × ℝ | z.1 ∈ Icc p.1 (uC p.2) ∧ VC z.1 ≤ z.2 ∧ z.2 ≤ p.2}
    p ∈ {z : ℝ × ℝ | uIn ≤ z.1 ∧ z.1 ≤ uE ∧ VC z.1 ≤ z.2 ∧ z.2 ≤ VC uE} →
    ContinuousOn f D → ContinuousOn g D →
    (∫ s in p.1..uC p.2, ∫ w in VC s..p.2, |s|⁻¹*(g (s,w))^2) ≤ |p.1|^δ₁ →
    (∀ w ∈ Icc (VC p.1) p.2, (∫ s in p.1..uC w, |s|^a*(f (s,w))^2) ≤ |p.1|^δ₂) →
    (∫ s in p.1..uC p.2, ∫ w in VC s..p.2, |s|^(a+1)*|f (s,w)*g (s,w)|) ≤
      Kmax^(2*n)*|p.1|^((δ₁+δ₂+a+5-α)/2) ∧
    (∫ s in p.1..uC p.2, ∫ w in VC s..p.2, |s|⁻¹*|w|^(2*m-1)*|f (s,w)*g (s,w)|) ≤
      Kmax^(2*n)*|p.1|^((δ₁+δ₂+a+1+α)/2) ∧
    (∫ s in p.1..uC p.2, ∫ w in VC s..p.2, |s|^(2*a)*|f (s,w)*g (s,w)|) ≤
      Kmax^(2*n)*|p.1|^((δ₁+δ₂+3*a+3-α)/2) := by
  intro uIn uE K m a δ₁ δ₂ huE hK hKK hm hmn ha p f g α β VC uC D hp hf hg hA hB
  have hm0 : 0 < m := by linarith
  have hsmall : 1-a = 1/(2*m) := by
    apply (eq_div_iff (by positivity : 2*m ≠ 0)).mpr
    nlinarith only [ha]
  have haL : 4/5 ≤ a := by
    have h : 1-a ≤ 1/5 := by
      rw [hsmall,div_le_iff₀ (by positivity : 0 < 2*m)]
      linarith
    linarith
  have hbeta : β = (1-a)*(a+2) := by dsimp [β,α]; ring
  have hβ : 0 < β := by
    rw [hbeta,hsmall]
    exact mul_pos (by positivity) (by linarith only [haL])
  have hβm : 2*m*β = a+2 := by
    rw [hbeta,← mul_assoc,ha,one_mul]
  have hβpow : β*(2*m-1) = α+a := by
    dsimp only [β] at hβm ⊢
    nlinarith only [hβm]
  have hC {e : ℝ} (he : 0 ≤ e) (hen : e ≤ 2*n) : K^e ≤ Kmax^(2*n) :=
    (Real.rpow_le_rpow hK.le hKK he).trans
      (Real.rpow_le_rpow_of_exponent_le hKmax hen)
  have h1 := strip2B_realFirstStripMixedBulk huE hK hβ (a := a+1) (b := 0)
    (by norm_num) (by linarith only [haL]) hp hf hg hA hB
  have h2 := strip2B_realFirstStripMixedBulk huE hK hβ (a := -1) (b := 2*m-1)
    (by linarith) (by
      have hα : 7/5 ≤ α := by dsimp [α]; nlinarith only [haL,sq_nonneg (a-4/5)]
      nlinarith only [hβpow,haL,hα]) hp hf hg hA hB
  have h3 := strip2B_realFirstStripMixedBulk huE hK hβ (a := 2*a) (b := 0)
    (by norm_num) (by linarith only [haL]) hp hf hg hA hB
  have h1exp : (δ₁+δ₂+2*(a+1)+1+β*(2*0)-a+β)/2 = (δ₁+δ₂+a+5-α)/2 := by
    dsimp [β]; ring
  have h2exp : (δ₁+δ₂+2*(-1)+1+β*(2*(2*m-1))-a+β)/2 = (δ₁+δ₂+a+1+α)/2 := by
    have hβ' : β = 2-α := rfl
    nlinarith only [hβpow,hβ']
  have h3exp : (δ₁+δ₂+2*(2*a)+1+β*(2*0)-a+β)/2 = (δ₁+δ₂+3*a+3-α)/2 := by
    dsimp [β]; ring
  rw [h1exp] at h1
  rw [h2exp] at h2
  rw [h3exp] at h3
  norm_num only [mul_zero,Real.rpow_zero,mul_one,zero_add] at h1 h3
  simp only [Real.rpow_neg_one] at h2
  exact ⟨h1.trans (mul_le_mul_of_nonneg_right
      (hC (by norm_num) (by linarith)) (by positivity)),
    h2.trans (mul_le_mul_of_nonneg_right
      (hC (by linarith) (by linarith)) (by positivity)),
    h3.trans (mul_le_mul_of_nonneg_right
      (hC (by norm_num) (by linarith)) (by positivity))⟩

end CriticalCollapse.Prio12
