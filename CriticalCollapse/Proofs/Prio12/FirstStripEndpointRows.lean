module

public import CriticalCollapse.Proofs.Prio12.FirstStripEndpointMixed

@[expose] public section

namespace CriticalCollapse.Prio12

open Set

/-- RR64B-CLOSE §§3.2–3.3, rows 6, 8 and 12.
The three bulk terms that require a matching-endpoint weight satisfy the
source exponents with a common coefficient uniform over the real-index
window and over both strip endpoints. -/
theorem strip2B_realFirstStripEndpointRows {n Kmax : ℝ}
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
    (∫ s in p.1..uC p.2, ∫ w in VC s..p.2,
      |s|^(1-α)*|w|^(2*m-1)*|f (s,w)*g (s,w)|) ≤
      (2*Kmax^(4*n))*|p.1|^((δ₁+δ₂+a+5-α)/2) ∧
    (∫ s in p.1..uC p.2, ∫ w in VC s..p.2, |s|^(a-1)*|f (s,w)*g (s,w)|) ≤
      (2*Kmax^(4*n))*|p.1|^((δ₁+δ₂+a+1-α)/2) ∧
    (∫ s in p.1..uC p.2, ∫ w in VC s..p.2, |s|^(a+1-α)*|w|^(2*m-1)*(f (s,w))^2) ≤
      (2*Kmax^(4*n))*|p.1|^(δ₂+a+3-α) := by
  intro uIn uE K m a δ₁ δ₂ huE hK hKK hm hmn ha p f g α β VC uC D hp hf hg hA hB
  have hm0 : 0 < m := by linarith
  have hsmall : 1-a = 1/(2*m) := by
    apply (eq_div_iff (by positivity : 2*m ≠ 0)).mpr
    linarith only [ha, mul_comm (1-a) (2*m)]
  have haL : 4/5 ≤ a := by
    have h : 1-a ≤ 1/5 := by
      rw [hsmall, div_le_iff₀ (by positivity : 0 < 2*m)]
      linarith
    linarith
  have hapos : a < 1 := by linarith only [hsmall, one_div_pos.mpr (by positivity : 0 < 2*m)]
  have hαL : 7/5 ≤ α := by dsimp [α]; nlinarith only [haL, sq_nonneg (a-4/5)]
  have hαU : α < 2 := by
    dsimp [α]
    calc
      a*(a+1) < 1*(a+1) := mul_lt_mul_of_pos_right hapos (by linarith)
      _ < 2 := by linarith
  have hβ : 0 < β := by dsimp [β]; linarith
  have hβ1 : β ≤ 1 := by dsimp [β]; linarith
  have hβm : 2*m*β = a+2 := by
    rw [show β = (1-a)*(a+2) by dsimp [β,α]; ring, ← mul_assoc, ha, one_mul]
  let C := 2*Kmax^(4*n)
  have hC {E B : ℝ} (hE : 0 ≤ E) (hEn : E ≤ 4*n) (hB : 1/2 ≤ B) :
      K^E/B ≤ C := by
    apply (div_le_iff₀ (by linarith : 0 < B)).mpr
    have hpow := (Real.rpow_le_rpow hK.le hKK hE).trans
      (Real.rpow_le_rpow_of_exponent_le hKmax hEn)
    exact hpow.trans (by dsimp [C]; nlinarith only [hB, Real.rpow_nonneg (by linarith : 0 ≤ Kmax) (4*n)])
  have hS {E B : ℝ} (hE : 0 ≤ E) (hEn : E ≤ 4*n) (hB : 1/2 ≤ B) :
      Real.sqrt (K^E/B) ≤ C := by
    have hOne : 1 ≤ C := by
      have := Real.one_le_rpow hKmax (by linarith : 0 ≤ 4*n)
      dsimp [C]
      linarith
    exact (Real.sqrt_le_sqrt (hC hE hEn hB)).trans
      ((Real.sqrt_le_iff).mpr ⟨by linarith, by nlinarith only [hOne, sq_nonneg (C-1)]⟩)
  have hden {b d : ℝ} (h : β/2 ≤ β*(b+1)+d) : 1/2 ≤ b+d/β+1 := by
    have hh : 1/2-(b+1) ≤ d/β := (le_div_iff₀ hβ).mpr (by
      calc
        (1/2-(b+1))*β = β/2-β*(b+1) := by ring
        _ ≤ d := by linarith only [h])
    linarith only [hh]
  have hsix : β*(2*(2*m-1)+1) = 2*(a+2)-β := by nlinarith only [hβm]
  have htwelve : β*((2*m-1)+1) = a+2 := by nlinarith only [hβm]
  have hexp₆ : δ₁+δ₂+2*(1-α)+1-a+β*(2*(2*m-1)+1) = δ₁+δ₂+a+5-α := by
    rw [hsix]
    dsimp [β]
    ring
  have hexp₈ : δ₁+δ₂+2*(a-1)+1-a+β*(2*0+1) = δ₁+δ₂+a+1-α := by
    dsimp [β]
    ring
  have hexp₁₂ : δ₂+(a+1-α)-a+β*(2*m-1+1) = δ₂+a+3-α := by
    rw [htwelve]
    ring
  have h₆ : 1/2 ≤ 2*(2*m-1)+(2*(1-α)+1-a)/β+1 :=
    hden (b := 2*(2*m-1)) (d := 2*(1-α)+1-a) (by rw [hsix]; linarith)
  have h₈ : 1/2 ≤ 2*0+(2*(a-1)+1-a)/β+1 := by
    apply hden
    have hb : β = (1-a)*(a+2) := by dsimp [β,α]; ring
    have h : 0 ≤ (1-a)*a := mul_nonneg (by linarith) (by linarith)
    norm_num
    nlinarith only [hb,h]
  have h₁₂ : 1/2 ≤ 2*m-1+(a+1-α-a)/β+1 :=
    hden (b := 2*m-1) (d := a+1-α-a) (by rw [htwelve]; linarith)
  have hr₆ := strip2B_realFirstStripEndpointMixed huE hK hβ
    (a := 1-α) (b := 2*m-1) (by linarith) (by linarith only [h₆]) hp hf hg hA hB
  have hr₈ := strip2B_realFirstStripEndpointMixed huE hK hβ
    (a := a-1) (b := 0) (by linarith) (by linarith only [h₈]) hp hf hg hA hB
  have hr₁₂ := strip2B_realFirstStripEndpointWeight huE hK hβ
    (a := a+1-α) (b := 2*m-1) (by linarith) (by linarith only [h₁₂])
    hp (hf.pow 2) (fun z _ => sq_nonneg (f z)) hB
  rw [hexp₆] at hr₆
  rw [hexp₈] at hr₈
  rw [hexp₁₂] at hr₁₂
  simp only [Pi.pow_apply] at hr₁₂
  simp only [Real.rpow_zero,mul_one] at hr₈
  exact ⟨hr₆.trans (mul_le_mul_of_nonneg_right (hS (by linarith) (by linarith) h₆) (by positivity)),
    hr₈.trans (mul_le_mul_of_nonneg_right (hS (by norm_num) (by linarith) h₈) (by positivity)),
    hr₁₂.trans (mul_le_mul_of_nonneg_right (hC (by linarith) (by linarith) h₁₂) (by positivity))⟩

/-- RR64B-CLOSE §§3.2–3.3, rows 6 and 12. The other term in each
row has a nonnegative excess exponent. Both summed bulk weights therefore
have the same power as the matching-endpoint term on a small cone. -/
theorem strip2B_realFirstStripTwoTermBulk {n Kmax : ℝ}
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
    |p.1| ≤ 1 → ContinuousOn f D → ContinuousOn g D →
    (∫ s in p.1..uC p.2, ∫ w in VC s..p.2, |s|⁻¹*(g (s,w))^2) ≤ |p.1|^δ₁ →
    (∀ w ∈ Icc (VC p.1) p.2, (∫ s in p.1..uC w, |s|^a*(f (s,w))^2) ≤ |p.1|^δ₂) →
    ((∫ s in p.1..uC p.2, ∫ w in VC s..p.2,
      |s|^(1-α)*|w|^(2*m-1)*|f (s,w)*g (s,w)|) +
      (∫ s in p.1..uC p.2, ∫ w in VC s..p.2, |s|^(a+3-α)*|f (s,w)*g (s,w)|)) ≤
      (3*Kmax^(4*n))*|p.1|^((δ₁+δ₂+a+5-α)/2) ∧
    ((∫ s in p.1..uC p.2, ∫ w in VC s..p.2,
      |s|^(a+1-α)*|w|^(2*m-1)*(f (s,w))^2) +
      (∫ s in p.1..uC p.2, ∫ w in VC s..p.2, |s|^(2*a+3-α)*(f (s,w))^2)) ≤
      (3*Kmax^(4*n))*|p.1|^(δ₂+a+3-α) := by
  intro uIn uE K m a δ₁ δ₂ huE hK hKK hm hmn ha p f g α β VC uC D hp hU hf hg hA hB
  have hm0 : 0 < m := by linarith
  have hsmall : 1-a = 1/(2*m) := by
    apply (eq_div_iff (by positivity : 2*m ≠ 0)).mpr
    linarith only [ha, mul_comm (1-a) (2*m)]
  have haL : 0 ≤ a := by
    have h : 1-a ≤ 1 := by
      rw [hsmall, div_le_iff₀ (by positivity : 0 < 2*m)]
      linarith
    linarith
  have hapos : a < 1 := by linarith only [hsmall, one_div_pos.mpr (by positivity : 0 < 2*m)]
  have hβ : 0 < β := by
    rw [show β = (1-a)*(a+2) by dsimp [β,α]; ring]
    exact mul_pos (by linarith) (by linarith)
  have hbound {e : ℝ} (he : 0 ≤ e) (hen : e ≤ 4*n) : K^e ≤ Kmax^(4*n) :=
    (Real.rpow_le_rpow hK.le hKK he).trans (Real.rpow_le_rpow_of_exponent_le hKmax hen)
  have hEndpoint := strip2B_realFirstStripEndpointRows hKmax huE hK hKK hm hmn ha hp hf hg hA hB
  have hmix := strip2B_realFirstStripMixedBulk huE hK hβ (a := a+3-α) (b := 0)
    (by norm_num) (by dsimp only [β] at hβ; linarith only [haL,hβ]) hp hf hg hA hB
  have hin := strip2B_realFirstStripIncomingSquare huE hK hβ (a := 2*a+3-α) (b := 0)
    (by norm_num) (by dsimp only [β] at hβ; linarith only [haL,hβ]) hp hf hB
  norm_num only [Real.rpow_zero,mul_one,mul_zero,zero_add,add_zero,Real.rpow_one] at hmix hin
  have hmixexp : (δ₁+δ₂+a+5-α)/2 ≤ (δ₁+δ₂+2*(a+3-α)+1-a+β)/2 := by
    dsimp only [β] at hβ ⊢
    linarith only [hβ]
  have hinexp : δ₂+a+3-α ≤ δ₂+(2*a+3-α)-a+β := by linarith only [hβ]
  have hmixed := hmix.trans (mul_le_mul (hbound (by norm_num) (by linarith))
    (Real.rpow_le_rpow_of_exponent_ge (abs_pos.mpr (hp.2.1.trans_lt huE).ne) hU hmixexp)
    (by positivity) (by positivity))
  have hincoming := hin.trans (mul_le_mul (by simpa only [Real.rpow_one] using
    (hbound (show 0 ≤ (1:ℝ) by norm_num) (by linarith)))
    (Real.rpow_le_rpow_of_exponent_ge (abs_pos.mpr (hp.2.1.trans_lt huE).ne) hU hinexp)
    (by positivity) (by positivity))
  constructor
  · exact (add_le_add hEndpoint.1 hmixed).trans_eq (by ring)
  · exact (add_le_add hEndpoint.2.2 hincoming).trans_eq (by ring)

end CriticalCollapse.Prio12
