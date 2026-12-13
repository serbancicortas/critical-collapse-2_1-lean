module

public import CriticalCollapse.Proofs.P66ExtA.MetricRadial
public import CriticalCollapse.Proofs.P66ExtA.RadialTransport

@[expose] public section

namespace CriticalCollapse.NonColl

open Set P66ExtA

/-- Proposition 6.2 (L.2399) and Proposition 6.4 (L.2564–2566).
The closed-fibre Bondi transport equations give explicit first, second
and third derivative bounds for the lapse, shift and incoming scalar.
The scalar, lapse and shift majorants may vary from point to point. -/
theorem firstStrip_bondiWeightedTransport {J : Set ℝ} (hJ : UniqueDiffOn ℝ J)
    {Φ γ g N : ℝ → ℝ} {L : ℝ} (hL : 0 ≤ L)
    (hΦ : ContDiffOn ℝ 3 Φ J) (hγ : ContDiffOn ℝ 3 γ J)
    (hg : ContDiffOn ℝ 3 g J) (hN : ContDiffOn ℝ 3 N J)
    (hr : ∀ ρ ∈ J, 0 < ρ)
    (hEq : ∀ ρ ∈ J,
      derivWithin γ J ρ = γ ρ*ρ*(derivWithin Φ J ρ)^2 ∧
      derivWithin g J ρ = L*ρ*γ ρ ∧
      derivWithin N J ρ = (g ρ*derivWithin Φ J ρ/2-N ρ)/(2*ρ))
    {ρ : ℝ} (hρ : ρ ∈ J)
    {G H M B₁ B₂ B₃ : ℝ}
    (hG : |γ ρ| ≤ G) (hH : |g ρ| ≤ H) (hM : |N ρ| ≤ M)
    (hB₁ : |derivWithin Φ J ρ| ≤ B₁)
    (hB₂ : |iteratedDerivWithin 2 Φ J ρ| ≤ B₂)
    (hB₃ : |iteratedDerivWithin 3 Φ J ρ| ≤ B₃) :
    let G₁ := G*ρ*B₁^2
    let G₂ := G*(ρ^2*B₁^4+B₁^2+2*ρ*B₁*B₂)
    let G₃ := G*(ρ^3*B₁^6+3*ρ*B₁^4+6*ρ^2*B₁^3*B₂+
      4*B₁*B₂+2*ρ*B₂^2+2*ρ*B₁*B₃)
    let H₁ := L*ρ*G
    let H₂ := L*(G+ρ*G₁)
    let H₃ := L*(2*G₁+ρ*G₂)
    let M₁ := (H*B₁/2+M)/(2*ρ)
    let M₂ := ((H₁*B₁+H*B₂)/2+3*M₁)/(2*ρ)
    let M₃ := ((H₂*B₁+2*H₁*B₂+H*B₃)/2+5*M₂)/(2*ρ)
    |derivWithin γ J ρ| ≤ G₁ ∧
    |iteratedDerivWithin 2 γ J ρ| ≤ G₂ ∧
    |iteratedDerivWithin 3 γ J ρ| ≤ G₃ ∧
    |derivWithin g J ρ| ≤ H₁ ∧
    |iteratedDerivWithin 2 g J ρ| ≤ H₂ ∧
    |iteratedDerivWithin 3 g J ρ| ≤ H₃ ∧
    |derivWithin N J ρ| ≤ M₁ ∧
    |iteratedDerivWithin 2 N J ρ| ≤ M₂ ∧
    |iteratedDerivWithin 3 N J ρ| ≤ M₃ := by
  intro G₁ G₂ G₃ H₁ H₂ H₃ M₁ M₂ M₃
  let p := derivWithin Φ J
  have hp : ContDiffOn ℝ 2 p J := hΦ.derivWithin hJ (by norm_num)
  have hB₂' : |derivWithin p J ρ| ≤ B₂ := by
    rw [show derivWithin p J = iteratedDerivWithin 2 Φ J by
      rw [show 2 = 1+1 from rfl,iteratedDerivWithin_succ,iteratedDerivWithin_one]]
    exact hB₂
  have hB₃' : |iteratedDerivWithin 2 p J ρ| ≤ B₃ :=
    (iteratedDerivWithin_succ' (n := 2) (f := Φ) (s := J)).symm ▸ hB₃
  have hpos := hr ρ hρ
  have hden : 0 < 2*ρ := by positivity
  have hρabs : |ρ| ≤ ρ := (abs_of_pos hpos).le
  have add {x y A B : ℝ} (hx : |x| ≤ A) (hy : |y| ≤ B) :
      |x+y| ≤ A+B := (abs_add_le x y).trans (add_le_add hx hy)
  have sub {x y A B : ℝ} (hx : |x| ≤ A) (hy : |y| ≤ B) :
      |x-y| ≤ A+B := (abs_sub x y).trans (add_le_add hx hy)
  have mul {x y A B : ℝ} (hx : |x| ≤ A) (hy : |y| ≤ B) :
      |x*y| ≤ A*B := by
    rw [abs_mul]
    exact mul_le_mul hx hy (abs_nonneg _) ((abs_nonneg _).trans hx)
  have power {x A : ℝ} (hx : |x| ≤ A) (j : ℕ) : |x^j| ≤ A^j := by
    rw [abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) hx j
  have scale (k : ℝ) (hk : 0 ≤ k) {x A : ℝ} (hx : |x| ≤ A) :
      |k*x| ≤ k*A := mul ((abs_of_nonneg hk).le) hx
  have divide {d x A : ℝ} (hd : 0 < d) (hx : |x| ≤ A) :
      |x/d| ≤ A/d := by
    rw [abs_div,abs_of_pos hd]
    exact div_le_div_of_nonneg_right hx hd.le
  obtain ⟨hγ₁,hg₁,hN₁⟩ := hEq ρ hρ
  obtain ⟨hγ₂,hγ₃⟩ := bondiGamma_secondThird_identities hJ hγ hp (fun z hz => (hEq z hz).1) ρ hρ
  obtain ⟨hg₂,hg₃⟩ := bondiGammaBar_secondThird_identities hJ hg (hγ.of_le (by norm_num))
    (fun z hz => (hEq z hz).2.1) ρ hρ
  obtain ⟨hN₂,hN₃⟩ := bondiN_secondThird_identities hJ (hN.of_le (by norm_num))
    (hg.of_le (by norm_num)) hp (fun z hz => (hr z hz).ne') (fun z hz => (hEq z hz).2.2) ρ hρ
  have γ₁ : |derivWithin γ J ρ| ≤ G₁ := by
    rw [hγ₁]
    exact mul (mul hG hρabs) (power hB₁ 2)
  have γ₂ : |iteratedDerivWithin 2 γ J ρ| ≤ G₂ := by
    rw [hγ₂]
    exact mul hG (add (add (mul (power hρabs 2) (power hB₁ 4)) (power hB₁ 2))
      (mul (mul (scale 2 (by norm_num) hρabs) hB₁) hB₂'))
  have γ₃ : |iteratedDerivWithin 3 γ J ρ| ≤ G₃ := by
    rw [hγ₃]
    refine mul hG (add (add (add (add (add ?_ ?_) ?_) ?_) ?_) ?_)
    · exact mul (power hρabs 3) (power hB₁ 6)
    · exact mul (scale 3 (by norm_num) hρabs) (power hB₁ 4)
    · exact mul (mul (scale 6 (by norm_num) (power hρabs 2)) (power hB₁ 3)) hB₂'
    · exact mul (scale 4 (by norm_num) hB₁) hB₂'
    · exact mul (scale 2 (by norm_num) hρabs) (power hB₂' 2)
    · exact mul (mul (scale 2 (by norm_num) hρabs) hB₁) hB₃'
  have g₁ : |derivWithin g J ρ| ≤ H₁ := by
    rw [hg₁]
    exact mul (scale L hL hρabs) hG
  have g₂ : |iteratedDerivWithin 2 g J ρ| ≤ H₂ := by
    rw [hg₂]
    exact scale L hL (add hG (mul hρabs γ₁))
  have g₃ : |iteratedDerivWithin 3 g J ρ| ≤ H₃ := by
    rw [hg₃]
    exact scale L hL (add (scale 2 (by norm_num) γ₁) (mul hρabs γ₂))
  have N₁ : |derivWithin N J ρ| ≤ M₁ := by
    rw [hN₁]
    exact divide hden (sub (divide (by norm_num) (mul hH hB₁)) hM)
  have N₂ : |iteratedDerivWithin 2 N J ρ| ≤ M₂ := by
    have eq₂ : iteratedDerivWithin 2 N J ρ =
        ((derivWithin g J ρ*p ρ+g ρ*derivWithin p J ρ)/2-3*derivWithin N J ρ)/(2*ρ) :=
      (eq_div_iff hden.ne').mpr (by linarith only [hN₂])
    rw [eq₂]
    exact divide hden (sub (divide (by norm_num) (add (mul g₁ hB₁) (mul hH hB₂')))
      (scale 3 (by norm_num) N₁))
  have N₃ : |iteratedDerivWithin 3 N J ρ| ≤ M₃ := by
    have eq₃ : iteratedDerivWithin 3 N J ρ =
        ((iteratedDerivWithin 2 g J ρ*p ρ+2*derivWithin g J ρ*derivWithin p J ρ+
          g ρ*iteratedDerivWithin 2 p J ρ)/2-5*iteratedDerivWithin 2 N J ρ)/(2*ρ) :=
      (eq_div_iff hden.ne').mpr (by linarith only [hN₃])
    rw [eq₃]
    exact divide hden (sub (divide (by norm_num) (add (add (mul g₂ hB₁)
      (mul (scale 2 (by norm_num) g₁) hB₂')) (mul hH hB₃'))) (scale 5 (by norm_num) N₂))
  exact ⟨γ₁,γ₂,γ₃,g₁,g₂,g₃,N₁,N₂,N₃⟩

end CriticalCollapse.NonColl
