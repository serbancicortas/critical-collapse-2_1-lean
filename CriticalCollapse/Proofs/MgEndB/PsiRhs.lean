module

public import CriticalCollapse.Proofs.MgEndB.PsiYoung

@[expose] public section
namespace CriticalCollapse.MgEndB

/-- MG-PSIp#gronwall, MASS-GAP L1156–1157: the actual algebraic
right-hand side is bounded by two absorbable bulk terms, the source
square, and a slice density. All constants are fixed independently of b. -/
theorem psi_rhs_bound {b R σ L δ A gam gbr X ps gp G : ℝ}
    (hb : 0 < b) (hbR : b ≤ R) (hL : 0 ≤ L) (hδ : 0 < δ)
    (hgam0 : 0 ≤ gam) (hgam : gam ≤ 2/δ)
    (hgbr : gbr ≤ 2*L*b/δ) (hX : |b*X| ≤ A) :
    gp*G/b^σ + 3/2*gbr*gp^2/b^σ + L*gam*b^(2-σ)*X^2*ps*gp ≤
      (1/100:ℝ)*(gp^2/b^(1+σ)+ps^2/b^(3+σ)) +25*b^(1-σ)*G^2 +
        (3*L*R/δ +25*(2*L*A^2/δ)^2*R^3)*b^(-σ)*gp^2 := by
  have hR0 : 0 ≤ R := hb.le.trans hbR
  let C := 2*L*A^2/δ
  have hC : 0 ≤ C := by dsimp only [C]; positivity
  have hX2 : b^2*X^2 ≤ A^2 := by
    simpa only [mul_pow,sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hX 2
  have hco : L*gam*b^2*X^2 ≤ C := by
    calc
      _ = (L*gam)*(b^2*X^2) := by ring
      _ ≤ (L*(2/δ))*A^2 := mul_le_mul
        (mul_le_mul_of_nonneg_left hgam hL) hX2 (by positivity) (by positivity)
      _ = _ := by dsimp only [C]; ring
  have hp (a:ℝ) : b^(a-σ) = b^a*b^(-σ) := by
    rw [sub_eq_add_neg,Real.rpow_add hb]
  have hinv (a:ℝ) : b^(-σ-a) = (b^(a+σ))⁻¹ := by
    rw [show -σ-a = -(a+σ) by ring,Real.rpow_neg hb.le]
  have hsource := psi_power_young (x:=gp) (y:=G) (σ:=σ) (a:=1) hb
  rw [hinv 1,show -σ+1 = 1-σ by ring] at hsource
  have hsource' : gp*G/b^σ ≤ (1/100:ℝ)*(gp^2/b^(1+σ))+25*b^(1-σ)*G^2 := by
    rw [Real.rpow_neg hb.le] at hsource
    convert hsource using 1 <;> ring
  have hcross0 : L*gam*b^(2-σ)*X^2*ps*gp ≤ C*b^(-σ)*|ps| * |gp| := by
    rw [hp 2,Real.rpow_ofNat]
    calc
      _ = (L*gam*b^2*X^2)*b^(-σ)*(ps*gp) := by ring
      _ ≤ (L*gam*b^2*X^2)*b^(-σ)*|ps*gp| := by
        apply mul_le_mul_of_nonneg_left (le_abs_self _) (by positivity)
      _ ≤ C*b^(-σ)*|ps*gp| := by gcongr
      _ = _ := by rw [abs_mul]; ring
  have hcross := psi_power_young (x:=|ps|) (y:=C*|gp|) (σ:=σ) (a:=3) hb
  rw [hinv 3,show -σ+3 = 3-σ by ring,hp 3,Real.rpow_ofNat] at hcross
  simp only [mul_pow,sq_abs] at hcross
  have hm : 25*(b^3*b^(-σ))*(C^2*gp^2) ≤ 25*R^3*b^(-σ)*(C^2*gp^2) := by
    have hh := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hb.le hbR 3)
      (show 0 ≤ 25*b^(-σ)*C^2*gp^2 by positivity)
    convert hh using 1 <;> ring
  have hcross' : L*gam*b^(2-σ)*X^2*ps*gp ≤
      (1/100:ℝ)*(ps^2/b^(3+σ))+25*C^2*R^3*b^(-σ)*gp^2 := by
    have hh : C*b^(-σ)*|ps| * |gp| = b^(-σ)*|ps| *(C*|gp|) := by ring
    rw [hh] at hcross0
    have htotal := hcross0.trans hcross
    ring_nf at htotal hm ⊢
    linarith only [htotal,hm]
  have hg : 3/2*gbr*gp^2/b^σ ≤ (3*L*R/δ)*b^(-σ)*gp^2 := by
    have hcoef : 3/2*gbr ≤ 3*L*R/δ := by
      have hh := mul_le_mul_of_nonneg_left hbR (show 0 ≤ 3*L/δ by positivity)
      ring_nf at hgbr hh ⊢
      linarith only [hgbr,hh]
    have hh := mul_le_mul_of_nonneg_right hcoef (show 0 ≤ gp^2/b^σ by positivity)
    rw [Real.rpow_neg hb.le]
    convert hh using 1 <;> ring
  dsimp only [C] at hcross'
  ring_nf at hsource' hcross' hg ⊢
  linarith only [hsource',hcross',hg]

end CriticalCollapse.MgEndB
