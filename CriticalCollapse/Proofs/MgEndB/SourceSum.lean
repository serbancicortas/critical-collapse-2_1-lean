module

public import CriticalCollapse.Proofs.MgEndB.SourceThird

@[expose] public section
namespace CriticalCollapse.MgEndB

/-- H4MG-CLOSE L192–202: sum the three weighted squares. The eight
terms retain exactly the coefficients used to obtain the six-term C_G. -/
theorem source_G_square {b ρ A At L δ c4 wr Xr xi ps gp T1 T2 T3 G : ℝ}
    (hb : 0 < b) (hG : G = Real.sqrt b * (T1+T2+T3))
    (h1 : |T1| ≤ 2*(3+A^2)*(A+At)*c4*b^ρ + (4*L/δ)*(A+At)^2*b^(1+ρ)*|wr|)
    (h2 : |T2| ≤ 6*c4*b^(2+ρ/2)*|Xr|)
    (h3 : b^(2-ρ)*T3^2 ≤ 5*c4^2 * (4*b^5*gp^2 + 16*b^3*ps^2 + 4*b^4*xi^2 +
      4*L^2*(1+A^2)^2*A^2/δ^2*b^6 + 16*L^2/δ^2*b^10*Xr^2)) :
    b^(1-ρ)*G^2 ≤
      24*(3+A^2)^2*(A+At)^2*c4^2*b^(2+ρ) +
      96*L^2*(A+At)^4/δ^2*b^(4+ρ)*wr^2 + 108*c4^2*b^6*Xr^2 +
      60*c4^2*b^4*xi^2 + 60*L^2*(1+A^2)^2*A^2/δ^2*c4^2*b^6 +
      240*L^2/δ^2*c4^2*b^10*Xr^2 + 60*c4^2*b^5*gp^2 + 240*c4^2*b^3*ps^2 := by
  have hh1 := source_T1_square hb h1
  have hh2 := source_T2_square hb h2
  have hthree : (T1+T2+T3)^2 ≤ 3*(T1^2+T2^2+T3^2) := by
    nlinarith only [sq_nonneg (T1-T2),sq_nonneg (T1-T3),sq_nonneg (T2-T3)]
  have hh := mul_le_mul_of_nonneg_left hthree (Real.rpow_nonneg hb.le (2-ρ))
  have he : b^(1-ρ)*G^2 = b^(2-ρ)*(T1+T2+T3)^2 := by
    rw [hG,mul_pow,Real.sq_sqrt hb.le]
    have hp : b^(1-ρ)*b = b^(2-ρ) := by
      conv_lhs => arg 2; rw [← Real.rpow_one b]
      rw [← Real.rpow_add hb]
      congr 1; ring
    rw [← mul_assoc,hp]
  rw [he]
  ring_nf at hh hh1 hh2 h3 ⊢
  linarith only [hh,hh1,hh2,h3]

end CriticalCollapse.MgEndB
