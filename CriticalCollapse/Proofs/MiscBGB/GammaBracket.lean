module

public import CriticalCollapse.Proofs.MiscBGB.FirstStripRadiusError
public import CriticalCollapse.Proofs.MiscBGB.SourceEquations

@[expose] public section
namespace CriticalCollapse.MiscBGB
open Set Gt36

/-- IIF-GAM analytic coefficient estimate (II-F-CLOSE section 5):
the complete multiplicative coefficient is controlled by the two own-chart
logarithmic errors and the relative radius error. -/
theorem iifGam_kappa_from_logs {g ge r re v ve eps ell M B L : ℝ}
    (hg : 0 < g) (hge : 0 < ge) (hr : 0 < r)
    (hv : 0 < v) (hve : 0 < ve) (hM : 0 ≤ M)
    (hScale : eps * ell ≤ L)
    (hGamma : |Real.log (ge/g)| ≤ M*eps*ell)
    (hRadial : |Real.log ve - Real.log v| ≤ M*eps*ell)
    (hRadius : |(re-r)/r| ≤ B*eps*ell) :
    |(1+(ge/g-1))*(1+(re-r)/r)*
        Real.exp (-(Real.log ve-Real.log v))-1| ≤
      (Real.exp (2*M*L)*(2*M+B))*eps*ell := by
  have hx : |Real.log (ge/g) - (Real.log ve-Real.log v)| ≤ (2*M)*eps*ell :=
    by
    have hh := abs_add_le (Real.log (ge/g)) (-(Real.log ve-Real.log v))
    rw [abs_neg] at hh
    simpa only [sub_eq_add_neg] using hh.trans (by linarith only [hGamma,hRadial])
  have H := exp_linear_factor_error (by linarith : 0 ≤ 2*M) hScale hx hRadius
  rw [Real.exp_sub,Real.exp_log (div_pos hge hg)] at H
  rw [show 1+(ge/g-1) = ge/g by ring]
  simpa only [sub_add_cancel,Real.exp_neg,div_eq_mul_inv,mul_comm,mul_left_comm,mul_assoc] using H

/-- IIF-GAM scalar estimate (II-F-CLOSE section 5): the refined P row
controls the cross term and its square with epsilon, retaining a separate
weight on each of the two background scalar profiles. -/
theorem iifGam_scalar_cross_bound {eps A B f1 f2 t l s P : ℝ}
    (he : 0 ≤ eps) (he1 : eps ≤ 1) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hf1 : 0 ≤ f1) (hf2 : 0 ≤ f2) (ht : 1 ≤ t) (hl : 1 ≤ l)
    (hs : |s| ≤ A*(f1+f2)) (hP : |P| ≤ B*eps*(t*f2+l*f1)) :
    2*|P| *|s|+P^2 ≤
      eps*(4*B^2*(t^2*f2^2+l^2*f1^2)+2*A^2*(f1^2+f2^2)) := by
  let R := t*f2+l*f1
  have hR : 0 ≤ R := by dsimp [R]; positivity
  have hS : s^2 ≤ 2*A^2*(f1^2+f2^2) := by
    have hh := mul_self_le_mul_self (abs_nonneg s) hs
    nlinarith only [hh,sq_abs s,mul_nonneg (sq_nonneg A) (sq_nonneg (f1-f2))]
  have hRR : R^2 ≤ 2*(t^2*f2^2+l^2*f1^2) := by
    dsimp [R]
    nlinarith only [sq_nonneg (t*f2-l*f1)]
  have hCross : 2*|P| *|s| ≤ eps*(B^2*R^2+s^2) := by
    have h0 := mul_le_mul_of_nonneg_right hP (by positivity : 0 ≤ 2*|s|)
    change |P| *(2*|s|) ≤ B*eps*R*(2*|s|) at h0
    have hYoung : 2*B*R*|s| ≤ B^2*R^2+s^2 := by
      nlinarith only [sq_nonneg (B*R-|s|),sq_abs s]
    have h1 := mul_le_mul_of_nonneg_left hYoung he
    nlinarith only [h0,h1]
  have hPP : P^2 ≤ B^2*eps*R^2 := by
    have hh := mul_self_le_mul_self (abs_nonneg P) hP
    change |P| * |P| ≤ B*eps*R*(B*eps*R) at hh
    have hee : eps^2 ≤ eps := by nlinarith only [he,he1]
    have h1 := mul_le_mul_of_nonneg_left hee (sq_nonneg (B*R))
    nlinarith only [hh,h1,sq_abs P]
  have h2 := mul_le_mul_of_nonneg_left hRR (by positivity : 0 ≤ 2*B^2)
  have h3 := mul_le_mul_of_nonneg_left (add_le_add h2 hS) he
  nlinarith only [hCross,hPP,h3]

/-- IIF-GAM coefficient estimate (II-F-CLOSE equation 5.1): no
smallness of kappa itself is required, only the bounded product of
epsilon and its logarithmic weight. -/
theorem iifGam_epsilon_coefficient {eps ell K L k : ℝ}
    (he : 0 ≤ eps) (he1 : eps ≤ 1) (hell : 1 ≤ ell)
    (hK : 0 ≤ K) (hScale : eps*ell ≤ L) (hk : |k| ≤ K*eps*ell) :
    |1+k| ≤ 1+K*L ∧ |(1+k)*(1-eps)^2-1| ≤ (K+2)*eps*ell := by
  have h1 : |1+k| ≤ 1+K*L := by
    have hh := abs_add_le (1:ℝ) k
    norm_num only [abs_one] at hh
    nlinarith only [hh,hk,mul_le_mul_of_nonneg_left hScale hK]
  have he0 : 0 ≤ 1-eps := by linarith
  have he2 : (1-eps)^2 ≤ 1 := by nlinarith only [he,he1]
  have ha : |(1-eps)^2-1| ≤ 2*eps := by
    rw [abs_of_nonpos (by linarith : (1-eps)^2-1 ≤ 0)]
    nlinarith only [sq_nonneg eps]
  have hh := abs_add_le (k*(1-eps)^2) ((1-eps)^2-1)
  rw [abs_mul,abs_of_nonneg (sq_nonneg (1-eps))] at hh
  have hb := mul_le_mul_of_nonneg_left he2 (abs_nonneg k)
  have hee : eps ≤ eps*ell := by nlinarith only [mul_le_mul_of_nonneg_left hell he]
  refine ⟨h1,?_⟩
  have heq : k*(1-eps)^2+((1-eps)^2-1) = (1+k)*(1-eps)^2-1 := by ring
  rw [heq] at hh
  nlinarith only [hh,hb,hk,ha,hee]

/-- IIF-GAM quantitative algebra (II-F-CLOSE section 5): the exact
three-term bracket has asymmetric weights, so the logarithmic V loss
never contaminates the pure u profile. The coefficient precedes every
pointwise scalar input. This is analytic support, not a graph export. -/
theorem iifGam_bracket_bound {A B K L : ℝ}
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hK : 0 ≤ K) (hL : 0 ≤ L) :
    ∃ C > 0, ∀ eps ell f1 f2 t l s P k : ℝ,
      0 ≤ eps → eps ≤ 1 → 1 ≤ ell → eps*ell ≤ L →
      0 ≤ f1 → 0 ≤ f2 → 1 ≤ t → 1 ≤ l →
      |s| ≤ A*(f1+f2) → |P| ≤ B*eps*(t*f2+l*f1) →
      |k| ≤ K*eps*ell →
      |((1+k)*(1-eps)^2-1)*s^2+
        (1+k)*(2*(1-eps)*P*s+P^2)| ≤
        C*eps*((ell+t^2)*f2^2+(ell+t^2+l^2)*f1^2) := by
  let C0 := 2*A^2*(K+2)
  let C1 := (1+K*L)*(4*B^2+2*A^2)
  let C := 1+C0+C1
  have hC0 : 0 ≤ C0 := by dsimp [C0]; positivity
  have hC1 : 0 ≤ C1 := by dsimp [C1]; positivity
  refine ⟨C,by dsimp [C]; positivity,?_⟩
  intro eps ell f1 f2 t l s P k he he1 hell hScale hf1 hf2 ht hl hs hP hk
  have hcoeff := iifGam_epsilon_coefficient he he1 hell hK hScale hk
  have hcross := iifGam_scalar_cross_bound he he1 hA hB hf1 hf2 ht hl hs hP
  have hS : s^2 ≤ 2*A^2*(f1^2+f2^2) := by
    have hh := mul_self_le_mul_self (abs_nonneg s) hs
    nlinarith only [hh,sq_abs s,mul_nonneg (sq_nonneg A) (sq_nonneg (f1-f2))]
  have hT : 1 ≤ t^2 := by nlinarith only [ht,sq_nonneg (t-1)]
  have hll : 1 ≤ l^2 := by nlinarith only [hl,sq_nonneg (l-1)]
  have hinner : |2*(1-eps)*P*s+P^2| ≤ 2*|P| *|s|+P^2 := by
    have hh := abs_add_le (2*(1-eps)*P*s) (P^2)
    simp only [abs_mul,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2),
      abs_of_nonneg (by linarith : 0 ≤ 1-eps),abs_of_nonneg (sq_nonneg P)] at hh
    have h := mul_le_mul_of_nonneg_right (show 1-eps ≤ 1 by linarith) (by positivity : 0 ≤ 2*|P| *|s|)
    nlinarith only [hh,h]
  have hmain := (abs_add_le
    (((1+k)*(1-eps)^2-1)*s^2) ((1+k)*(2*(1-eps)*P*s+P^2)))
  rw [abs_mul,abs_of_nonneg (sq_nonneg s),abs_mul] at hmain
  have hfirst : |(1+k)*(1-eps)^2-1| *s^2 ≤
      C0*eps*ell*(f1^2+f2^2) := by
    have hh := mul_le_mul hcoeff.2 hS (sq_nonneg s) (by positivity : 0 ≤ (K+2)*eps*ell)
    convert hh using 1 <;> dsimp [C0] <;> ring
  have hsecond : |1+k| *|2*(1-eps)*P*s+P^2| ≤
      C1*eps*(t^2*f2^2+l^2*f1^2) := by
    have hh := mul_le_mul hcoeff.1 (hinner.trans hcross)
      (abs_nonneg _) (by positivity : 0 ≤ 1+K*L)
    have hsum : f1^2+f2^2 ≤ t^2*f2^2+l^2*f1^2 := by
      nlinarith only [mul_le_mul_of_nonneg_right hT (sq_nonneg f2),
        mul_le_mul_of_nonneg_right hll (sq_nonneg f1)]
    have hstep := mul_le_mul_of_nonneg_left hsum (by positivity : 0 ≤ 2*A^2)
    have hstep2 := mul_le_mul_of_nonneg_left hstep (by positivity : 0 ≤ (1+K*L)*eps)
    dsimp only [C1]
    nlinarith only [hh,hstep2]
  have hpoly : C0*ell*(f1^2+f2^2)+C1*(t^2*f2^2+l^2*f1^2) ≤
      C*((ell+t^2)*f2^2+(ell+t^2+l^2)*f1^2) := by
    have he0 : 0 ≤ ell := by linarith
    dsimp only [C]
    nlinarith only [mul_nonneg hC0 (mul_nonneg (sq_nonneg t) (sq_nonneg f2)),
      mul_nonneg hC0 (mul_nonneg (sq_nonneg t) (sq_nonneg f1)),
      mul_nonneg hC0 (mul_nonneg (sq_nonneg l) (sq_nonneg f1)),
      mul_nonneg hC1 (mul_nonneg he0 (sq_nonneg f1)),
      mul_nonneg hC1 (mul_nonneg he0 (sq_nonneg f2)),
      mul_nonneg hC1 (mul_nonneg (sq_nonneg t) (sq_nonneg f1)),
      mul_nonneg he0 (sq_nonneg f1),mul_nonneg he0 (sq_nonneg f2),
      mul_nonneg (sq_nonneg t) (sq_nonneg f1),mul_nonneg (sq_nonneg t) (sq_nonneg f2),
      mul_nonneg (sq_nonneg l) (sq_nonneg f1)]
  have hlast := mul_le_mul_of_nonneg_left hpoly he
  nlinarith only [hmain,hfirst,hsecond,hlast]

end CriticalCollapse.MiscBGB
