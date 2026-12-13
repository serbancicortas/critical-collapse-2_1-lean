module

public import CriticalCollapse.Proofs.RrChainA.RegionGeometry
public import CriticalCollapse.Proofs.RrChainA.CurveComparison

@[expose] public section

namespace CriticalCollapse.Cond

open Set NCData RrChainA

/-- On sufficiently early cones the motion of the separating curve provides
a margin inside the unperturbed Region I, even with its original boundary. -/
theorem regionI_curve_inward_margin {c Λ : ℝ}
    (hc : 0 < c^2) (hc1 : c^2 ≤ 1) (hΛ : Λ < 0) (B : ℝ) (hB : 0 < B) :
    ∃ U > 0, U ≤ 1/(1+curveCoeffEps c Λ 0) ∧ U ≤ 1/2 ∧
      ∀ u ∈ Ico (-U) 0, ∀ ε ∈ Ioc (0 : ℝ) (1/2),
        2*B*ε*|u|^3 ≤ vCurveEps c Λ 0 u - vCurveEps c Λ ε u := by
  let d := c^2
  let K := curveCoeffEps c Λ 0
  let A := Real.log |Λ| - Real.log 4 / 2
  let M := 2*B/(K*d)
  let U := min (1/(1+K)) (min (1/2) (Real.exp (-M - 4*|A|/d^2)))
  have hd : 0 < d := hc
  have hK : 0 < K := rrP_curveCoefficient_pos hΛ
  have hM : 0 < M := by dsimp [M]; positivity
  refine ⟨U, lt_min (by positivity) (lt_min (by norm_num) (Real.exp_pos _)),
    min_le_left _ _, (min_le_right _ _).trans (min_le_left _ _), ?_⟩
  intro u hu ε hε
  let s := |u|
  let de := (cEps c ε)^2
  have hs : 0 < s := abs_pos.mpr hu.2.ne
  have hsU : s ≤ U := by simpa only [s,abs_of_neg hu.2,neg_le] using hu.1
  have hs1 : s ≤ 1 := hsU.trans ((min_le_right _ _).trans ((min_le_left _ _).trans (by norm_num)))
  have hlog : Real.log s ≤ -M - 4*|A|/d^2 := by
    simpa only [Real.log_exp] using Real.log_le_log hs
      (hsU.trans ((min_le_right _ _).trans (min_le_right _ _)))
  have hde_eq : de = (1-ε)^2*d := by simp only [de,d,cEps,mul_pow]
  have he1 : (1/2 : ℝ) ≤ 1-ε := by linarith only [hε.2]
  have hde : d/4 ≤ de := by
    rw [hde_eq]
    have hsq : (1/4 : ℝ) ≤ (1-ε)^2 := by nlinarith only [he1, sq_nonneg (1-ε-1/2)]
    nlinarith only [mul_le_mul_of_nonneg_right hsq hd.le]
  have hde0 : 0 < de := (by positivity : 0 < d/4).trans_le hde
  have hdelta : d*ε ≤ d-de := by
    rw [hde_eq]
    have hmul := mul_nonneg hε.1.le (show 0 ≤ 1-ε by linarith only [he1])
    nlinarith only [mul_nonneg hd.le hmul]
  have hA : -(4*|A|/d^2) ≤ A/(de*d) := by
    have hdd : d^2/4 ≤ de*d := by
      nlinarith only [mul_le_mul_of_nonneg_right hde hd.le]
    calc
      -(4*|A|/d^2) = -(|A|/(d^2/4)) := by ring
      _ ≤ -(|A|/(de*d)) := neg_le_neg (div_le_div_of_nonneg_left (abs_nonneg _) (by positivity) hdd)
      _ ≤ A/(de*d) := by rw [← neg_div]; gcongr; exact neg_abs_le _
  have hfactor : M ≤ A/(de*d)-Real.log s := by linarith only [hlog,hA]
  have hprod : M*(d*ε) ≤ (d-de)*(A/(de*d)-Real.log s) := by
    exact (mul_le_mul_of_nonneg_left hdelta hM.le).trans
      (by
        rw [mul_comm M]
        exact mul_le_mul_of_nonneg_left hfactor ((mul_nonneg hd.le hε.1.le).trans hdelta))
  have hmag (e : ℝ) (he : 0 < (cEps c e)^2) :
      -vCurveEps c Λ e u = Real.exp
        (-2*Real.log 4 + A/(cEps c e)^2 + ((cEps c e)^2+2)*Real.log s) := by
    have hce : cEps c e ≠ 0 := by
      intro hz
      simp [hz] at he
    rw [rrP_curveFormula hce,neg_neg]
    change curveCoeffEps c Λ e * s^((cEps c e)^2+2) = _
    rw [curveCoeffEps, zEps, Real.rpow_eq_pow, Real.rpow_eq_pow, Real.rpow_def_of_pos (by norm_num : 0 < (4:ℝ)),
      Real.rpow_def_of_pos (abs_pos.mpr hΛ.ne), Real.rpow_def_of_pos hs,
      ← Real.exp_add, ← Real.exp_add]
    congr 1
    dsimp only [A]
    ring
  have hc0 : (cEps c 0)^2 = d := by simp [cEps,d]
  have hbase : -(vCurveEps c Λ 0 u) = K*s^(d+2) := by
    have hc' : c ≠ 0 := by
      intro hz
      simp [hz] at hc
    rw [rrP_curveFormula (by simpa [cEps] using hc'),neg_neg,hc0]
  have hratio : -vCurveEps c Λ ε u =
      K*s^(d+2)*Real.exp ((d-de)*(A/(de*d)-Real.log s)) := by
    rw [← hbase,hmag ε hde0,hmag 0 (by rw [hc0]; exact hd),hc0,← Real.exp_add]
    congr 1
    change -2*Real.log 4 + A/de + (de+2)*Real.log s = _
    field_simp
    ring
  have hpow : s^3 ≤ s^(d+2) := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_ge hs hs1 (by norm_num; change d + 2 ≤ 3; linarith only [hc1])
  have hgap : K*s^3*(M*(d*ε)) ≤
      K*s^(d+2)*(Real.exp ((d-de)*(A/(de*d)-Real.log s))-1) := by
    apply mul_le_mul (mul_le_mul_of_nonneg_left hpow hK.le)
    · linarith only [Real.add_one_le_exp ((d-de)*(A/(de*d)-Real.log s)),hprod]
    · exact mul_nonneg hM.le (mul_nonneg hd.le hε.1.le)
    · positivity
  have heq : K*s^3*(M*(d*ε)) = 2*B*ε*|u|^3 := by
    dsimp only [M,s]
    field_simp
  rw [heq] at hgap
  linarith only [hbase,hratio,hgap,
    show K*s^(d+2)*(Real.exp ((d-de)*(A/(de*d)-Real.log s))-1) =
      K*s^(d+2)*Real.exp ((d-de)*(A/(de*d)-Real.log s))-K*s^(d+2) by ring]

end CriticalCollapse.Cond
