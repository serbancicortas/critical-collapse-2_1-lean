module

public import CriticalCollapse.Proofs.RiiX2.Power
public import CriticalCollapse.Proofs.CextO.Forward

@[expose] public section
namespace CriticalCollapse.Upg277
open Set MeasureTheory CextO

/-- The fixed-u worst Region II exponent beta(n),,61–65, from n-3-gamma_n/2. -/
noncomputable def h4RiiBeta (n : ℝ) : ℝ := (4*n^2-19*n+3)/(6*n-1)

/-- Graph node H4-RII#exponent-bookkeeping:
the source worst exponent is exactly n-3-gamma_n/2 for every n>=4. -/
theorem h4Rii_beta_identity {n : ℝ} (hn : 4 ≤ n) :
    n-3-(4*n^2/(6*n-1))/2 = h4RiiBeta n := by
  have hd : 6*n-1 ≠ 0 := by linarith only [hn]
  unfold h4RiiBeta
  ring_nf
  field_simp [show -1+n*6 ≠ 0 by linarith only [hn]]
  ring

/-- Graph node H4-RII: beta(4)=-9/23. -/
theorem h4Rii_beta_four : h4RiiBeta 4 = -(9/23:ℝ) := by
  norm_num [h4RiiBeta]

/-- Graph node H4-RII, all-real parameter range:
the worst exponent is strictly positive for every real n>=5. -/
theorem h4Rii_beta_pos {n : ℝ} (hn : 5 ≤ n) : 0 < h4RiiBeta n := by
  unfold h4RiiBeta
  have hnum : 8 ≤ 4*n^2-19*n+3 := by nlinarith only [sq_nonneg (n-5),hn]
  exact div_pos (by linarith only [hnum]) (by linarith only [hn])

/-- Graph nodes H4-RII / H4-AREA / C3-D1
(259–273): min(0,beta(n)) is precisely the
source fourth-jet exponent alpha_n-1 for every integer n>=4. -/
theorem h4Rii_source_exponent {n : ℕ} (hn : 4 ≤ n) :
    min (0:ℝ) (h4RiiBeta n) = forwardHolderExponent n-1 := by
  by_cases hn4 : n=4
  · subst n
    norm_num [h4RiiBeta,forwardHolderExponent]
  · have hn5 : (5:ℝ) ≤ n := by exact_mod_cast (show 5 ≤ n by omega)
    rw [min_eq_left (h4Rii_beta_pos hn5).le]
    simp only [forwardHolderExponent,hn4,ite_false,sub_self]

/-- Graph node H4-RII#exponent-bookkeeping, the actual worst-row integral
: integrating
|V|^(n-3) U^(-3/2) from the C-curve to fixed |u| gives beta(n).
The constant 2*c0^(-1/2) precedes U,W,V and uses only the source's
C-curve lower comparability constant; no sample-n check is used. -/
theorem h4Rii_worst_monomial_bound (n c0 : ℝ) (hn : 4 ≤ n) (hc : 0 < c0) :
    ∀ U W V : ℝ, 0 < V → c0*V^(4*n^2/(6*n-1)) ≤ W → W ≤ U →
      V^(n-3)*(∫ x in W..U, x^(-(3/2:ℝ))) ≤
        (2*c0^(-(1/2:ℝ)))*V^(h4RiiBeta n) := by
  intro U W V hV hcurve hWU
  have hbase : 0 < c0*V^(4*n^2/(6*n-1)) := by positivity
  have hW : 0 < W := hbase.trans_le hcurve
  have hi := RiiX2.l94K_innerPower (e := -(3/2:ℝ)) (κ := 1/2)
    (by norm_num) (by norm_num) hW hWU
  have hinner : (∫ x in W..U, x^(-(3/2:ℝ))) ≤ 2*W^(-(1/2:ℝ)) := by
    convert hi using 1
    norm_num
    ring
  have hpow := Real.rpow_le_rpow_of_nonpos hbase hcurve (by norm_num : -(1/2:ℝ) ≤ 0)
  have hcomp : (c0*V^(4*n^2/(6*n-1)))^(-(1/2:ℝ)) =
      c0^(-(1/2:ℝ))*V^(-(4*n^2/(6*n-1))/2) := by
    rw [Real.mul_rpow hc.le (Real.rpow_nonneg hV.le _),← Real.rpow_mul hV.le]
    congr 2
    ring
  rw [hcomp] at hpow
  calc _ ≤ V^(n-3)*(2*W^(-(1/2:ℝ))) := mul_le_mul_of_nonneg_left hinner (by positivity)
       _ ≤ V^(n-3)*(2*(c0^(-(1/2:ℝ))*V^(-(4*n^2/(6*n-1))/2))) := by gcongr
       _ = (2*c0^(-(1/2:ℝ)))*(V^(n-3)*V^(-(4*n^2/(6*n-1))/2)) := by ring
       _ = (2*c0^(-(1/2:ℝ)))*V^(h4RiiBeta n) := by
         rw [← Real.rpow_add hV]
         congr 2
         simpa only [neg_div,sub_eq_add_neg] using h4Rii_beta_identity hn

end CriticalCollapse.Upg277
