module

public import CriticalCollapse.Proofs.Upg277.H4RiiCertificate
public import CriticalCollapse.Proofs.Upg277.H4RiiPowers

@[expose] public section
namespace CriticalCollapse.Upg277
open Set MeasureTheory

/-- Graph node H4-RII#exponent-bookkeeping:
every source monomial has nonnegative V exponent before integration and
nonpositive C-curve exponent, so its lower comparability bound suffices. -/
theorem h4Rii_monomial_low_exponents {n : ℝ} (hn : 4 ≤ n) :
    ∀ m ∈ h4RiiMonomials n, 0 ≤ m.2.1 ∧ m.2.2 ≤ 0 := by
  intro m hm
  simp only [h4RiiMonomials,List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals constructor <;> nlinarith only [hn]

/-- Graph node H4-RII#exponent-bookkeeping:
the distinguished source triple has integrated exponent beta(n). -/
theorem h4Rii_worst_exponent {n : ℝ} (hn : 4 ≤ n) :
    h4RiiIntegratedExponent n (-(3/2),n-3,0)=h4RiiBeta n := by
  calc _ = n-3-(4*n^2/(6*n-1))/2 := by
         dsimp only [h4RiiIntegratedExponent]
         norm_num
         ring
       _ = h4RiiBeta n := h4Rii_beta_identity hn

/-- Graph node H4-RII#exponent-bookkeeping:
all source integrated exponents dominate min(0,beta(n)), for real n>=4. -/
theorem h4Rii_exponent_lower_bound {n : ℝ} (hn : 4 ≤ n)
    {m : ℝ × ℝ × ℝ} (hm : m ∈ h4RiiMonomials n) :
    min (0:ℝ) (h4RiiBeta n) ≤ h4RiiIntegratedExponent n m := by
  rcases (h4Rii_monomials_certificate hn m hm).2 with he | he
  · exact (min_le_left _ _).trans he
  · subst m
    rw [h4Rii_worst_exponent hn]
    exact min_le_right _ _

/-- Graph node H4-RII#exponent-bookkeeping, individual source monomial
: its integration coefficient is fixed before
U,W,V. The fixed-u factor is exactly the upper-end power U^(a+1), or
one for the lower-end branch. This is a numerical integral estimate. -/
theorem h4Rii_monomial_integral_bound {n : ℝ} (hn : 4 ≤ n)
    {m : ℝ × ℝ × ℝ} (hm : m ∈ h4RiiMonomials n) {c0 : ℝ} (hc0 : 0 < c0) :
    ∃ C : ℝ, 0 < C ∧ ∀ U W V : ℝ, 0 < V → V ≤ 1 →
      c0*V^(4*n^2/(6*n-1)) ≤ W → W ≤ U →
      V^m.2.1*W^m.2.2*(∫ x in W..U, x^m.1) ≤
        C*(if 0 < m.1+1 then U^(m.1+1) else 1)*V^(min (0:ℝ) (h4RiiBeta n)) := by
  have hc := (h4Rii_monomial_low_exponents hn m hm).2
  have hne := (h4Rii_monomials_certificate hn m hm).1
  have he := h4Rii_exponent_lower_bound hn hm
  by_cases ha : 0 < m.1+1
  · let C := c0^m.2.2/(m.1+1)
    have hC : 0 < C := div_pos (Real.rpow_pos_of_pos hc0 _) ha
    refine ⟨C,hC,?_⟩
    intro U W V hV hV1 hcurve hWU
    have hU : 0 < U := (show 0 < c0*V^(4*n^2/(6*n-1)) by positivity).trans_le (hcurve.trans hWU)
    have hraw := h4Rii_positive_monomial_bound m.1 m.2.1 m.2.2 (4*n^2/(6*n-1)) c0
      (by linarith only [ha]) hc hc0 U W V hV hcurve hWU
    have hpow := Real.rpow_le_rpow_of_exponent_ge hV hV1 he
    simp only [h4RiiIntegratedExponent,ha,ite_true] at hpow
    simp only [ha,ite_true]
    exact hraw.trans (mul_le_mul_of_nonneg_left hpow (by positivity))
  · have ha' : m.1+1 < 0 := by
      by_contra h
      exact hne (le_antisymm (le_of_not_gt ha) (le_of_not_gt h))
    let C := c0^(m.2.2+m.1+1)/(-m.1-1)
    have hC : 0 < C := div_pos (Real.rpow_pos_of_pos hc0 _) (by linarith only [ha'])
    refine ⟨C,hC,?_⟩
    intro U W V hV hV1 hcurve hWU
    have hraw := h4Rii_negative_monomial_bound m.1 m.2.1 m.2.2 (4*n^2/(6*n-1)) c0
      (by linarith only [ha']) hc hc0 U W V hV hcurve hWU
    have hpow := Real.rpow_le_rpow_of_exponent_ge hV hV1 he
    simp only [h4RiiIntegratedExponent,ha,ite_false] at hpow
    simp only [ha,ite_false,mul_one]
    exact hraw.trans (mul_le_mul_of_nonneg_left hpow hC.le)

/-- Graph node H4-RII#exponent-bookkeeping, the source separated bound
(61–67): a non-worst monomial is bounded by its
fixed-u power, and the exceptional monomial is bounded by V^beta(n).
The coefficient is fixed before U,W,V. -/
theorem h4Rii_monomial_bookkeeping_bound {n : ℝ} (hn : 4 ≤ n)
    {m : ℝ × ℝ × ℝ} (hm : m ∈ h4RiiMonomials n) {c0 : ℝ} (hc0 : 0 < c0) :
    ∃ C : ℝ, 0 < C ∧ ∀ U W V : ℝ, 0 < V → V ≤ 1 →
      c0*V^(4*n^2/(6*n-1)) ≤ W → W ≤ U →
      V^m.2.1*W^m.2.2*(∫ x in W..U, x^m.1) ≤
        C*((if 0 < m.1+1 then U^(m.1+1) else 1)+V^(h4RiiBeta n)) := by
  have hcert := h4Rii_monomials_certificate hn m hm
  by_cases hrow : m=(-(3/2),n-3,0)
  · subst m
    refine ⟨2*c0^(-(1/2:ℝ)),by positivity,?_⟩
    intro U W V hV _ hcurve hWU
    have hh := h4Rii_worst_monomial_bound n c0 hn hc0 U W V hV hcurve hWU
    norm_num only [show ¬ ((0:ℝ) < -(3/2)+1) by norm_num,ite_false,Real.rpow_zero,mul_one]
    exact hh.trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) (by positivity))
  have he : 0 ≤ h4RiiIntegratedExponent n m := hcert.2.resolve_right hrow
  have hc := (h4Rii_monomial_low_exponents hn m hm).2
  by_cases ha : 0 < m.1+1
  · let C := c0^m.2.2/(m.1+1)
    have hC : 0 < C := div_pos (Real.rpow_pos_of_pos hc0 _) ha
    refine ⟨C,hC,?_⟩
    intro U W V hV hV1 hcurve hWU
    have hU : 0 < U := (show 0 < c0*V^(4*n^2/(6*n-1)) by positivity).trans_le (hcurve.trans hWU)
    have hraw := h4Rii_positive_monomial_bound m.1 m.2.1 m.2.2 (4*n^2/(6*n-1)) c0
      (by linarith only [ha]) hc hc0 U W V hV hcurve hWU
    have hp := Real.rpow_le_one hV.le hV1 he
    simp only [h4RiiIntegratedExponent,ha,ite_true] at hp
    simp only [ha,ite_true]
    calc _ ≤ C*U^(m.1+1) := hraw.trans (by simpa only [mul_one] using mul_le_mul_of_nonneg_left hp (by positivity))
         _ ≤ C*(U^(m.1+1)+V^(h4RiiBeta n)) := mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity)) hC.le
  · have ha' : m.1+1 < 0 := by
      by_contra h
      exact hcert.1 (le_antisymm (le_of_not_gt ha) (le_of_not_gt h))
    let C := c0^(m.2.2+m.1+1)/(-m.1-1)
    have hC : 0 < C := div_pos (Real.rpow_pos_of_pos hc0 _) (by linarith only [ha'])
    refine ⟨C,hC,?_⟩
    intro U W V hV hV1 hcurve hWU
    have hraw := h4Rii_negative_monomial_bound m.1 m.2.1 m.2.2 (4*n^2/(6*n-1)) c0
      (by linarith only [ha']) hc hc0 U W V hV hcurve hWU
    have hp := Real.rpow_le_one hV.le hV1 he
    simp only [h4RiiIntegratedExponent,ha,ite_false] at hp
    simp only [ha,ite_false]
    calc _ ≤ C := hraw.trans (by simpa only [mul_one] using mul_le_mul_of_nonneg_left hp hC.le)
         _ ≤ C*(1+V^(h4RiiBeta n)) := by
           simpa only [mul_one] using mul_le_mul_of_nonneg_left (show (1:ℝ) ≤ 1+V^(h4RiiBeta n) from le_add_of_nonneg_right (by positivity)) hC.le

/-- Graph node H4-RII#exponent-bookkeeping, complete numerical monomial sum
(52–67): one C(n,c0), before U,W,V, bounds the
integrated sum of all48 distinct source monomials by C*(K(U)+V^beta(n)).
K(U) is displayed as the finite sum of the source upper-end powers and
constant lower-end terms. The remaining PDE obligation is to produce
the commuted source's monomial majorant from the physical Region II bounds. -/
theorem h4Rii_monomial_sum_bound (n c0 : ℝ) (hn : 4 ≤ n) (hc0 : 0 < c0) :
    ∃ C : ℝ, 0 < C ∧ ∀ U W V : ℝ, 0 < V → V ≤ 1 →
      c0*V^(4*n^2/(6*n-1)) ≤ W → W ≤ U →
      ((h4RiiMonomials n).map (fun m => V^m.2.1*W^m.2.2*(∫ x in W..U, x^m.1))).sum ≤
        C*(((h4RiiMonomials n).map (fun m => if 0 < m.1+1 then U^(m.1+1) else 1)).sum+
          V^(h4RiiBeta n)) := by
  classical
  let L := h4RiiMonomials n
  let coeff := fun m : ℝ × ℝ × ℝ => if hm : m ∈ L then
    Classical.choose (h4Rii_monomial_bookkeeping_bound hn hm hc0) else 0
  have hcf (m : ℝ × ℝ × ℝ) (hm : m ∈ L) :
      0 < coeff m ∧ ∀ U W V : ℝ, 0 < V → V ≤ 1 →
      c0*V^(4*n^2/(6*n-1)) ≤ W → W ≤ U →
      V^m.2.1*W^m.2.2*(∫ x in W..U, x^m.1) ≤
        coeff m*((if 0 < m.1+1 then U^(m.1+1) else 1)+V^(h4RiiBeta n)) := by
    simpa [coeff,hm] using Classical.choose_spec (h4Rii_monomial_bookkeeping_bound hn hm hc0)
  have hcoeff : ∀ x ∈ L.map coeff, 0 ≤ x := by
    intro x hx
    obtain ⟨m,hm,rfl⟩ := List.mem_map.mp hx
    exact (hcf m hm).1.le
  have hsum : 0 ≤ (L.map coeff).sum := List.sum_nonneg hcoeff
  let C := 1+(L.map coeff).sum
  have hC : 0 < C := by dsimp [C]; linarith only [hsum]
  have hcC (m : ℝ × ℝ × ℝ) (hm : m ∈ L) : coeff m ≤ C :=
    (List.single_le_sum hcoeff _ (List.mem_map.mpr ⟨m,hm,rfl⟩)).trans (by dsimp [C]; linarith)
  refine ⟨49*C,by positivity,?_⟩
  intro U W V hV hV1 hcurve hWU
  have hU : 0 < U := (show 0 < c0*V^(4*n^2/(6*n-1)) by positivity).trans_le (hcurve.trans hWU)
  let F := fun m : ℝ × ℝ × ℝ => if 0 < m.1+1 then U^(m.1+1) else 1
  have hF (m : ℝ × ℝ × ℝ) : 0 ≤ F m := by dsimp [F]; split_ifs <;> positivity
  have hv : 0 ≤ V^(h4RiiBeta n) := by positivity
  have hK : 0 ≤ (L.map F).sum := List.sum_nonneg (fun x hx => by
    obtain ⟨m,_,rfl⟩ := List.mem_map.mp hx
    exact hF m)
  have hpoint (m : ℝ × ℝ × ℝ) (hm : m ∈ L) :
      V^m.2.1*W^m.2.2*(∫ x in W..U, x^m.1) ≤ C*(F m+V^(h4RiiBeta n)) :=
    ((hcf m hm).2 U W V hV hV1 hcurve hWU).trans
      (mul_le_mul_of_nonneg_right (hcC m hm) (add_nonneg (hF m) hv))
  have hlen : L.length=48 := rfl
  calc _ ≤ (L.map (fun m => C*(F m+V^(h4RiiBeta n)))).sum := List.sum_le_sum hpoint
       _ = C*((L.map F).sum+(L.length:ℝ)*V^(h4RiiBeta n)) := by
         rw [List.sum_map_mul_left,List.sum_map_add]
         simp only [List.map_const',List.sum_replicate,nsmul_eq_mul]
       _ = C*((L.map F).sum+48*V^(h4RiiBeta n)) := by rw [hlen]; norm_num
       _ ≤ C*(49*((L.map F).sum+V^(h4RiiBeta n))) :=
         mul_le_mul_of_nonneg_left (by nlinarith only [hK,hv]) hC.le
       _ = (49*C)*((L.map F).sum+V^(h4RiiBeta n)) := by ring

end CriticalCollapse.Upg277
