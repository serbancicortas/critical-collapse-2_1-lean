module

public import CriticalCollapse.Proofs.Rrx294.ParameterCurve
public import CriticalCollapse.Proofs.Rrx294.SmallCutoff
public import CriticalCollapse.Proofs.Rrx294.SumComparisons
public import CriticalCollapse.Proofs.Rrx294.StripPointwise

@[expose] public section
namespace CriticalCollapse.Rrx294
open Set Elem NCData Riabc272

/-- Graph node RR-P, P5(i): uniform
positive seam coefficients and one epsilon threshold give the source V-epsilon
comparison and ensure the whole second strip has outgoing width at most one. -/
theorem rrP_uniformVSeam {n : ℕ} {Λ : ℝ} (hn : 4 ≤ n) (hΛ : Λ < 0) :
    ∃ L > 0, ∃ H > 0, ∃ epsB > 0, epsB ≤ 1/16 ∧
      ∀ c eps : ℝ, c^2 = (2*(n : ℝ)-1)/(2*(n : ℝ)) → 0 < eps → eps ≤ epsB →
      L * |uEps eps| ^ (((cEps c eps)^2+2)/(2*(n : ℝ))) ≤ |epsilonVSeam n c Λ eps| ∧
      |epsilonVSeam n c Λ eps| ≤ H * |uEps eps| ^ (((cEps c eps)^2+2)/(2*(n : ℝ))) ∧
      |epsilonVSeam n c Λ eps| ≤ 1 := by
  have hnpos : 0 < (n : ℝ) := by positivity
  have hq : 0 < 1/(2*(n : ℝ)) := by positivity
  obtain ⟨Klo,hKlo,Khi,hKhi,hK⟩ := rrP_uniformCurveCoefficient hn hΛ
  let L := Klo ^ (1/(2*(n : ℝ)))
  let H := Khi ^ (1/(2*(n : ℝ)))
  have hL : 0 < L := Real.rpow_pos_of_pos hKlo _
  have hH : 0 < H := Real.rpow_pos_of_pos hKhi _
  obtain ⟨eps0,heps0,hsmall⟩ := rrP_cutoffPower_threshold (show 0 < 11/(8*(n : ℝ)) by positivity)
  let epsB := min eps0 (min (1/16 : ℝ) (1/H))
  have hepsB : 0 < epsB := lt_min heps0 (lt_min (by norm_num) (one_div_pos.mpr hH))
  refine ⟨L,hL,H,hH,epsB,hepsB,(min_le_right _ _).trans (min_le_left _ _),?_⟩
  intro c eps hc he0 he1
  have he16 : eps ≤ 1/16 := he1.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hp := Ria279.r63b3srcClipped_epsParameters8 hn hΛ hc he0.le he16
  have hpar := (riaBc_campaign_compact (by omega : 2 ≤ n) hΛ).2 hp
  have hce : cEps c eps ≠ 0 := by intro hh; rw [hh] at hpar; norm_num at hpar
  have hf := rrP_epsilonVSeam_formula (n := n) hΛ hce
  obtain ⟨hk0,hk1⟩ := hK c eps hc he0.le he16
  have hlo : L ≤ (curveCoeffEps c Λ eps) ^ (1/(2*(n : ℝ))) :=
    Real.rpow_le_rpow hKlo.le hk0 hq.le
  have hhi : (curveCoeffEps c Λ eps) ^ (1/(2*(n : ℝ))) ≤ H :=
    Real.rpow_le_rpow (hKlo.le.trans hk0) hk1 hq.le
  have hlower := mul_le_mul_of_nonneg_right hlo
    (Real.rpow_nonneg (abs_nonneg (uEps eps)) (((cEps c eps)^2+2)/(2*(n : ℝ))))
  have hupper := mul_le_mul_of_nonneg_right hhi
    (Real.rpow_nonneg (abs_nonneg (uEps eps)) (((cEps c eps)^2+2)/(2*(n : ℝ))))
  rw [← hf] at hlower hupper
  refine ⟨hlower,hupper,?_⟩
  have hT : 0 < |uEps eps| := abs_pos.mpr (uEps_neg he0).ne
  have hT1 : |uEps eps| ≤ 1 := by
    rw [abs_uEps]
    exact Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (neg_nonpos.mpr (by positivity))
  have hexp : 11/(8*(n : ℝ)) ≤ ((cEps c eps)^2+2)/(2*(n : ℝ)) := by
    rw [show 11/(8*(n : ℝ)) = (11/4)/(2*(n : ℝ)) by ring]
    exact div_le_div_of_nonneg_right (by linarith [hpar.1]) (by positivity)
  have htβ : |uEps eps| ^ (((cEps c eps)^2+2)/(2*(n : ℝ))) ≤ eps :=
    (Real.rpow_le_rpow_of_exponent_ge hT hT1 hexp).trans
      (hsmall eps he0 (he1.trans (min_le_left _ _)))
  have heH : eps ≤ 1/H := he1.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hHeps : H*eps ≤ 1 := by
    have hh := mul_le_mul_of_nonneg_left heH hH.le
    simpa only [one_div, mul_inv_cancel₀ hH.ne'] using hh
  exact hupper.trans ((mul_le_mul_of_nonneg_left htβ hH.le).trans hHeps)

/-- Graph node P:region-ii-epsilon-part-2-proposition#parameter-comparabilities
(arXiv v1 L.2703-2710): all four source parameter-comparison clauses, with
one constant and one epsilon threshold chosen before c, uIn, epsilon or the
strip point. The curve is the actual NCData curve and V=0 is included. -/
theorem regionIIEpsilonPart2_parameterComparabilities {n : ℕ} {Λ : ℝ}
    (hn : 4 ≤ n) (hΛ : Λ < 0) :
    ∃ C > 0, ∃ epsB > 0, epsB ≤ 1/16 ∧
      ∀ c eps : ℝ, c^2 = (2*(n : ℝ)-1)/(2*(n : ℝ)) → 0 < eps → eps ≤ epsB →
      (C⁻¹ * |uEps eps| ^ (((cEps c eps)^2+2)/(2*(n : ℝ))) ≤ |epsilonVSeam n c Λ eps| ∧
       |epsilonVSeam n c Λ eps| ≤ C * |uEps eps| ^ (((cEps c eps)^2+2)/(2*(n : ℝ)))) ∧
      ∀ uIn : ℝ, -1 ≤ uIn → uIn < 0 →
      ∀ p ∈ strip2 uIn (uEps eps) (epsilonVSeam n c Λ eps),
        eps * |Real.log (|p.1|)| ≤ Real.log 2 ∧
        (∀ z : ℝ, (2 : ℝ)^(-|z|) ≤ |p.1|^(z*eps) ∧ |p.1|^(z*eps) ≤ (2 : ℝ)^|z|) ∧
        C⁻¹ * (|p.1|^(c^2+2) + |p.2|^(2*(n : ℝ)-1)) ≤
          |p.1|^((cEps c eps)^2+2) + |p.2|^((2*(n : ℝ)-1)*(1-eps)^2) ∧
        |p.1|^((cEps c eps)^2+2) + |p.2|^((2*(n : ℝ)-1)*(1-eps)^2) ≤
          C * (|p.1|^(c^2+2) + |p.2|^(2*(n : ℝ)-1)) := by
  obtain ⟨L,hL,H,hH,epsB,heB,he16,hseam⟩ := rrP_uniformVSeam hn hΛ
  let C := max (68 : ℝ) (max H L⁻¹)
  have hC68 : 68 ≤ C := le_max_left _ _
  have hHC : H ≤ C := (le_max_left _ _).trans (le_max_right _ _)
  have hLC : L⁻¹ ≤ C := (le_max_right _ _).trans (le_max_right _ _)
  have hC : 0 < C := by linarith
  have hCiL : C⁻¹ ≤ L := by
    rw [← one_div]
    rw [div_le_iff₀ hC]
    have hh := mul_le_mul_of_nonneg_left hLC hL.le
    rw [mul_inv_cancel₀ hL.ne'] at hh
    exact hh
  refine ⟨C,hC,epsB,heB,he16,?_⟩
  intro c eps hc he0 he1
  obtain ⟨hvlo,hvhi,hv1⟩ := hseam c eps hc he0 he1
  constructor
  · exact ⟨(mul_le_mul_of_nonneg_right hCiL (by positivity)).trans hvlo,
      hvhi.trans (mul_le_mul_of_nonneg_right hHC (by positivity))⟩
  intro uIn hu0 _hu1 p hp
  have hp0 : p.1 < 0 := hp.2.1.trans_lt (uEps_neg he0)
  have hUcut : |uEps eps| ≤ |p.1| := by
    rw [abs_of_neg (uEps_neg he0),abs_of_neg hp0]
    linarith [hp.2.1]
  have hU1 : |p.1| ≤ 1 := by rw [abs_of_neg hp0]; linarith [hp.1]
  have hW1 : |p.2| ≤ 1 := by
    have hh : |p.2| ≤ |epsilonVSeam n c Λ eps| := by
      have hepsV : epsilonVSeam n c Λ eps ≤ 0 := by
        unfold epsilonVSeam
        exact neg_nonpos.mpr (Real.rpow_nonneg (abs_nonneg _) _)
      rw [abs_of_nonpos hp.2.2.2,abs_of_nonpos hepsV]
      linarith [hp.2.2.1]
    exact hh.trans hv1
  have hnR : (4 : ℝ) ≤ n := by exact_mod_cast hn
  have hc1 : c^2 ≤ 1 := by rw [hc]; apply (div_le_iff₀ (by positivity)).2; linarith
  have hsum := rrP_weightSums (sq_nonneg c) hc1 he0 (he1.trans he16) hUcut hU1
    (abs_nonneg p.2) hW1 (show 0 < 2*(n : ℝ)-1 by linarith)
  have hCi1 : C⁻¹ ≤ 1 := (inv_le_one₀ hC).2 (by linarith)
  refine ⟨rrP_logWidth he0 hUcut hU1, rrP_powerWidth he0 hUcut hU1, ?_, ?_⟩
  · exact (mul_le_mul_of_nonneg_right hCi1 (by positivity)).trans (by simpa using hsum.1)
  · exact hsum.2.trans (mul_le_mul_of_nonneg_right hC68 (by positivity))

end CriticalCollapse.Rrx294
