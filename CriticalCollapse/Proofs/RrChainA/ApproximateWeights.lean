module

public import CriticalCollapse.Proofs.RrChainA.Parameters

@[expose] public section
namespace CriticalCollapse.RrChainA
open Elem NCData Rrx294 Set GammaCe

/-- Graph node P:region-ii-epsilon-part-2-proposition#approximate-solution-strip
(arXiv v1 L.2722–2725): a nonnegative two-term weight and its concave power
are comparable with absolute constants, including a vanishing summand. -/
theorem approximateSolutionStrip_concaveSum {x y q : ℝ}
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hq : 0 ≤ q) (hq1 : q ≤ 1) :
    (x^q+y^q)/2 ≤ (x+y)^q ∧ (x+y)^q ≤ 2*(x^q+y^q) := by
  have hxp : 0 ≤ x^q := Real.rpow_nonneg hx _
  have hyp : 0 ≤ y^q := Real.rpow_nonneg hy _
  constructor
  · have h1 := Real.rpow_le_rpow hx (show x ≤ x+y by linarith) hq
    have h2 := Real.rpow_le_rpow hy (show y ≤ x+y by linarith) hq
    linarith
  · have htwo : (2 : ℝ)^q ≤ 2 := by
      simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hq1
    rcases le_total x y with hxy | hyx
    · have hh := Real.rpow_le_rpow (add_nonneg hx hy) (show x+y ≤ 2*y by linarith) hq
      rw [Real.mul_rpow (by norm_num) hy] at hh
      nlinarith [mul_le_mul_of_nonneg_right htwo hyp]
    · have hh := Real.rpow_le_rpow (add_nonneg hx hy) (show x+y ≤ 2*x by linarith) hq
      rw [Real.mul_rpow (by norm_num) hx] at hh
      nlinarith [mul_le_mul_of_nonneg_right htwo hxp]

/-- Graph node P:region-ii-epsilon-part-2-proposition#approximate-solution-strip
(arXiv v1 L.2722–2725): the source G-power identity and the literal cutoff
normalization convert a background outgoing weight into the perturbed
reciprocal-gamma weight, with constants independent of epsilon and including
V=0. This is an analytic weight implication, not a full C0 predecessor. -/
theorem approximateSolutionStrip_outgoingGammaWeight {eps c A G B : ℝ}
    (heps : 0 < eps) (heps1 : eps ≤ 1/16) (hA : 1 ≤ A) (hB : 0 ≤ B)
    (hlo : A⁻¹*(|uEps eps|^(c^2+2)+B) ≤ G)
    (hhi : G ≤ 2*A*(|uEps eps|^(c^2+2)+B)) :
    (32*A)⁻¹*(|uEps eps|^((cEps c eps)^2+2)+B^((1-eps)^2)) ≤
      G^((1-eps)^2)/2 ∧
    G^((1-eps)^2)/2 ≤
      32*A*(|uEps eps|^((cEps c eps)^2+2)+B^((1-eps)^2)) := by
  let q := (1-eps)^2
  let t := |uEps eps|^(c^2+2)
  let tE := |uEps eps|^((cEps c eps)^2+2)
  have hAp : 0 < A := lt_of_lt_of_le (by norm_num) hA
  have hq : 0 ≤ q := sq_nonneg _
  have hq1 : q ≤ 1 := by dsimp [q]; nlinarith
  have ht : 0 < t := Real.rpow_pos_of_pos (abs_pos.mpr (uEps_neg heps).ne) _
  have htE : 0 ≤ tE := Real.rpow_nonneg (abs_nonneg _) _
  have htb : 0 ≤ t+B := by positivity
  have hsum := approximateSolutionStrip_concaveSum ht.le hB hq hq1
  have hcut := (rr651_cutoffFactor (c := c) heps (show eps ≤ 1 by linarith)).2
  have hAi : 0 < A⁻¹ := inv_pos.mpr hAp
  have hAi1 : A⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hA
  have hcoeflo : A⁻¹ ≤ (A⁻¹)^q := by
    simpa using Real.rpow_le_rpow_of_exponent_ge hAi hAi1 hq1
  have hcoefhi : (2*A)^q ≤ 2*A := by
    simpa using Real.rpow_le_rpow_of_exponent_le (show 1 ≤ 2*A by linarith) hq1
  have hlow := Real.rpow_le_rpow (mul_nonneg hAi.le htb) hlo hq
  rw [Real.mul_rpow hAi.le htb] at hlow
  have hG : 0 ≤ G := (mul_nonneg hAi.le htb).trans hlo
  have hhigh := Real.rpow_le_rpow hG hhi hq
  rw [Real.mul_rpow (show 0 ≤ 2*A by positivity) htb] at hhigh
  have hBq : 0 ≤ B^q := Real.rpow_nonneg hB _
  have hsumq : 0 ≤ (t+B)^q := Real.rpow_nonneg htb _
  have hlow1 := mul_le_mul_of_nonneg_right hcoeflo hsumq
  have hlow2 := mul_le_mul_of_nonneg_left hsum.1 hAi.le
  have hhigh1 := mul_le_mul_of_nonneg_right hcoefhi hsumq
  have hhigh2 := mul_le_mul_of_nonneg_left hsum.2 (show 0 ≤ 2*A by positivity)
  constructor
  · have hh : (tE+B^q)/(32*A) ≤ A⁻¹*((t^q+B^q)/2)/2 := by
      rw [div_eq_mul_inv,show (32*A)⁻¹ = A⁻¹/32 by field_simp]
      have htt : tE ≤ t^q := by linarith only [hcut.1,htE]
      nlinarith [mul_le_mul_of_nonneg_left htt hAi.le,
        mul_nonneg hAi.le hBq,mul_nonneg hAi.le htE]
    have hf := hh.trans (show A⁻¹*((t^q+B^q)/2)/2 ≤ G^q/2 by linarith)
    simpa only [div_eq_mul_inv,mul_comm] using hf
  · have htt : t^q ≤ 16*tE := hcut.2
    have hh := mul_le_mul_of_nonneg_left htt hAp.le
    nlinarith [mul_nonneg hAp.le hBq]

/-- Graph node P:region-ii-epsilon-part-2-proposition#approximate-solution-strip
(arXiv v1 L.2722–2725): the reciprocal-gamma and unchanged radius comparisons
use one common coefficient; neither a cone nor epsilon enters that coefficient. -/
theorem approximateSolutionStrip_commonOutgoingCoefficient {A N d W Wbg : ℝ}
    (hA : 1 ≤ A) (hWbg : 0 ≤ Wbg)
    (hW : Wbg ≤ W) (hW68 : W ≤ 68*Wbg)
    (hNlo : (32*A)⁻¹*W ≤ N) (hNhi : N ≤ 32*A*W)
    (hdlo : A⁻¹*Wbg ≤ d) (hdhi : d ≤ A*Wbg) :
    (4096*A^2)⁻¹*W ≤ N ∧ N ≤ (4096*A^2)*W ∧
    (4096*A^2)⁻¹*N ≤ d ∧ d ≤ (4096*A^2)*N := by
  have hAp : 0 < A := lt_of_lt_of_le (by norm_num) hA
  have hWp : 0 ≤ W := hWbg.trans hW
  have hNp : 0 ≤ N := (mul_nonneg (by positivity) hWp).trans hNlo
  have hdp : 0 ≤ d := (mul_nonneg (by positivity) hWbg).trans hdlo
  have hNW : W ≤ 32*A*N := by
    have hh : W/(32*A) ≤ N := by simpa only [div_eq_mul_inv,mul_comm] using hNlo
    simpa only [mul_comm] using (div_le_iff₀ (by positivity : 0 < 32*A)).mp hh
  have hWbd : Wbg ≤ A*d := by
    have hh : Wbg/A ≤ d := by simpa only [div_eq_mul_inv,mul_comm] using hdlo
    simpa only [mul_comm] using (div_le_iff₀ hAp).mp hh
  have hcoef : 32*A ≤ 4096*A^2 := by nlinarith [sq_nonneg (A-1)]
  refine ⟨?_,?_,?_,?_⟩
  · have hh : W ≤ 4096*A^2*N := hNW.trans (mul_le_mul_of_nonneg_right hcoef hNp)
    have hh' : W/(4096*A^2) ≤ N :=
      (div_le_iff₀ (by positivity)).mpr (by simpa only [mul_comm] using hh)
    simpa only [div_eq_mul_inv,mul_comm] using hh'
  · exact hNhi.trans (mul_le_mul_of_nonneg_right hcoef hWp)
  · have h1 : N ≤ 2176*A*Wbg := by nlinarith [mul_le_mul_of_nonneg_left hW68 (show 0 ≤ 32*A by positivity)]
    have h2 : N ≤ 2176*A^2*d := by
      have hh := mul_le_mul_of_nonneg_left hWbd (show 0 ≤ 2176*A by positivity)
      nlinarith only [h1,hh]
    have h3 : N ≤ 4096*A^2*d := by nlinarith [mul_nonneg (sq_nonneg A) hdp]
    have hh : N/(4096*A^2) ≤ d :=
      (div_le_iff₀ (by positivity)).mpr (by simpa only [mul_comm] using h3)
    simpa only [div_eq_mul_inv,mul_comm] using hh
  · have h1 : d ≤ A*W := hdhi.trans (mul_le_mul_of_nonneg_left hW hAp.le)
    have h2 : d ≤ 32*A^2*N := by
      have hh := mul_le_mul_of_nonneg_left hNW hAp.le
      nlinarith only [h1,hh]
    nlinarith [mul_nonneg (sq_nonneg A) hNp]

/-- Graph node P:region-ii-epsilon-part-2-proposition#approximate-solution-strip
(arXiv v1 L.2722–2725): all four outgoing weights for the actual source
quotient lapse and unchanged radius, including V=0. The explicit gamma
and radius weight premises are analytic inputs; the complete C0 predecessor
and the inherited admissibility conditions still have to supply them for
the source solution. -/
theorem approximateSolutionStrip_actualOutgoingWeights {n : ℕ}
    {eps c Λ VC vC V0 A : ℝ} (hn : 1 ≤ n) (hc : c^2 ≤ 1)
    (D : NonCollapsingInteriorData (uEps eps) eps Λ)
    (E : NonCollapsingExteriorData D vC VC V0)
    (heps : 0 < eps) (heps1 : eps ≤ 1/16) (hV0 : 0 ≤ V0)
    (hVC1 : |VC| ≤ 1) (hA : 1 ≤ A)
    (hGammaWeight : ∀ V ∈ Icc VC 0,
      A⁻¹*(|uEps eps|^(c^2+2)+|V|^(2*(n : ℝ)-1)) ≤
        2*|uEps eps|^(c^2)/(E.OmegaSq (uEps eps,V)/partialV E.domain E.radius (uEps eps,V)) ∧
      2*|uEps eps|^(c^2)/(E.OmegaSq (uEps eps,V)/partialV E.domain E.radius (uEps eps,V)) ≤
        2*A*(|uEps eps|^(c^2+2)+|V|^(2*(n : ℝ)-1)))
    (hRadiusWeight : ∀ V ∈ Icc VC 0,
      A⁻¹*(|uEps eps|^(c^2+2)+|V|^(2*(n : ℝ)-1)) ≤
        partialV E.domain E.radius (uEps eps,V) ∧
      partialV E.domain E.radius (uEps eps,V) ≤
        A*(|uEps eps|^(c^2+2)+|V|^(2*(n : ℝ)-1))) :
    let a := (cEps c eps)^2
    let m := (2*(n : ℝ)-1)*(1-eps)^2
    let C := 4096*A^2
    let gEnd := fun V => E.OmegaEpsSq (uEps eps,V)/
      partialV E.domainEps E.radiusEps (uEps eps,V)
    ∀ V ∈ Icc VC 0,
      C⁻¹*(|uEps eps|^(a+2)+|V|^m) ≤ |uEps eps|^a/gEnd V ∧
      |uEps eps|^a/gEnd V ≤ C*(|uEps eps|^(a+2)+|V|^m) ∧
      C⁻¹*(|uEps eps|^a/gEnd V) ≤ partialV E.domain E.radius (uEps eps,V) ∧
      partialV E.domain E.radius (uEps eps,V) ≤ C*(|uEps eps|^a/gEnd V) := by
  intro a m C gEnd V hV
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hV1 : |V| ≤ 1 := by
    rw [abs_of_nonpos hV.2]
    have hVC : -VC ≤ 1 := (neg_le_abs VC).trans hVC1
    linarith only [hV.1,hVC]
  have hU1 : |uEps eps| ≤ 1 := by
    rw [abs_uEps]
    exact Real.rpow_le_one_of_one_le_of_nonpos (by norm_num)
      (neg_nonpos.mpr (one_div_pos.mpr heps).le)
  have hsum := rrP_weightSums (sq_nonneg c) hc heps heps1 le_rfl hU1
    (abs_nonneg V) hV1 (show 0 < 2*(n : ℝ)-1 by linarith)
  have hG := approximateSolutionStrip_outgoingGammaWeight heps heps1 hA
    (Real.rpow_nonneg (abs_nonneg V) (2*(n : ℝ)-1))
    (hGammaWeight V hV).1 (hGammaWeight V hV).2
  rw [← Real.rpow_mul (abs_nonneg V)] at hG
  have hid := (rr651_actualQuotients (c := c) D E heps heps1 ⟨hV.1,hV.2.trans hV0⟩).1
  rw [← hid] at hG
  exact approximateSolutionStrip_commonOutgoingCoefficient hA
    (by positivity) hsum.1 hsum.2 hG.1 hG.2
    (hRadiusWeight V hV).1 (hRadiusWeight V hV).2

end CriticalCollapse.RrChainA
