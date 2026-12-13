module

public import CriticalCollapse.Proofs.RiEps.EpsilonGeometry
public import CriticalCollapse.Proofs.RiEps.DomainRegularity

@[expose] public section
namespace CriticalCollapse.RiEps
open Set NCData Elem

/-- Graph nodes RIE-B01/RIE-BC3 (RIEPS-CLOSE §1.3 and §5): a single
positive cone threshold gives the strict curve ordering needed for the
actual compact Bondi chart, uniformly over both signs of c and epsilon.
The source epsilon_1 condition gives the strict upper-u endpoint. -/
theorem epsilonRegion_uniform_order {n : ℕ} {Lambda : ℝ}
    (hn : 4 ≤ n) (hLambda : Lambda < 0) :
    ∃ U ∈ Ioc (0 : ℝ) (1/2), ∀ c : ℝ,
      c^2 = (2*(n : ℝ)-1)/(2*(n : ℝ)) →
      ∀ uIn ∈ Ico (-U) (0 : ℝ),
      ∀ eps ∈ Ioo (0 : ℝ) (min (1/16) (eps1 uIn)),
      uIn < uEps eps ∧
      (∀ u ∈ Icc uIn (uEps eps), u < vCurveEps c Lambda eps u) ∧
      regionIEps uIn (uEps eps) c Lambda eps ⊆
        closure (interior (regionIEps uIn (uEps eps) c Lambda eps)) := by
  obtain ⟨Klo,_hKlo,Khi,hKhi,HK⟩ := epsilonCurveCoefficient_bounds hn hLambda
  let U := min (1/2) (1/(2*(1+Khi)))
  have hU : 0 < U := lt_min (by norm_num) (by positivity)
  have hUhalf : U ≤ 1/2 := min_le_left _ _
  refine ⟨U,⟨hU,hUhalf⟩,?_⟩
  intro c hc uIn huIn eps heps
  have he0 := heps.1
  have he16 : eps ≤ 1/16 := (heps.2.trans_le (min_le_left _ _)).le
  have huIn1 : -1 < uIn := by linarith only [huIn.1,hUhalf]
  have huTop : uIn < uEps eps :=
    ((bn01_between_iff huIn.2 huIn1 he0).2
      (heps.2.trans_le (min_le_right _ _))).1
  have hc0 : c ≠ 0 := by
    have hnR : (4 : ℝ) ≤ n := by exact_mod_cast hn
    intro h
    rw [h] at hc
    have hd : 0 < (2*(n : ℝ)-1)/(2*(n : ℝ)) := div_pos (by linarith) (by positivity)
    norm_num at hc
    linarith only [hc,hd]
  have hce : cEps c eps ≠ 0 := mul_ne_zero (by linarith only [he16]) hc0
  have hK := (HK c eps hc he0.le he16).2
  have hwidth : ∀ u ∈ Icc uIn (uEps eps), u < vCurveEps c Lambda eps u := by
    intro u hu
    have hu0 : u < 0 := hu.2.trans_lt (uEps_neg he0)
    have ha : 0 < |u| := abs_pos.mpr hu0.ne
    have haU : |u| ≤ U := by rw [abs_of_neg hu0]; linarith only [hu.1,huIn.1]
    have ha1 : |u| ≤ 1 := haU.trans (hUhalf.trans (by norm_num))
    have hexp : (1 : ℝ) ≤ (cEps c eps)^2+1 := by nlinarith only [sq_nonneg (cEps c eps)]
    have hw : |u|^((cEps c eps)^2+1) ≤ |u| := by
      simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge ha ha1 hexp
    have hKU : Khi*U ≤ 1/2 := by
      have hle : U ≤ 1/(2*(1+Khi)) := min_le_right _ _
      have hp : 0 < 2*(1+Khi) := by positivity
      have hm := (le_div_iff₀ hp).mp hle
      nlinarith only [hm,mul_nonneg hU.le (by norm_num : (0 : ℝ) ≤ 2)]
    have hprod : curveCoeffEps c Lambda eps * |u|^((cEps c eps)^2+1) < 1 := by
      calc
        _ ≤ Khi*U := mul_le_mul hK (hw.trans haU) (by positivity) hKhi.le
        _ ≤ 1/2 := hKU
        _ < 1 := by norm_num
    have hratio : alphaEps c eps/(cEps c eps)^2 = (cEps c eps)^2+1 := by
      unfold alphaEps
      field_simp
    have hcurve : vCurveEps c Lambda eps u =
        -(curveCoeffEps c Lambda eps * |u|^((cEps c eps)^2+2)) := by
      unfold vCurveEps curveCoeffEps
      rw [hratio,show 1+((cEps c eps)^2+1) = (cEps c eps)^2+2 by ring]
      ring
    have hsplit : |u|^((cEps c eps)^2+2) = |u|^((cEps c eps)^2+1)*|u| := by
      conv_rhs => arg 2; rw [← Real.rpow_one |u|]
      rw [← Real.rpow_add ha]
      congr 1
      ring
    rw [hcurve,hsplit,abs_of_neg hu0]
    have hm := mul_lt_mul_of_pos_right hprod ha
    rw [abs_of_neg hu0] at hm
    nlinarith only [hm]
  exact ⟨huTop,hwidth,epsilonRegion_subset_closure_interior huTop hwidth⟩

end CriticalCollapse.RiEps
