module

public import CriticalCollapse.Proofs.MiscBGA.BackgroundRelative
public import CriticalCollapse.Proofs.Rrx294.Parameters
public import CriticalCollapse.Proofs.Ri211.Region

@[expose] public section
namespace CriticalCollapse.MiscBGA
open Set Filter Topology NCData

/-- Graph node BG-CEPS, Step 0: the actual
epsilon curve has uniform coefficients and lies between two fixed multiples
of the background monomial. The epsilon cap precedes every cone and point;
the logarithmic-width bound is proved using the prescribed u_epsilon. -/
theorem bgCeps_actualCurve (c Λ : ℝ) (hc : 7/8 ≤ c^2)
    (hc1 : c^2 < 1) (hΛ : Λ < 0) :
    ∃ e > 0, e ≤ 1/20 ∧ ∀ eps ∈ Ioc (0:ℝ) e,
      let K := (4:ℝ)^(zC c)*|Λ|^(1/c^2)
      K/2 ≤ curveCoeffEps c Λ eps ∧ curveCoeffEps c Λ eps ≤ 2*K ∧
      ∀ u : ℝ, u ≤ Elem.uEps eps → |u| ≤ 1 →
        vCurveEps c Λ eps u < 0 ∧
        K/2*|u|^(c^2+2) ≤ |vCurveEps c Λ eps u| ∧
        |vCurveEps c Λ eps u| ≤ 8*K*|u|^(c^2+2) := by
  let K := (4:ℝ)^(zC c)*|Λ|^(1/c^2)
  have hLp : 0 < |Λ| := abs_pos.mpr hΛ.ne
  have hK : 0 < K := by dsimp [K]; positivity
  have hc0 : c ≠ 0 := by intro h; rw [h] at hc; norm_num at hc
  have hc2 : c^2 ≠ 0 := pow_ne_zero 2 hc0
  have hL : |Λ| ≠ 0 := abs_ne_zero.mpr hΛ.ne
  have hcont : ContinuousAt (curveCoeffEps c Λ) 0 := by
    change ContinuousAt (fun eps : ℝ => curveCoeffEps c Λ eps) 0
    dsimp [curveCoeffEps,zEps,cEps]
    fun_prop (disch := norm_num [hc0,hc2,hL])
  have hzero : curveCoeffEps c Λ 0=K := by
    simp [curveCoeffEps,zEps,cEps,K,zC]
  have hevent : ∀ᶠ eps : ℝ in 𝓝 0,
      K/2 < curveCoeffEps c Λ eps ∧ curveCoeffEps c Λ eps < 2*K := by
    exact hcont.eventually (show Ioo (K/2) (2*K) ∈ 𝓝 (curveCoeffEps c Λ 0) by
      rw [hzero]; exact Ioo_mem_nhds (by linarith) (by linarith))
  obtain ⟨a,ha,Ha⟩ := Metric.eventually_nhds_iff.mp hevent
  refine ⟨min (1/20) (a/2),lt_min (by norm_num) (by linarith),min_le_left _ _,?_⟩
  intro eps he K'
  change K/2 ≤ curveCoeffEps c Λ eps ∧ curveCoeffEps c Λ eps ≤ 2*K ∧ _
  have he20 : eps ≤ 1/20 := he.2.trans (min_le_left _ _)
  have hea : eps < a := by
    have := he.2.trans (min_le_right _ _)
    linarith
  have hcoeff := Ha (y := eps) (by simpa [Real.dist_eq,abs_of_pos he.1] using hea)
  refine ⟨hcoeff.1.le,hcoeff.2.le,?_⟩
  intro u hue hu1
  have hu : u < 0 := hue.trans_lt (Elem.uEps_neg he.1)
  have hU : 0 < |u| := abs_pos.mpr hu.ne
  have hehalf : eps < 1 := by linarith
  have hce : cEps c eps ≠ 0 := mul_ne_zero (by linarith) hc0
  have hratio : alphaEps c eps/(cEps c eps)^2=(cEps c eps)^2+1 := by
    unfold alphaEps
    field_simp
  have hcurve : vCurveEps c Λ eps u =
      -(curveCoeffEps c Λ eps*|u|^((cEps c eps)^2+2)) := by
    unfold vCurveEps curveCoeffEps
    rw [hratio,show 1+((cEps c eps)^2+1)=(cEps c eps)^2+2 by ring]
    ring
  have hcoeffp : 0 < curveCoeffEps c Λ eps := (by positivity : 0 < K/2).trans hcoeff.1
  have hv : vCurveEps c Λ eps u < 0 := by
    rw [hcurve]
    exact neg_neg_of_pos (by positivity)
  have habs : |vCurveEps c Λ eps u|=
      curveCoeffEps c Λ eps*|u|^((cEps c eps)^2+2) := by
    rw [hcurve,abs_neg,abs_of_pos (by positivity)]
  have hde := (Rrx294.rrP_parameterShifts hc hc1 he.1.le (by linarith)).2.2.2.2.1
  have hpowl : |u|^(c^2+2) ≤ |u|^((cEps c eps)^2+2) :=
    Real.rpow_le_rpow_of_exponent_ge hU hu1 (by linarith)
  have hbase : |Elem.uEps eps| ≤ |u| := by
    rw [abs_of_neg hu,abs_of_neg (Elem.uEps_neg he.1)]
    linarith
  have hexp : (cEps c eps)^2+2=(c^2+2)+(-eps*(2-eps)*c^2) := by
    unfold cEps
    ring
  have hneg : -eps*(2-eps)*c^2 ≤ 0 := by
    have : 0 ≤ eps*(2-eps)*c^2 := mul_nonneg
      (mul_nonneg he.1.le (by linarith)) (sq_nonneg c)
    linarith
  have hpwu : |u|^(-eps*(2-eps)*c^2) ≤ (4:ℝ) := by
    calc
      _ ≤ |Elem.uEps eps|^(-eps*(2-eps)*c^2) :=
        Real.rpow_le_rpow_of_nonpos (abs_pos.mpr (Elem.uEps_neg he.1).ne) hbase hneg
      _ = (2:ℝ)^((2-eps)*c^2) := by
        rw [Elem.bn01_abs_rpow]
        congr 1
        field_simp [he.1.ne']
      _ ≤ (2:ℝ)^(2:ℝ) := by
        apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
        nlinarith [mul_nonneg he.1.le (sq_nonneg c)]
      _ = 4 := by norm_num
  refine ⟨hv,?_,?_⟩
  · rw [habs]
    exact mul_le_mul hcoeff.1.le hpowl (by positivity) hcoeffp.le
  · rw [habs,hexp,Real.rpow_add hU]
    calc
      _ ≤ (2*K)*(|u|^(c^2+2)*4) :=
        mul_le_mul hcoeff.2.le (mul_le_mul_of_nonneg_left hpwu (by positivity))
          (by positivity) (by positivity)
      _ = _ := by ring

/-- Graph node BG-CEPS, Steps 0 and 4: a common cone cutoff puts the actual curve in the wider z-1
strip, and bounds its square-root ratio by the required error power. -/
theorem bgCeps_actualCurve_location (c Λ : ℝ) (hc : 7/8 ≤ c^2)
    (hc1 : c^2 < 1) (hΛ : Λ < 0) :
    ∃ e > 0, e ≤ 1/20 ∧ ∃ U0 > 0, U0 ≤ 1 ∧
      ∀ uIn ∈ Ico (-U0) 0, ∀ eps ∈ Ioc (0:ℝ) e,
      ∀ u ∈ Icc uIn (Elem.uEps eps),
      let K := (4:ℝ)^(zC c)*|Λ|^(1/c^2)
      let v := vCurveEps c Λ eps u
      K/2 ≤ curveCoeffEps c Λ eps ∧ curveCoeffEps c Λ eps ≤ 2*K ∧
      (u,v) ∈ Ri211.regionK (c^2) (K/4) uIn ∧
      |v| ≤ 8*K*|u|^(c^2+2) ∧
      Real.sqrt (|v|/|u|) ≤ Real.sqrt (8*K)*|u|^(2-c^2*(c^2+1)) := by
  let K := (4:ℝ)^(zC c)*|Λ|^(1/c^2)
  have hLp : 0 < |Λ| := abs_pos.mpr hΛ.ne
  have hK : 0 < K := by dsimp [K]; positivity
  obtain ⟨e,he,he20,He⟩ := bgCeps_actualCurve c Λ hc hc1 hΛ
  obtain ⟨U0,hU0,hU01,HU⟩ := bgCepsB1p_uniformCutoff
    (show 0 < 8*K by positivity) (show 0 < c^2+1 by positivity)
  refine ⟨e,he,he20,U0,hU0,hU01,?_⟩
  intro uIn huIn eps heps u huu K' v
  have hu : u < 0 := huu.2.trans_lt (Elem.uEps_neg heps.1)
  have hU : 0 < |u| := abs_pos.mpr hu.ne
  have hUU : |u| ≤ U0 := by rw [abs_of_neg hu]; linarith only [huu.1,huIn.1]
  have hU1 : |u| ≤ 1 := hUU.trans hU01
  obtain ⟨hKl,hKh,Hcurve⟩ := He eps heps
  obtain ⟨hv,hvl,hvh⟩ := Hcurve u huu.2 hU1
  change K/2 ≤ curveCoeffEps c Λ eps at hKl
  change curveCoeffEps c Λ eps ≤ 2*K at hKh
  change v < 0 at hv
  change K/2*|u|^(c^2+2) ≤ |v| at hvl
  change |v| ≤ 8*K*|u|^(c^2+2) at hvh
  have hsmall := HU |u| hU hUU
  have hvU : |v| ≤ |u| := by
    have heq : |u|^(c^2+2)=|u|^(c^2+1)*|u| := by
      rw [show c^2+2=(c^2+1)+1 by ring,Real.rpow_add hU,Real.rpow_one]
    calc
      |v| ≤ 8*K*|u|^(c^2+2) := hvh
      _ = (8*K*|u|^(c^2+1))*|u| := by rw [heq]; ring
      _ ≤ (1/4)*|u| := mul_le_mul_of_nonneg_right hsmall hU.le
      _ ≤ |u| := by linarith
  have hmem : (u,v) ∈ Ri211.regionK (c^2) (K/4) uIn := by
    refine ⟨huu.1,hu,?_,?_⟩
    · rw [abs_of_neg hu,abs_of_neg hv] at hvU
      linarith
    · have hl : K/4*|u|^(c^2+2) ≤ |v| := by
        nlinarith [Real.rpow_nonneg hU.le (c^2+2)]
      rw [abs_of_neg hv] at hl
      linarith
  refine ⟨hKl,hKh,hmem,hvh,?_⟩
  have hratio : |v|/|u| ≤ 8*K*|u|^(c^2+1) := by
    rw [div_le_iff₀ hU]
    calc
      |v| ≤ 8*K*|u|^(c^2+2) := hvh
      _ = 8*K*|u|^(c^2+1)*|u| := by
        rw [show c^2+2=(c^2+1)+1 by ring,Real.rpow_add hU,Real.rpow_one]
        ring
  have hs := Real.sqrt_le_sqrt hratio
  have heq : Real.sqrt (8*K*|u|^(c^2+1)) =
      Real.sqrt (8*K)*|u|^((c^2+1)/2) := by
    rw [Real.sqrt_mul (by positivity)]
    congr 1
    rw [Real.sqrt_eq_rpow,← Real.rpow_mul hU.le]
    congr 1
    ring
  rw [heq] at hs
  have hp : 2-c^2*(c^2+1) ≤ (c^2+1)/2 := by nlinarith [sq_nonneg (c^2-7/8)]
  exact hs.trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_ge hU hU1 hp) (Real.sqrt_nonneg _))

end CriticalCollapse.MiscBGA
