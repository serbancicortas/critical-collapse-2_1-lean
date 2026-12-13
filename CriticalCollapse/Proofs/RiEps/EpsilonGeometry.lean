module

public import CriticalCollapse.Proofs.Ria279.ClippedParametersEight
public import CriticalCollapse.Proofs.NCData.Regions
public import CriticalCollapse.Proofs.Elem.BN01

@[expose] public section
namespace CriticalCollapse.RiEps
open Set NCData Elem Riabc272

/-- Graph node RIE-G01 (RIEPS-CLOSE §2, RR-P4): uniform positive
bounds for the actual epsilon separating-curve coefficient. Compactness
and membership are supplied by the landed compact-parameter theorem. -/
theorem epsilonCurveCoefficient_bounds {n : ℕ} {Lambda : ℝ}
    (hn : 4 ≤ n) (hLambda : Lambda < 0) :
    ∃ Klo > 0, ∃ Khi > 0, ∀ c eps : ℝ,
      c^2 = (2*(n : ℝ)-1)/(2*(n : ℝ)) → 0 ≤ eps → eps ≤ 1/16 →
      Klo ≤ curveCoeffEps c Lambda eps ∧ curveCoeffEps c Lambda eps ≤ Khi := by
  obtain ⟨hcpt,hsub⟩ := riaBc_campaign_compact (by omega : 2 ≤ n) hLambda
  have hnR : (4 : ℝ) ≤ n := by exact_mod_cast hn
  have htop : (3/4 : ℝ) ≤ 1-1/(2*(n : ℝ)) := by
    have hh : 1/(2*(n : ℝ)) ≤ 1/8 := by
      rw [one_div_le_one_div (by positivity) (by norm_num)]
      linarith
    linarith
  have hne : (campaignParameters n Lambda).Nonempty := by
    refine ⟨(3/4, (4 : ℝ)^(-2 : ℝ)*|Lambda|^(1/(3/4 : ℝ))), ?_⟩
    exact ⟨(3/4,-2), ⟨⟨le_rfl,htop⟩,⟨by norm_num,le_rfl⟩⟩,rfl⟩
  obtain ⟨p0,hp0,hmin⟩ := hcpt.exists_isMinOn hne continuousOn_snd
  obtain ⟨p1,hp1,hmax⟩ := hcpt.exists_isMaxOn hne continuousOn_snd
  refine ⟨p0.2,(hsub hp0).2.2,p1.2,(hsub hp1).2.2,?_⟩
  intro c eps hc he0 he1
  have hp := Ria279.r63b3srcClipped_epsParameters8 hn hLambda hc he0 he1
  exact ⟨hmin hp,hmax hp⟩

/-- Graph node RIE-G01 (RIEPS-CLOSE §4.2, G5): the logarithmic
width follows directly from the source cutoff, without assuming a
parameter-layer estimate. -/
theorem epsilon_logWidth {eps U : ℝ} (heps : 0 < eps)
    (hU : |uEps eps| ≤ U) (hU1 : U ≤ 1) :
    eps * |Real.log U| ≤ Real.log 2 := by
  have hT : 0 < |uEps eps| := abs_pos.mpr (uEps_neg heps).ne
  have hUp : 0 < U := lt_of_lt_of_le hT hU
  have hlog := Real.log_le_log hT hU
  have htlog : Real.log |uEps eps| = -(1 / eps) * Real.log 2 := by
    rw [abs_uEps, Real.log_rpow (by norm_num)]
  rw [htlog] at hlog
  rw [abs_of_nonpos (Real.log_nonpos hUp.le hU1)]
  have hm := mul_le_mul_of_nonneg_left hlog heps.le
  have he : eps * (1 / eps) = 1 := by field_simp
  have hn : eps * (-(1 / eps) * Real.log 2) = -Real.log 2 := by
    calc
      _ = -(eps * (1 / eps)) * Real.log 2 := by ring
      _ = _ := by rw [he]; ring
  rw [hn] at hm
  linarith only [hm]

/-- Graph node RIE-G01 (RIEPS-CLOSE §4.2, G5): on the actual epsilon
Region I, the scale satisfies X>=1 and epsilon log X has a uniform bound.
The universal coefficient below is allowed to depend on the fixed positive
curve lower bound. No estimate of epsilon times a power of X is used. -/
theorem epsilonRegion_scaleFacts {c Lambda eps uIn Klo : ℝ}
    (hKlo : 0 < Klo) (hK : Klo ≤ curveCoeffEps c Lambda eps)
    (hLambda : Lambda < 0) (hc : cEps c eps ≠ 0)
    (hce : (cEps c eps)^2 ≤ 1) (he0 : 0 < eps) (he1 : eps ≤ 1)
    (huIn : -1 ≤ uIn) {p : ℝ × ℝ}
    (hp : p ∈ regionIEps uIn (uEps eps) c Lambda eps) :
    p ∈ GarfExact.D0 ∧ |p.1| ≤ 1 ∧ 1 ≤ |p.1/p.2| ∧
      eps*Real.log |p.1/p.2| ≤ |Real.log Klo|+2*Real.log 2 := by
  have hL : 0 < |Lambda| := abs_pos.mpr hLambda.ne
  have hKp : 0 < curveCoeffEps c Lambda eps := hKlo.trans_le hK
  have hu : p.1 < 0 := hp.2.1.trans_lt (uEps_neg he0)
  have hU : 0 < |p.1| := abs_pos.mpr hu.ne
  have hratio : alphaEps c eps / (cEps c eps)^2 = (cEps c eps)^2+1 := by
    unfold alphaEps
    field_simp
  have hcurve : vCurveEps c Lambda eps p.1 =
      -(curveCoeffEps c Lambda eps * |p.1|^((cEps c eps)^2+2)) := by
    unfold vCurveEps curveCoeffEps
    rw [hratio, show 1+((cEps c eps)^2+1) = (cEps c eps)^2+2 by ring]
    ring
  have hv : p.2 < 0 := hp.2.2.2.trans_lt (by
    rw [hcurve]
    exact neg_neg_of_pos (mul_pos hKp (Real.rpow_pos_of_pos hU _)))
  have hV : 0 < |p.2| := abs_pos.mpr hv.ne
  have hU1 : |p.1| ≤ 1 := by rw [abs_of_neg hu]; linarith only [hp.1,huIn]
  have hX : 1 ≤ |p.1/p.2| := by
    rw [abs_div, abs_of_neg hu, abs_of_neg hv]
    exact (one_le_div (neg_pos.mpr hv)).2 (neg_le_neg hp.2.2.1)
  have hlow : Klo*|p.1|^((cEps c eps)^2+2) ≤ |p.2| := by
    have hh := mul_le_mul_of_nonneg_right hK (Real.rpow_nonneg hU.le ((cEps c eps)^2+2))
    rw [abs_of_neg hv]
    have hpv := hp.2.2.2
    rw [hcurve] at hpv
    linarith only [hpv,hh]
  have hlog := Real.log_le_log (by positivity : 0 < Klo*|p.1|^((cEps c eps)^2+2)) hlow
  rw [Real.log_mul hKlo.ne' (by positivity), Real.log_rpow hU] at hlog
  have hlogX : Real.log |p.1/p.2| = Real.log |p.1|-Real.log |p.2| := by
    rw [abs_div, Real.log_div hU.ne' hV.ne']
  have hw : eps*|Real.log (|p.1|)| ≤ Real.log 2 := epsilon_logWidth he0 (by
    rw [abs_of_neg (uEps_neg he0), abs_of_neg hu]
    exact neg_le_neg hp.2.1) hU1
  have hlU : Real.log |p.1| ≤ 0 := Real.log_nonpos hU.le hU1
  have hl2 : 0 ≤ Real.log (2 : ℝ) := Real.log_nonneg (by norm_num)
  have hc2 : 0 ≤ (cEps c eps)^2+1 := by positivity
  have hce2 : (cEps c eps)^2+1 ≤ 2 := by linarith only [hce]
  have hnegK : -eps*Real.log Klo ≤ |Real.log Klo| := by
    calc
      _ ≤ eps*|Real.log Klo| := by nlinarith only [neg_le_abs (Real.log Klo),he0.le]
      _ ≤ _ := by nlinarith only [he1,abs_nonneg (Real.log Klo)]
  refine ⟨⟨hp.2.2.1,hv⟩,hU1,hX,?_⟩
  rw [hlogX]
  rw [abs_of_nonpos hlU] at hw
  have hm := mul_le_mul_of_nonneg_left hlog he0.le
  have hw2 := mul_le_mul_of_nonneg_left hw hc2
  have hw3 := mul_le_mul_of_nonneg_right hce2 hl2
  nlinarith only [hm,hw2,hw3,hnegK]

end CriticalCollapse.RiEps
