module

public import CriticalCollapse.Proofs.RrChainA.AnomalyOnCone
public import CriticalCollapse.Proofs.RrChainA.RegionGeometry
public import CriticalCollapse.Proofs.RrChainA.ClippedPast

@[expose] public section
namespace CriticalCollapse.Prio7
open Set DoubleNull GarfExact NCData Elem Ri211 Ria279 Rrx294 GammaCe RrChainA

/-- Graph node R63B-4, K5g (RR-63B-STEPS §5.2). The second seam
anomaly has the third-radius weight on the actual closed source region,
despite its larger weight than the clean K5d second lapse bound. -/
theorem r63b4_secondAnomalyThirdRadiusWeight {n : ℕ} {Λ : ℝ} (hn : 4 ≤ n) (hΛ : Λ < 0) :
    ∃ B > 0, ∃ U > 0, ∃ e > 0, e ≤ 1/16 ∧
    ∀ c : ℝ, c^2 = (2*(n:ℝ)-1)/(2*(n:ℝ)) →
    ∀ uIn ∈ Ico (-U) (0:ℝ), ∀ eps ∈ Ioo (0:ℝ) (min e (eps1 uIn)),
    let a := uEps eps
    let G := regionIEps uIn a c Λ eps
    let ce := cEps c eps
    ∀ D : NonCollapsingSolutionData a (epsilonSeam c Λ eps) eps Λ,
      D.domain = regionK (c^2) (curveCoeffEps c Λ 0) uIn →
      HasCenterData D.domain (phiCenterLog c) D.OmegaSq D.radius D.phi →
      let h2 := fun v => eps*(2-eps)*
        (partialV D.domain (partialV D.domain (partialV D.domain D.radius)) (a,v)/
          partialV D.domain D.radius (a,v)-
          (partialV D.domain (partialV D.domain D.radius) (a,v)/
            partialV D.domain D.radius (a,v))^2)
      ∀ p ∈ G,
        (if a < p.2 then |h2 p.2| else 0) ≤ B*eps*(|p.1|/|p.2|)^(ce^2+2) := by
  obtain ⟨C,hC,_,_,U,hU,hU₁,HH⟩ := rrF1H_onPrescribedCone hn hΛ
  obtain ⟨e,he,he16,HG⟩ := rrP_regionWidths hn hΛ
  refine ⟨256*C,by positivity,U,hU,e,he,he16,?_⟩
  intro c hc uIn hu eps heps a G ce D hDB hdB h2 p hp
  have huAbs : |uIn| ≤ U := by rw [abs_of_neg hu.2]; linarith only [hu.1]
  have hu₁ : -1 ≤ uIn := by linarith only [hu.1,hU₁]
  have he' := heps.2.le.trans (min_le_left e (eps1 uIn))
  have he16' := he'.trans he16
  have hCe : 0 ≤ C*eps := mul_nonneg hC.le heps.1.le
  by_cases hv : a < p.2
  · rw [ite_eq_left hv]
    obtain ⟨hpU,hpV,hAU,hVU,_,_,_,hWidth⟩ := HG c eps uIn hc heps.1 he' hu₁ p hp
    have hUpos := abs_pos.mpr hpU.ne
    have hVpos := abs_pos.mpr hpV.ne
    have ha := uEps_neg heps.1
    have hTop := ((r63b3_regionIEps_compactPast (uIn := uIn) (c := c) (Λ := Λ)
      (eps := eps) ha).2.1 hp).2.2.2
    have hh := ((HH c uIn eps hc hu.2 huAbs heps.1 he16' D hDB hdB).1 p.2
      ⟨hv.le,hTop⟩).2.2.2.2.2.1
    obtain ⟨hc₀,hc₁⟩ := rrP_sourceParameterBounds hn hc
    have hDelta : c^2-ce^2 ≤ 2*eps := by
      have hf : c^2-ce^2 = eps*(2-eps)*c^2 := by dsimp [ce,cEps]; ring
      rw [hf]
      have hE : 0 ≤ eps*(2-eps) := mul_nonneg heps.1.le (by linarith only [he16'])
      have h := mul_le_mul_of_nonneg_left hc₁.le hE
      nlinarith only [h,sq_nonneg eps]
    let X := |p.1|/|p.2|
    have hX : 1 ≤ X := (one_le_div hVpos).2 hVU
    have hXpos : 0 < X := zero_lt_one.trans_le hX
    have hLog : 0 ≤ Real.log X := Real.log_nonneg hX
    have hExp : Real.exp (8*Real.log 2) = 256 := by
      rw [show (8:ℝ)*Real.log 2 = Real.log ((2:ℝ)^(8:ℕ)) by
        rw [Real.log_pow]; norm_num,
        Real.exp_log (by positivity)]
      norm_num
    have hConv : X^(c^2-ce^2) ≤ 256 := by
      rw [Real.rpow_def_of_pos hXpos,← hExp]
      apply Real.exp_le_exp.mpr
      have h := mul_le_mul_of_nonneg_left hDelta hLog
      nlinarith only [h,hWidth]
    have hWeight : |p.1|^(c^2+2)*|p.2|^(-c^2-2) = X^(c^2+2) := by
      dsimp only [X]
      rw [Real.div_rpow hUpos.le hVpos.le,div_eq_mul_inv,← Real.rpow_neg hVpos.le,
        show -(c^2+2) = -c^2-2 by ring]
    calc
      _ ≤ C*eps*|a|^(c^2+2)*|p.2|^(-c^2-2) := hh
      _ ≤ C*eps*|p.1|^(c^2+2)*|p.2|^(-c^2-2) := by
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (abs_nonneg a) hAU (by positivity))
            hCe) (by positivity)
      _ = C*eps*(X^(c^2-ce^2)*X^(ce^2+2)) := by
        rw [mul_assoc, hWeight,← Real.rpow_add hXpos]
        congr 2
        ring
      _ ≤ _ := by
        exact (mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right hConv (by positivity)) hCe).trans_eq (by ring)
  · rw [ite_eq_right hv]
    exact mul_nonneg (mul_nonneg (by positivity) heps.1.le) (by positivity)

end CriticalCollapse.Prio7
