module

public import CriticalCollapse.Proofs.RrChainA.ClippedConeFlux

@[expose] public section
namespace CriticalCollapse.RrChainA
open Set MeasureTheory DoubleNull GarfExact NCData Elem Ri211 Riabc272 Ria279 Rrx294 GammaCe

/-- R63B-4 K4a, RR-63B-STEPS L214 and Table T2-3:
the actual clipped cone flux has the improved fifth-power radius weight.
The background bound and cone scaling are transferred by the landed table. -/
theorem r63b4_improvedConeFluxWeight {n : ℕ} {Λ : ℝ} (hn : 4 ≤ n) (hΛ : Λ < 0) :
    ∃ F > 0, ∃ U > 0, ∃ epsB > 0, epsB ≤ 1/16 ∧
      ∀ c eps uIn b : ℝ, c^2 = (2*(n : ℝ)-1)/(2*(n : ℝ)) →
      0 < eps → eps ≤ epsB → uIn < 0 → |uIn| ≤ U →
      ∀ D : NonCollapsingSolutionData (uEps eps) b eps Λ,
        D.domain = regionK (c^2) (curveCoeffEps c Λ 0) uIn →
        HasCenterData D.domain (phiCenterLog c) D.OmegaSq D.radius D.phi →
        D.domainEps ⊆ D0 →
        ∀ p ∈ regionIEps uIn (uEps eps) c Λ eps, p.2 ≤ b →
        ∀ R : ℝ, (p.2-p.1)/4 ≤ R →
        let d := (cEps c eps)^2
        (∫ t in min p.2 (uEps eps)..p.2,
          (partialV D.domainEps (fun q => D.phiEps q-phi (cEps c eps) q)
            (min p.2 (uEps eps),t))^2) ≤ F*R^5*(|p.1|^(2*d-1)*|p.2|^(-2*d-1)) := by
  obtain ⟨_,_,C,hC,U0,hU0,_,H⟩ := rr63aU_estimates7 hn hΛ
  obtain ⟨UT,hUT,_,eb,heb,heb16,HT⟩ := r63b2_actualTable hn hΛ
  refine ⟨(2:ℝ)^60*C,by positivity,min U0 UT,lt_min hU0 hUT,eb,heb,heb16,?_⟩
  intro c eps uIn b hc heps hcut hu hU D hDom hd hDE p hp hb R hR d
  by_cases hbelow : p.2 ≤ uEps eps
  · rw [min_eq_left hbelow,intervalIntegral.integral_same]
    have hRad : 0 ≤ R := by linarith only [hp.2.2.1,hR]
    positivity
  have ha : uEps eps < p.2 := lt_of_not_ge hbelow
  have hV : p.2 ∈ Icc (uEps eps) b := ⟨ha.le,hb⟩
  let D0bg := regionK (c^2) (curveCoeffEps c Λ 0) uIn
  have hparam : (c^2,curveCoeffEps c Λ 0) ∈ campaignParameters n Λ := by
    simpa only [cEps,sub_zero,one_mul] using
      r63b3srcClipped_epsParameters8 hn hΛ hc (by norm_num : (0:ℝ) ≤ 0) (by norm_num : (0:ℝ) ≤ 1/16)
  have hDd : D.domain ⊆ D0 := by
    rw [hDom]
    exact Rij276.regionK_subset_D0 ((riaBc_campaign_compact (by omega : 2 ≤ n) hΛ).2 hparam).2.2
  have hSol : IsDoubleNullSolution 2 Λ D.domain D.OmegaSq D.radius D.phi :=
    ⟨le_rfl,D.solution.2.1,D.solution.2.2.1.of_le (by norm_num),
      D.solution.2.2.2.1.of_le (by norm_num),D.solution.2.2.2.2.1.of_le (by norm_num),
      D.solution.2.2.2.2.2⟩
  have hSolBg : IsDoubleNullSolution 2 Λ D0bg D.OmegaSq D.radius D.phi := by
    simpa only [D0bg, ← hDom] using hSol
  have hDataBg : HasCenterData D0bg (phiCenterLog c) D.OmegaSq D.radius D.phi := by
    simpa only [D0bg, ← hDom] using hd
  have hBgPoint : (uEps eps,p.2) ∈ D0bg := by
    simpa only [D0bg, ← hDom] using D.cone _ hV
  let f := fun q => D.phi q-phi c q
  let B := ∫ t in uEps eps..p.2, (partialV D.domain f (uEps eps,t))^2
  let E := ∫ t in uEps eps..p.2, (partialV D.domainEps
    (fun q => D.phiEps q-phi (cEps c eps) q) (uEps eps,t))^2
  have hScale : E = (1-eps)^2*B := r63b3_coneFluxScaling D hDd hDE hV
  have hB0 : 0 ≤ B := intervalIntegral.integral_nonneg ha.le (fun _ _ => sq_nonneg _)
  have hEn := (H c (curveCoeffEps c Λ 0) uIn hparam hu (hU.trans (min_le_left _ _))
    D.OmegaSq D.radius D.phi hSolBg hDataBg).2.2.1.1 (uEps eps,p.2) hBgPoint
  have hBound := hEn.2.2.1
  have hB : B ≤ C*(D.radius (uEps eps,p.2))^5*
      (|uEps eps|^(2*c^2-1)*|p.2|^(-2*c^2-1)) := by
    have hin : 0 ≤ ∫ t in uEps eps..p.2, (partialU D.domain f (t,p.2))^2 :=
      intervalIntegral.integral_nonneg ha.le (fun _ _ => sq_nonneg _)
    have hBgEnergy : B ≤ energy D.domain f (uEps eps,p.2) := by
      unfold energy B
      exact le_add_of_nonneg_right hin
    have hBd : energy D.domain f (uEps eps,p.2) ≤
        C*(D.radius (uEps eps,p.2))^5*(|uEps eps|^(c^2-1/2)*|p.2|^(-c^2-1/2))^2 := by
      rw [hDom]
      exact hBound
    refine hBgEnergy.trans (hBd.trans_eq ?_)
    rw [mul_pow,
      ← Real.rpow_natCast (|uEps eps|^(c^2-1/2)) 2,
      ← Real.rpow_natCast (|p.2|^(-c^2-1/2)) 2,
      ← Real.rpow_mul (abs_nonneg (uEps eps)),← Real.rpow_mul (abs_nonneg p.2)]
    norm_num only [Nat.cast_ofNat]
    rw [show (c^2-1/2)*(2:ℝ) = 2*c^2-1 by ring,
      show (-c^2-1/2)*(2:ℝ) = -2*c^2-1 by ring]
  let i : Fin 13 := 2
  have hs : |(1-eps)^2| ≤ 1 := by
    rw [abs_of_nonneg (sq_nonneg _)]
    have he1 := hcut.trans heb16
    nlinarith only [mul_nonneg heps.le (show 0 ≤ 2-eps by linarith only [he1])]
  have hPowFive (x : ℝ) : x^(5:ℝ) = x^(5:ℕ) := by
    simpa only [Nat.cast_ofNat] using (Real.rpow_natCast x 5)
  have hTable := HT c eps uIn hc heps hcut hu (hU.trans (min_le_right _ _))
    D.OmegaSq D.radius D.phi hSolBg hDataBg p hp ha {i} C B E ((1-eps)^2) hC.le hs hScale
    (by simpa [i,tableT2Radius,tableT2U,tableT2V,abs_of_nonneg hB0,
      mul_assoc,hPowFive] using hB)
  rw [min_eq_right ha.le]
  exact (le_abs_self E).trans (by
    simpa [i,tableT2Radius,tableT2U,tableT2V,d,mul_assoc,hPowFive] using hTable.2 R hR)

end CriticalCollapse.RrChainA
