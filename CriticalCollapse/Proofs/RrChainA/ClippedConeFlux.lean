module

public import CriticalCollapse.Proofs.GammaCe.GammaFormula
public import CriticalCollapse.Proofs.RrChainA.TableActual

@[expose] public section
namespace CriticalCollapse.RrChainA
open Set MeasureTheory DoubleNull GammaCe GarfExact NCData Elem Ri211 Riabc272 Ria279

/-- R63B-3, RR-63B-STEPS L156–157: on the prescribed cone, the outgoing
quadratic scalar-error flux scales by exactly (1-epsilon)^2. Both fluxes
use the ambient within-domain partial derivative. -/
theorem r63b3_coneFluxScaling {a b eps Λ c : ℝ}
    (D : NonCollapsingSolutionData a b eps Λ) (hD : D.domain ⊆ D0)
    (hE : D.domainEps ⊆ D0) {v : ℝ} (hv : v ∈ Icc a b) :
    (∫ t in a..v, (partialV D.domainEps (fun p => D.phiEps p-phi (cEps c eps) p) (a,t))^2) =
    (1-eps)^2*(∫ t in a..v, (partialV D.domain (fun p => D.phi p-phi c p) (a,t))^2) := by
  let f := fun p => D.phi p-phi c p
  let fE := fun p => D.phiEps p-phi (cEps c eps) p
  have hF : ContDiffOn ℝ 1 f D.domain := (D.solution.2.2.2.2.1.of_le (by norm_num)).sub
    (((garfExact_smooth c).2.of_le (by norm_num)).mono hD)
  have hFE : ContDiffOn ℝ 1 fE D.domainEps := (D.solutionEps.2.2.2.2.1.of_le (by norm_num)).sub
    (((garfExact_smooth (cEps c eps)).2.of_le (by norm_num)).mono hE)
  have hEq : EqOn (fun t => fE (a,t)) (fun t => (1-eps)*f (a,t)) (Icc a b) := by
    intro t ht
    dsimp only [fE,f]
    rw [D.scalar_data t ht]
    unfold GarfExact.phi cEps
    ring
  rw [← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro t ht
  rw [uIcc_of_le hv.1] at ht
  have hb : t ∈ Icc a b := ⟨ht.1,ht.2.trans hv.2⟩
  have h1 := trace_hasDerivWithinAt D.cone (hF.differentiableOn (by norm_num) _ (D.cone t hb))
  have h2 := trace_hasDerivWithinAt D.coneEps (hFE.differentiableOn (by norm_num) _ (D.coneEps t hb))
  have hScale := (uniqueDiffOn_Icc D.hab t hb).eq_deriv _ h2
    ((h1.const_mul (1-eps)).congr_of_mem hEq hb)
  change (partialV D.domainEps fE (a,t))^2 = (1-eps)^2*(partialV D.domain f (a,t))^2
  rw [hScale,mul_pow]

/-- R63B-3, RR-63B-STEPS L155–157 and Table T2-2: the actual scalar
cone flux has the final energy weight. The full landed centre estimate
package supplies its background energy bound, and the landed Table T2
conversion supplies the uniform 2^50 coefficient. -/
theorem r63b3_coneFluxWeight {n : ℕ} {Λ : ℝ} (hn : 4 ≤ n) (hΛ : Λ < 0) :
    ∃ F > 0, ∃ U > 0, ∃ epsB > 0, epsB ≤ 1/16 ∧
      ∀ c eps uIn b : ℝ, c^2 = (2*(n : ℝ)-1)/(2*(n : ℝ)) →
      0 < eps → eps ≤ epsB → uIn < 0 → |uIn| ≤ U →
      ∀ D : NonCollapsingSolutionData (uEps eps) b eps Λ,
        D.domain = regionK (c^2) (curveCoeffEps c Λ 0) uIn →
        HasCenterData D.domain (phiCenterLog c) D.OmegaSq D.radius D.phi →
        D.domainEps ⊆ D0 →
        ∀ p ∈ regionIEps uIn (uEps eps) c Λ eps, p.2 ≤ b →
        let δ := (1-(cEps c eps)^2)*(3+2*(cEps c eps)^2)/2
        (∫ t in min p.2 (uEps eps)..p.2,
          (partialV D.domainEps (fun q => D.phiEps q-phi (cEps c eps) q)
            (min p.2 (uEps eps),t))^2) ≤ F*((p.2-p.1)*|p.1|^(2*δ)) := by
  obtain ⟨_,_,C,hC,U0,hU0,_,H⟩ := rr63aU_estimates7 hn hΛ
  obtain ⟨UT,hUT,_,eb,heb,heb16,HT⟩ := r63b2_actualTable hn hΛ
  refine ⟨(2:ℝ)^50*C,by positivity,min U0 UT,lt_min hU0 hUT,eb,heb,heb16,?_⟩
  intro c eps uIn b hc heps hcut hu hU D hDom hd hDE p hp hb δ
  by_cases hbelow : p.2 ≤ uEps eps
  · rw [min_eq_left hbelow,intervalIntegral.integral_same]
    have hgap := sub_nonneg.mpr hp.2.2.1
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
    D.OmegaSq D.radius D.phi hSolBg hDataBg).1 (uEps eps,p.2) hBgPoint
  have hBound := hEn.2.2.2.2.2.2.2.2.2.2.1
  have hB : B ≤ C*(D.radius (uEps eps,p.2)*|uEps eps|^((1-c^2)*(3+2*c^2))) := by
    have hin : 0 ≤ ∫ t in uEps eps..p.2, (partialU D.domain f (t,p.2))^2 :=
      intervalIntegral.integral_nonneg ha.le (fun _ _ => sq_nonneg _)
    have hBgEnergy : B ≤ energy D.domain f (uEps eps,p.2) := by
      unfold energy B
      exact le_add_of_nonneg_right hin
    have hBd : energy D.domain f (uEps eps,p.2) ≤
        C*(D.radius (uEps eps,p.2)*|uEps eps|^(2*((1-c^2)*(3+2*c^2)/2))) := by
      rw [hDom]
      exact hBound
    exact hBgEnergy.trans (by
      simpa only [show 2*((1-c^2)*(3+2*c^2)/2) = (1-c^2)*(3+2*c^2) by ring] using hBd)
  let i : Fin 13 := 1
  have hs : |(1-eps)^2| ≤ 1 := by
    rw [abs_of_nonneg (sq_nonneg _)]
    have he1 := hcut.trans heb16
    nlinarith only [mul_nonneg heps.le (show 0 ≤ 2-eps by linarith only [he1])]
  have hTable := HT c eps uIn hc heps hcut hu (hU.trans (min_le_right _ _))
    D.OmegaSq D.radius D.phi hSolBg hDataBg p hp ha {i} C B E ((1-eps)^2) hC.le hs hScale
    (by simpa [i,tableT2Radius,tableT2U,tableT2V,abs_of_nonneg hB0,mul_assoc] using hB)
  have hExp : 2*δ = (1-(cEps c eps)^2)*(3+2*(cEps c eps)^2) := by dsimp only [δ]; ring
  rw [min_eq_right ha.le,hExp]
  exact (le_abs_self E).trans (by
    simpa [i,tableT2Radius,tableT2U,tableT2V,mul_assoc] using hTable.1)

/-- R63B-3, RR-63B-STEPS L144–146 and Table T2-1: the unsubtracted
outgoing radius derivative on the prescribed cone equals the background
derivative there. Its error relative to one half therefore transfers
with the same weight as the logarithmic error. This is the edge value
for the radius wave equation before taking logarithms. -/
theorem r63b3_coneRadiusWeight {n : ℕ} {Λ : ℝ} (hn : 4 ≤ n) (hΛ : Λ < 0) :
    ∃ F > 0, ∃ U > 0, ∃ epsB > 0, epsB ≤ 1/16 ∧
      ∀ c eps uIn b : ℝ, c^2 = (2*(n : ℝ)-1)/(2*(n : ℝ)) →
      0 < eps → eps ≤ epsB → uIn < 0 → |uIn| ≤ U →
      ∀ D : NonCollapsingSolutionData (uEps eps) b eps Λ,
        D.domain = regionK (c^2) (curveCoeffEps c Λ 0) uIn →
        HasCenterData D.domain (phiCenterLog c) D.OmegaSq D.radius D.phi →
        ∀ p ∈ regionIEps uIn (uEps eps) c Λ eps, uEps eps < p.2 → p.2 ≤ b →
          |partialV D.domainEps D.radiusEps (uEps eps,p.2)-1/2| ≤
            F*((p.2-p.1)^2*(|p.1|/|p.2|)^((cEps c eps)^2)) := by
  obtain ⟨_,_,C,hC,U0,hU0,_,H⟩ := rr63aU_estimates7 hn hΛ
  obtain ⟨UT,hUT,_,eb,heb,heb16,HT⟩ := r63b2_actualTable hn hΛ
  refine ⟨(2:ℝ)^50*C,by positivity,min U0 UT,lt_min hU0 hUT,eb,heb,heb16,?_⟩
  intro c eps uIn b hc heps hcut hu hU D hDom hd p hp ha hb
  let BG := regionK (c^2) (curveCoeffEps c Λ 0) uIn
  have hV : p.2 ∈ Icc (uEps eps) b := ⟨ha.le,hb⟩
  have hparam : (c^2,curveCoeffEps c Λ 0) ∈ campaignParameters n Λ := by
    simpa only [cEps,sub_zero,one_mul] using
      r63b3srcClipped_epsParameters8 hn hΛ hc (by norm_num : (0:ℝ) ≤ 0) (by norm_num : (0:ℝ) ≤ 1/16)
  have hSol : IsDoubleNullSolution 2 Λ BG D.OmegaSq D.radius D.phi := by
    change IsDoubleNullSolution 2 Λ (regionK (c^2) (curveCoeffEps c Λ 0) uIn) _ _ _
    rw [← hDom]
    exact ⟨le_rfl,D.solution.2.1,D.solution.2.2.1.of_le (by norm_num),
      D.solution.2.2.2.1.of_le (by norm_num),D.solution.2.2.2.2.1.of_le (by norm_num),
      D.solution.2.2.2.2.2⟩
  have hDataBg : HasCenterData BG (phiCenterLog c) D.OmegaSq D.radius D.phi := by
    simpa only [BG, ← hDom] using hd
  have hBgPoint : (uEps eps,p.2) ∈ BG := by
    simpa only [BG, ← hDom] using D.cone _ hV
  have hEst := (H c (curveCoeffEps c Λ 0) uIn hparam hu (hU.trans (min_le_left _ _))
    D.OmegaSq D.radius D.phi hSol hDataBg).1 _ hBgPoint
  let E := partialV D.domainEps D.radiusEps (uEps eps,p.2)-1/2
  let B := partialV D.domain D.radius (uEps eps,p.2)-1/2
  have hScale : E = 1*B := by simp [E,B,D.dRadius_eq hV]
  have hU0 : 0 ≤ (|uEps eps| : ℝ) := abs_nonneg _
  let i : Fin 13 := 0
  have hTable := HT c eps uIn hc heps hcut hu (hU.trans (min_le_right _ _))
    D.OmegaSq D.radius D.phi hSol hDataBg p hp ha {i} C B E 1 hC.le (by norm_num) hScale (by
      have h := hEst.2.2.2.2.2.2.1
      rw [← hDom] at h
      rw [Real.div_rpow hU0 (abs_nonneg p.2),
        div_eq_mul_inv (|uEps eps|^(c^2)) (|p.2|^(c^2)),← Real.rpow_neg (abs_nonneg p.2)] at h
      simpa [i,B,tableT2Radius,tableT2U,tableT2V,mul_assoc] using h)
  have h := hTable.1
  rw [Real.div_rpow (abs_nonneg p.1) (abs_nonneg p.2),
    div_eq_mul_inv (|p.1|^((cEps c eps)^2)) (|p.2|^((cEps c eps)^2)),
    ← Real.rpow_neg (abs_nonneg p.2)]
  simpa [i,E,tableT2Radius,tableT2U,tableT2V,mul_assoc] using h

end CriticalCollapse.RrChainA
