module

public import CriticalCollapse.Proofs.Prio7.ClippedScalarConeTrace
public import CriticalCollapse.Proofs.Ria279.C2SecondTransport

@[expose] public section
namespace CriticalCollapse.Prio7
open Set DoubleNull NCData Elem GammaCe Ri211 Riabc272 Ria279 RrChainA GarfExact Rij276

/-- R63B-4 K5b (Table T2-7). For transport of the radius-weighted
second scalar error jet, its exact cone scaling follows by twice
differentiating the prescribed scalar trace. -/
private theorem secondScalarErrorConeScaling {a b eps Λ c : ℝ}
    (D : NonCollapsingSolutionData a b eps Λ)
    (hB : D.domain ⊆ D0) (hE : D.domainEps ⊆ D0)
    {v : ℝ} (hv : v ∈ Icc a b) :
    let f := fun q => D.phi q-phi c q
    let fe := fun q => D.phiEps q-phi (cEps c eps) q
    (Real.sqrt (D.radiusEps (a,v)))*partialV D.domainEps (partialV D.domainEps fe) (a,v) =
      (1-eps)*(Real.sqrt (D.radius (a,v))*partialV D.domain (partialV D.domain f) (a,v)) := by
  intro f fe
  have hf : ContDiffOn ℝ 2 f D.domain := (D.solution.2.2.2.2.1.of_le (by norm_num)).sub
    (((garfExact_smooth c).2.of_le (by norm_num)).mono hB)
  have hfe : ContDiffOn ℝ 2 fe D.domainEps := (D.solutionEps.2.2.2.2.1.of_le (by norm_num)).sub
    (((garfExact_smooth (cEps c eps)).2.of_le (by norm_num)).mono hE)
  have hfval (t : ℝ) (ht : t ∈ Icc a b) : fe (a,t) = (1-eps)*f (a,t) := by
    dsimp only [f,fe]
    rw [D.scalar_data t ht]
    unfold GarfExact.phi cEps
    ring
  have hfjet (t : ℝ) (ht : t ∈ Icc a b) :
      partialV D.domainEps fe (a,t) = (1-eps)*partialV D.domain f (a,t) :=
    partialV_eq_of_scaled_cone_data D.hab D.cone D.coneEps
      (hf.differentiableOn (by norm_num)) (hfe.differentiableOn (by norm_num)) hfval ht
  have h2 := partialV_eq_of_scaled_cone_data D.hab D.cone D.coneEps
    ((contDiffOn_partialV (n := 1) hf D.solution.2.1).differentiableOn one_ne_zero)
    ((contDiffOn_partialV (n := 1) hfe D.solutionEps.2.1).differentiableOn one_ne_zero) hfjet hv
  rw [D.radius_data v hv,h2]
  ring

/-- R63B-4 K5b (RR-63B-STEPS §5.2). The actual second scalar error
jet, weighted by the square root of the radius, has the T2-7
majorant at the cone endpoint of the clipped incoming segment. -/
theorem r63b4_secondScalarErrorConeTrace {n : ℕ} {Λ : ℝ} (hn : 4 ≤ n) (hΛ : Λ < 0) :
    ∃ C > 0, ∃ U > 0, ∃ e > 0, e ≤ 1/16 ∧
    ∀ c eps uIn top : ℝ, c^2 = (2*(n:ℝ)-1)/(2*(n:ℝ)) →
    0 < eps → eps ≤ e → uIn < 0 → |uIn| ≤ U →
    ∀ D : NonCollapsingSolutionData (uEps eps) top eps Λ,
      D.domain = regionK (c^2) (curveCoeffEps c Λ 0) uIn →
      HasCenterData D.domain (phiCenterLog c) D.OmegaSq D.radius D.phi →
      D.domainEps ⊆ D0 →
      ∀ p ∈ regionIEps uIn (uEps eps) c Λ eps, uEps eps < p.2 → p.2 ≤ top →
      ∀ R, (p.2-p.1)/4 ≤ R →
      let ce := cEps c eps
      let fe := fun q => D.phiEps q-phi ce q
      |(Real.sqrt (D.radiusEps (uEps eps,p.2)))*
        partialV D.domainEps (partialV D.domainEps fe) (uEps eps,p.2)| ≤
          C*R*Real.sqrt R*(|p.1|^(ce^2)*|p.2|^(-ce^2-1)) := by
  obtain ⟨_,_,B,hB,UB,hUB,_,HB⟩ := rr63aU_estimates7 hn hΛ
  obtain ⟨UT,hUT,_,e,he,he16,HT⟩ := r63b2_actualTable hn hΛ
  refine ⟨(2:ℝ)^60*B,by positivity,min UB UT,lt_min hUB hUT,e,he,he16,?_⟩
  intro c eps uIn top hc he0 he1 hu huCut D hdom hd hDE p hp hAbove hTop R hGap ce fe
  let a := uEps eps
  let K := curveCoeffEps c Λ 0
  let G := regionK (c^2) K uIn
  change D.domain = G at hdom
  have hv : p.2 ∈ Icc a top := ⟨hAbove.le,hTop⟩
  have hparam : (c^2,K) ∈ campaignParameters n Λ := by
    simpa only [K,cEps,sub_zero,one_mul] using
      r63b3srcClipped_epsParameters8 hn hΛ hc (by norm_num : (0:ℝ) ≤ 0) (by norm_num : (0:ℝ) ≤ 1/16)
  have hDB : D.domain ⊆ D0 := by
    rw [hdom]
    exact regionK_subset_D0 ((riaBc_campaign_compact (by omega : 2 ≤ n) hΛ).2 hparam).2.2
  have hs : IsDoubleNullSolution 2 Λ G D.OmegaSq D.radius D.phi :=
    hdom ▸ LocRi191.gtContU_solution_two D.solution
  have hdB : HasCenterData G (phiCenterLog c) D.OmegaSq D.radius D.phi := hdom ▸ hd
  have hpB : (a,p.2) ∈ G := hdom ▸ D.cone p.2 hv
  let f := fun q => D.phi q-phi c q
  let r := D.radius (a,p.2)
  let Q := Real.sqrt r*partialV D.domain (partialV D.domain f) (a,p.2)
  let QE := Real.sqrt (D.radiusEps (a,p.2))*partialV D.domainEps (partialV D.domainEps fe) (a,p.2)
  have hscale : QE = (1-eps)*Q := secondScalarErrorConeScaling D hDB hDE hv
  have hcoeff : |1-eps| ≤ 1 := abs_le.mpr
    ⟨by linarith only [he1.trans he16],by linarith only [he0]⟩
  have hBg := (HB c K uIn hparam hu (huCut.trans (min_le_left _ _))
    D.OmegaSq D.radius D.phi hs hdB).2.2.1.2.2.1 (a,p.2) hpB
  have hr : 0 ≤ r := (hdB.1 _ hpB).1
  have hR : 0 ≤ R := by linarith only [hGap,hp.2.2.1]
  have hWeight (x u v d : ℝ) (hx : 0 ≤ x) :
      (∑ i ∈ ({7} : Finset (Fin 13)),
        x^(tableT2Radius i)*|u|^(tableT2U d i)*|v|^(tableT2V d i)) =
        x*Real.sqrt x*(|u|^d*|v|^(-d-1)) := by
    simp only [Finset.sum_singleton]
    norm_num [tableT2Radius,tableT2U,tableT2V]
    rw [show (3:ℝ)/2 = 1+1/2 by ring,Real.rpow_add' hx (by norm_num),
      Real.rpow_one,← Real.sqrt_eq_rpow]
    ring
  have hBound : |Q| ≤ B*∑ i ∈ ({7} : Finset (Fin 13)),
      r^(tableT2Radius i)*|a|^(tableT2U (c^2) i)*|p.2|^(tableT2V (c^2) i) := by
    rw [hWeight _ _ _ _ hr]
    dsimp only [Q]
    rw [hdom,abs_mul,abs_of_nonneg (Real.sqrt_nonneg _)]
    exact (mul_le_mul_of_nonneg_left hBg.2.2.1 (Real.sqrt_nonneg r)).trans_eq (by ring)
  have hh := (HT c eps uIn hc he0 he1 hu (huCut.trans (min_le_right _ _))
    D.OmegaSq D.radius D.phi hs hdB p hp hAbove {7} B Q QE (1-eps)
    hB.le hcoeff hscale hBound).2 R hGap
  rw [hWeight _ _ _ _ hR] at hh
  exact hh.trans_eq (by ring)

end CriticalCollapse.Prio7
