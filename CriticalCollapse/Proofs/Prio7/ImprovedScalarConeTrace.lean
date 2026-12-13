module

public import CriticalCollapse.Proofs.Prio7.ClippedScalarConeTrace

@[expose] public section
namespace CriticalCollapse.Prio7
open Set DoubleNull NCData Elem GammaCe Ri211 Riabc272 Ria279 RrChainA GarfExact Rij276

private theorem improvedWeightedTraceRow (R u v d : ℝ) (hR : 0 ≤ R) :
    (∑ i ∈ ({5} : Finset (Fin 13)),
      R^(tableT2Radius i)*|u|^(tableT2U d i)*|v|^(tableT2V d i)) =
      (R^2*Real.sqrt R)*(|u|^(d-1/2)*|v|^(-d-1/2)) := by
  simp only [Finset.sum_singleton]
  norm_num [tableT2Radius,tableT2U,tableT2V]
  rw [show (5:ℝ)/2 = 2+1/2 by ring, Real.rpow_add' hR (by norm_num),
    Real.rpow_two, ← Real.sqrt_eq_rpow]
  ring

/-- R63B-4 K4c (RR-63B-STEPS §5.2, Table T2-5). The actual cone
weighted scalar derivative has the transferred fifth-half radius weight. -/
theorem r63b4_improvedWeightedScalarConeTrace {n : ℕ} {Λ : ℝ} (hn : 4 ≤ n) (hΛ : Λ < 0) :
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
      |partialV D.domainEps (weightedScalar D.radiusEps D.phiEps ce) (uEps eps,p.2)| ≤
        C*(R^2*Real.sqrt R)*(|p.1|^(ce^2-1/2)*|p.2|^(-ce^2-1/2)) := by
  obtain ⟨_,_,B,hB,UB,hUB,_,HB⟩ := rr63aU_estimates7 hn hΛ
  obtain ⟨UT,hUT,_,e,he,he16,HT⟩ := r63b2_actualTable hn hΛ
  refine ⟨(2:ℝ)^61*B,by positivity,min UB UT,lt_min hUB hUT,e,he,he16,?_⟩
  intro c eps uIn top hc he0 he1 hu huCut D hdom hd hDE p hp hAbove hTop R hGap ce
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
  let Z := |a|^(c^2-1/2)*|p.2|^(-c^2-1/2)
  let Q := partialV D.domain (weightedScalar D.radius D.phi c) (a,p.2)
  let QE := partialV D.domainEps (weightedScalar D.radiusEps D.phiEps ce) (a,p.2)
  have hscale : QE = (1-eps)*Q := r63b4_weightedScalarConeScaling D hDB hDE hd hv
  have hcoeff : |1-eps| ≤ 1 := abs_le.mpr
    ⟨by linarith only [he1.trans he16],by linarith only [he0]⟩
  have hBg := (HB c K uIn hparam hu (huCut.trans (min_le_left _ _))
    D.OmegaSq D.radius D.phi hs hdB).2.2.1.1 (a,p.2) hpB
  have hr : 0 < r := lt_of_le_of_ne (hdB.1 _ hpB).1
    (fun hz => hAbove.ne ((hdB.1 _ hpB).2.mp hz.symm))
  have hZ : 0 ≤ Z := by dsimp [Z]; positivity
  have hR : 0 ≤ R := by linarith only [hGap,hp.2.2.1]
  have hVal : |f (a,p.2)| ≤ B*r^3*Z := by
    simpa only [r,Z,mul_assoc] using
      hBg.2.2.2.1.trans (mul_le_mul_of_nonneg_left (min_le_left _ _) hB.le)
  have hDer : |partialV G f (a,p.2)| ≤ B*r^2*Z := by
    simpa only [r,Z,mul_assoc] using hBg.2.2.2.2.2.1
  have hrv : |partialV G D.radius (a,p.2)| ≤ 1 :=
    abs_le.mpr ⟨by linarith only [hBg.1.1],by linarith only [hBg.1.2.1]⟩
  have hQ : |Q| ≤ (2*B)*(r^2*Real.sqrt r)*Z := by
    dsimp only [Q]
    rw [hdom]
    change |partialV G (fun q => Real.sqrt (D.radius q)*f q) (a,p.2)| ≤ _
    have hf : ContDiffOn ℝ 1 f G :=
      (hs.2.2.2.2.1.of_le (by norm_num)).sub (((garfExact_smooth c).2.of_le (by norm_num)).mono (hdom ▸ hDB))
    rw [sqrtProduct_partialV hs.2.1 (hs.2.2.2.1.of_le (by norm_num))
      hf hpB (fun hz => (hr.ne' hz).elim)]
    rw [show D.radius (a,p.2) = r from rfl]
    have hS : 0 < Real.sqrt r := Real.sqrt_pos.mpr hr
    have hsq := Real.sq_sqrt hr.le
    have h₁ : |f (a,p.2)*partialV G D.radius (a,p.2)/(2*Real.sqrt r)| ≤
        (B/2)*(r^2*Real.sqrt r)*Z := by
      rw [abs_div,abs_mul,abs_of_pos (mul_pos (by norm_num) hS)]
      apply (div_le_iff₀ (mul_pos (by norm_num) hS)).2
      calc
        _ ≤ (B*r^3*Z)*1 := mul_le_mul hVal hrv (abs_nonneg _) (by positivity)
        _ = _ := by linear_combination -B*r^2*Z*hsq
    have h₂ : |Real.sqrt r*partialV G f (a,p.2)| ≤
        B*(r^2*Real.sqrt r)*Z := by
      rw [abs_mul,abs_of_pos hS]
      exact (mul_le_mul_of_nonneg_left hDer hS.le).trans_eq (by ring)
    have hBgConst : 0 ≤ B*(r^2*Real.sqrt r)*Z := by positivity
    rw [mul_comm (partialV G D.radius (a,p.2)) (f (a,p.2))]
    exact (abs_add_le _ _).trans (by linarith only [h₁,h₂,hBgConst])
  have hBound : |Q| ≤ (2*B)*∑ i ∈ ({5} : Finset (Fin 13)),
      r^(tableT2Radius i)*|a|^(tableT2U (c^2) i)*|p.2|^(tableT2V (c^2) i) := by
    rw [improvedWeightedTraceRow _ _ _ _ hr.le]
    exact hQ.trans_eq (by dsimp only [Z]; ring)
  have hh := (HT c eps uIn hc he0 he1 hu (huCut.trans (min_le_right _ _))
    D.OmegaSq D.radius D.phi hs hdB p hp hAbove {5} (2*B) Q QE (1-eps)
    (by positivity) hcoeff hscale hBound).2 R hGap
  rw [improvedWeightedTraceRow _ _ _ _ hR] at hh
  exact hh.trans_eq (by ring)

end CriticalCollapse.Prio7
