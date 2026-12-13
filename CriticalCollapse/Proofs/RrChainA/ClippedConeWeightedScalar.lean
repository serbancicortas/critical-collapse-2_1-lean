module

public import CriticalCollapse.Proofs.RrChainA.ClippedConeFlux
public import CriticalCollapse.Proofs.Rij276.CentreWeighted

@[expose] public section
namespace CriticalCollapse.RrChainA
open Set DoubleNull GammaCe GarfExact NCData Elem Ri211 Riabc272 Ria279 Rij276

/-- R63B-1 and Table T2-4. The radius is unchanged on the cone, and
the scalar error scales by (1-\varepsilon). Tangential differentiation
preserves their exact scaling in the two original solution domains. -/
theorem r63b4_coneWeightedScalarScaling {a b eps Λ c : ℝ}
    (D : NonCollapsingSolutionData a b eps Λ) (hD : D.domain ⊆ D0)
    (hE : D.domainEps ⊆ D0) {v : ℝ} (hv : v ∈ Icc a b)
    (hr : 0 < D.radius (a,v)) :
    partialV D.domainEps (weightedScalar D.radiusEps D.phiEps (cEps c eps)) (a,v) =
      (1-eps)*partialV D.domain (weightedScalar D.radius D.phi c) (a,v) := by
  let W := weightedScalar D.radius D.phi c
  let WE := weightedScalar D.radiusEps D.phiEps (cEps c eps)
  have hR : 0 < D.radiusEps (a,v) := by rwa [D.radius_data v hv]
  have hDiff (D' : Set (ℝ × ℝ)) (r φ : ℝ × ℝ → ℝ) (d : ℝ)
      (hD' : D' ⊆ D0) (hrD : ContDiffOn ℝ 1 r D') (hφD : ContDiffOn ℝ 1 φ D')
      (hp : (a,v) ∈ D') (hrp : 0 < r (a,v)) :
      DifferentiableWithinAt ℝ (weightedScalar r φ d) D' (a,v) := by
    have hφG : ContDiffOn ℝ 1 (phi d) D' :=
      (((garfExact_smooth d).2.of_le (by norm_num)).mono hD')
    change DifferentiableWithinAt ℝ (fun p => Real.sqrt (r p)*(φ p-phi d p)) D' (a,v)
    exact ((hrD.differentiableOn one_ne_zero _ hp).sqrt hrp.ne').mul
      ((hφD.sub hφG).differentiableOn one_ne_zero _ hp)
  have hBg := hDiff D.domain D.radius D.phi c hD (D.solution.2.2.2.1.of_le (by norm_num))
    (D.solution.2.2.2.2.1.of_le (by norm_num)) (D.cone _ hv) hr
  have hEps := hDiff D.domainEps D.radiusEps D.phiEps (cEps c eps) hE
    (D.solutionEps.2.2.2.1.of_le (by norm_num)) (D.solutionEps.2.2.2.2.1.of_le (by norm_num))
    (D.coneEps _ hv) hR
  have hScale : EqOn (fun t => WE (a,t)) (fun t => (1-eps)*W (a,t)) (Icc a b) := by
    intro t ht
    dsimp [WE,W,weightedScalar]
    rw [D.radius_data t ht,D.scalar_data t ht]
    unfold GarfExact.phi cEps
    ring
  exact (uniqueDiffOn_Icc D.hab v hv).eq_deriv _
    (trace_hasDerivWithinAt D.coneEps hEps)
    (((trace_hasDerivWithinAt D.cone hBg).const_mul (1-eps)).congr_of_mem hScale hv)

/-- R63B-4 K1e, Table T2-4. The prescribed cone derivative has the
two source weights at the bulk point, with the converted radius.
The cone carrier contains the exact scalar and radius data. -/
theorem r63b4_coneWeightedScalarBound {n : ℕ} {Λ : ℝ} (hn : 4 ≤ n) (hΛ : Λ < 0) :
    ∃ B > 0, ∃ U > 0, ∃ epsB > 0, epsB ≤ 1/16 ∧
      ∀ c eps uIn b : ℝ, c^2 = (2*(n : ℝ)-1)/(2*(n : ℝ)) →
      0 < eps → eps ≤ epsB → uIn < 0 → |uIn| ≤ U →
      ∀ D : NonCollapsingSolutionData (uEps eps) b eps Λ,
        D.domain = regionK (c^2) (curveCoeffEps c Λ 0) uIn →
        HasCenterData D.domain (phiCenterLog c) D.OmegaSq D.radius D.phi →
        D.domainEps ⊆ D0 →
        ∀ p ∈ regionIEps uIn (uEps eps) c Λ eps, uEps eps < p.2 → p.2 ≤ b →
        ∀ R : ℝ, (p.2-p.1)/4 ≤ R →
        let d := (cEps c eps)^2
        let δ := (1-d)*(3+2*d)/2
        |partialV D.domainEps (weightedScalar D.radiusEps D.phiEps (cEps c eps))
          (uEps eps,p.2)| ≤
          B*Real.sqrt R*(|p.1|^(d+1)*|p.2|^(-d)+|p.1|^δ) := by
  obtain ⟨_,_,C,hC,U0,hU0,_,H⟩ := rr63aU_estimates7 hn hΛ
  obtain ⟨UT,hUT,_,eb,heb,heb16,HT⟩ := r63b2_actualTable hn hΛ
  refine ⟨(2:ℝ)^60*C,by positivity,min U0 UT,lt_min hU0 hUT,eb,heb,heb16,?_⟩
  intro c eps uIn b hc heps hcut hu hU D hDom hd hDE p hp ha hb R hR d δ
  let DB := regionK (c^2) (curveCoeffEps c Λ 0) uIn
  have hparam : (c^2,curveCoeffEps c Λ 0) ∈ campaignParameters n Λ := by
    simpa only [cEps,sub_zero,one_mul] using
      r63b3srcClipped_epsParameters8 hn hΛ hc (by norm_num : (0 : ℝ) ≤ 0)
        (by norm_num : (0 : ℝ) ≤ 1/16)
  have hDd : D.domain ⊆ D0 := by
    rw [hDom]
    exact regionK_subset_D0 ((riaBc_campaign_compact (by omega : 2 ≤ n) hΛ).2 hparam).2.2
  have hSol : IsDoubleNullSolution 2 Λ DB D.OmegaSq D.radius D.phi := by
    rw [show DB = D.domain from hDom.symm]
    exact ⟨le_rfl,D.solution.2.1,D.solution.2.2.1.of_le (by norm_num),
      D.solution.2.2.2.1.of_le (by norm_num),D.solution.2.2.2.2.1.of_le (by norm_num),
      D.solution.2.2.2.2.2⟩
  have hData : HasCenterData DB (phiCenterLog c) D.OmegaSq D.radius D.phi := by
    simpa only [DB,← hDom] using hd
  have hv : p.2 ∈ Icc (uEps eps) b := ⟨ha.le,hb⟩
  have hq : (uEps eps,p.2) ∈ DB := by
    simpa only [DB,← hDom] using D.cone _ hv
  have hRad := hd.1 _ (D.cone _ hv)
  have hRp : 0 < D.radius (uEps eps,p.2) :=
    lt_of_le_of_ne hRad.1 (fun he => ha.ne (hRad.2.mp he.symm))
  let Q := partialV D.domain (weightedScalar D.radius D.phi c) (uEps eps,p.2)
  let QE := partialV D.domainEps (weightedScalar D.radiusEps D.phiEps (cEps c eps))
    (uEps eps,p.2)
  have hScale : QE = (1-eps)*Q := r63b4_coneWeightedScalarScaling D hDd hDE hv hRp
  have hcoeff : |1-eps| ≤ 1 := by
    rw [abs_of_nonneg (by linarith only [hcut.trans heb16])]
    linarith only [heps]
  let i : Fin 13 := 3
  let j : Fin 13 := 4
  have hij : i ≠ j := by decide
  have hrow := (H c (curveCoeffEps c Λ 0) uIn hparam hu (hU.trans (min_le_left _ _))
    D.OmegaSq D.radius D.phi hSol hData).2.1 (uEps eps,p.2) hq
  have hBQ : |Q| ≤ C*Real.sqrt (D.radius (uEps eps,p.2))*
      (|uEps eps| *(|uEps eps|/|p.2|)^(c^2)+|uEps eps|^((1-c^2)*(3+2*c^2)/2)) := by
    dsimp only [Q]
    rw [hDom]
    exact hrow.2.2.2.2.1
  have hu0 := abs_pos.mpr (uEps_neg heps).ne
  have hmonomial : |uEps eps| *(|uEps eps|/|p.2|)^(c^2) =
      |uEps eps|^(c^2+1)*|p.2|^(-c^2) := by
    rw [Real.div_rpow (abs_nonneg _) (abs_nonneg _),Real.rpow_neg (abs_nonneg _)]
    rw [Real.rpow_add hu0,Real.rpow_one]
    ring
  rw [hmonomial] at hBQ
  have hTable := HT c eps uIn hc heps hcut hu (hU.trans (min_le_right _ _))
    D.OmegaSq D.radius D.phi hSol hData p hp ha {i,j} C Q QE (1-eps) hC.le hcoeff hScale
    (by
      rw [Finset.sum_insert (by simpa only [Finset.mem_singleton] using hij),Finset.sum_singleton]
      simpa [i,j,tableT2Radius,tableT2U,tableT2V,Real.sqrt_eq_rpow,mul_add,mul_assoc] using hBQ)
  have hFinal := hTable.2 R hR
  rw [Finset.sum_insert (by simpa only [Finset.mem_singleton] using hij),Finset.sum_singleton] at hFinal
  simpa [i,j,tableT2Radius,tableT2U,tableT2V,Real.sqrt_eq_rpow,d,δ,mul_add,mul_assoc] using hFinal

end CriticalCollapse.RrChainA
