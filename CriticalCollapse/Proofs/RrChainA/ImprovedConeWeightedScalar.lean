module

public import CriticalCollapse.Proofs.RrChainA.ClippedConeWeightedScalar

@[expose] public section
namespace CriticalCollapse.RrChainA
open Set DoubleNull GammaCe GarfExact NCData Elem Ri211 Riabc272 Ria279 Rij276

/-- K4c, Table T2-5, on the prescribed cone. The improved cubic and
first outgoing background rows give the weighted derivative by the
product rule, then the exact cone scaling and table conversion apply. -/
theorem r63b4_improvedConeWeightedScalarBound {n : ℕ} {Λ : ℝ} (hn : 4 ≤ n) (hΛ : Λ < 0) :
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
        |partialV D.domainEps (weightedScalar D.radiusEps D.phiEps (cEps c eps))
          (uEps eps,p.2)| ≤
          B*(R^2*Real.sqrt R)*(|p.1|^(d-1/2)*|p.2|^(-d-1/2)) := by
  obtain ⟨_,_,C,hC,U0,hU0,_,H⟩ := rr63aU_estimates7 hn hΛ
  obtain ⟨UT,hUT,_,eb,heb,heb16,HT⟩ := r63b2_actualTable hn hΛ
  refine ⟨(2:ℝ)^60*(2*C),by positivity,min U0 UT,lt_min hU0 hUT,eb,heb,heb16,?_⟩
  intro c eps uIn b hc heps hcut hu hU D hDom hd hDE p hp ha hb R hR d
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
  let i : Fin 13 := 5
  let q := (uEps eps,p.2)
  let f := fun p => D.phi p-phi c p
  let r := D.radius q
  let Z := |q.1|^(c^2-1/2)*|q.2|^(-c^2-1/2)
  have hZ : 0 ≤ Z := by dsimp [Z]; positivity
  have hSr := Real.sqrt_pos.2 hRp
  have hrow := (H c (curveCoeffEps c Λ 0) uIn hparam hu (hU.trans (min_le_left _ _))
    D.OmegaSq D.radius D.phi hSol hData).2.2.1.1 q hq
  have hV : |partialV D.domain D.radius q| ≤ 3/4 := by
    rw [hDom]
    rw [abs_of_nonneg ((by norm_num : (0 : ℝ) ≤ 1/4).trans hrow.1.1)]
    exact hrow.1.2.1
  have hfb : |f q| ≤ C*r^3*Z := by
    calc
      _ ≤ C*min (r^3*Z) (r^2*Z*|q.2|) := hrow.2.2.2.1
      _ ≤ C*(r^3*Z) := mul_le_mul_of_nonneg_left (min_le_left _ _) hC.le
      _ = _ := by ring
  have hfv : |partialV D.domain f q| ≤ C*r^2*Z := by
    rw [hDom]
    simpa only [mul_assoc] using hrow.2.2.2.2.2.1
  have hDiffF : ContDiffOn ℝ 1 f D.domain :=
    (D.solution.2.2.2.2.1.of_le (by norm_num)).sub
      (((garfExact_smooth c).2.of_le (by norm_num)).mono hDd)
  have hProd := sqrtProduct_partialV D.solution.2.1
    (D.solution.2.2.2.1.of_le (by norm_num)) hDiffF (D.cone _ hv)
    (fun h => (hRp.ne' h).elim)
  have hBQ : |Q| ≤ 2*C*(r^2*Real.sqrt r)*Z := by
    change |partialV D.domain (fun p => Real.sqrt (D.radius p)*f p) q| ≤ _
    rw [hProd]
    calc
      _ ≤ Real.sqrt r*|partialV D.domain f q|+
          |partialV D.domain D.radius q| * |f q|/(2*Real.sqrt r) := by
        have hh := abs_add_le (Real.sqrt r*partialV D.domain f q)
          (partialV D.domain D.radius q*f q/(2*Real.sqrt r))
        rw [abs_mul,abs_of_nonneg hSr.le,abs_div,abs_mul,
          abs_of_nonneg (by positivity : 0 ≤ 2*Real.sqrt r)] at hh
        exact hh
      _ ≤ Real.sqrt r*(C*r^2*Z)+(3/4)*(C*r^3*Z)/(2*Real.sqrt r) := by
        have hf' := abs_nonneg (f q)
        have hr' : 0 < r := hRp
        gcongr
      _ ≤ _ := by
        have hr' : 0 < r := hRp
        apply (mul_le_mul_iff_right₀ (show 0 < 2*Real.sqrt r by positivity)).1
        have hS := Real.sq_sqrt hr'.le
        field_simp [hSr.ne']
        rw [hS]
        nlinarith only [mul_nonneg hr'.le hZ]
  have hPow (x : ℝ) (hx : 0 ≤ x) : x^2*Real.sqrt x = x^(5/2:ℝ) := by
    rw [Real.sqrt_eq_rpow,← Real.rpow_natCast,← Real.rpow_add' hx]
    · norm_num
    · norm_num
  rw [hPow r hRp.le] at hBQ
  have hTable := HT c eps uIn hc heps hcut hu (hU.trans (min_le_right _ _))
    D.OmegaSq D.radius D.phi hSol hData p hp ha {i} (2*C) Q QE (1-eps)
      (by positivity) hcoeff hScale
      (by simpa [i,tableT2Radius,tableT2U,tableT2V,r,Z,q,mul_assoc] using hBQ)
  have hFinal := hTable.2 R hR
  have hR0 : 0 ≤ R := by linarith only [hR,hp.2.2.1]
  rw [hPow R hR0]
  simpa [i,d,tableT2Radius,tableT2U,tableT2V,mul_assoc] using hFinal

end CriticalCollapse.RrChainA
