module

public import CriticalCollapse.Proofs.RrChainA.HigherWeightedCone
public import CriticalCollapse.Proofs.RrChainA.ClippedUniform
public import CriticalCollapse.Proofs.RrChainA.WeightedSecondConeBound
public import CriticalCollapse.Proofs.Ria279.C2TransportSource

@[expose] public section
namespace CriticalCollapse.RrChainA
open Set DoubleNull GammaCe GarfExact NCData Elem Ri211 Riabc272 Ria279 Rij276 Rrx294

/-- K5b cone data, Table T2-7, with the converted epsilon-radius
weight and the exact tangential scalar scaling. -/
theorem r63b4_secondWeightedConeBound {n : ℕ} {Λ : ℝ} (hn : 4 ≤ n) (hΛ : Λ < 0) :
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
        |partialV D.domainEps (partialV D.domainEps (weightedScalar D.radiusEps D.phiEps (cEps c eps)))
          (uEps eps,p.2)| ≤
          B*(R*Real.sqrt R)*(|p.1|^d*|p.2|^(-d-1)) := by
  obtain ⟨_,_,C,hC,U0,hU0,_,H⟩ := rr63aU_estimates7 hn hΛ
  obtain ⟨UT,hUT,_,eb,heb,heb16,HT⟩ := r63b2_actualTable hn hΛ
  obtain ⟨_,_,US,hUS,_,HS⟩ := r63b3_clippedUniform (C := 1) (F := 0) hn hΛ zero_le_one le_rfl
  let M := 3*C+C*C
  have hM : 0 < M := by dsimp [M]; positivity
  refine ⟨(2:ℝ)^60*M,by positivity,min U0 (min UT US),lt_min hU0 (lt_min hUT hUS),eb,heb,heb16,?_⟩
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
  let Q := partialV D.domain (partialV D.domain (weightedScalar D.radius D.phi c)) (uEps eps,p.2)
  let QE := partialV D.domainEps (partialV D.domainEps
    (weightedScalar D.radiusEps D.phiEps (cEps c eps))) (uEps eps,p.2)
  have hScale : QE = (1-eps)*Q := (r63b4_higherWeightedConeScaling D hDd hDE hd _ ⟨ha,hb⟩).1
  have hcoeff : |1-eps| ≤ 1 := by
    rw [abs_of_nonneg (by linarith only [hcut.trans heb16])]
    linarith only [heps]
  let i : Fin 13 := 7
  let q := (uEps eps,p.2)
  let f := fun p => D.phi p-phi c p
  let r := D.radius q
  let S := Real.sqrt r
  let X := (|q.1| / |q.2|)^(c^2)
  let Z := |q.1|^(c^2-1/2)*|q.2|^(-c^2-1/2)
  have hX : 0 ≤ X := by dsimp [X]; positivity
  have hZ : 0 ≤ Z := by dsimp [Z]; positivity
  have hS : 0 < S := Real.sqrt_pos.2 hRp
  have hSS : S^2 = r := Real.sq_sqrt hRp.le
  have hS4 : S^4 = r^2 := by rw [show S^4 = (S^2)^2 by ring,hSS]
  have hS6 : S^6 = r^3 := by rw [show S^6 = (S^2)^3 by ring,hSS]
  have hRows := H c (curveCoeffEps c Λ 0) uIn hparam hu (hU.trans (min_le_left _ _))
    D.OmegaSq D.radius D.phi hSol hData
  have hiRow := hRows.2.2.1.1 q hq
  have h2Row := hRows.2.2.1.2.2.1 q hq
  have hRv := hRows.2.2.1.2.1 q hq
  have hq0 := hDd (D.cone _ hv)
  have hqU := hq0.1.trans_lt hq0.2
  have hUpos := abs_pos.mpr hqU.ne
  have hVpos := abs_pos.mpr hq0.2.ne
  have hVU : |q.2| ≤ |q.1| := by rw [abs_of_neg hq0.2,abs_of_neg hqU]; exact neg_le_neg hq0.1
  have hZV : Z*|q.2| ≤ X := (ribB15_weights (d := c^2) hVpos hVU).2.2.1
  have hZT := (le_div_iff₀ hVpos).2 hZV
  have hW : |q.1|^(c^2)*|q.2|^(-c^2-1) = X/|q.2| := c2phiMain_T_weight hUpos hVpos
  have heX : (|q.1| / |q.2|)^(c^2+1) = X*|q.1| / |q.2| := by
    dsimp [X]
    rw [Real.rpow_add_one (div_pos hUpos hVpos).ne']
    ring
  have hV : |partialV D.domain D.radius q| ≤ 1 := by
    rw [hDom,abs_of_nonneg ((by norm_num : (0 : ℝ) ≤ 1/4).trans hiRow.1.1)]
    exact hiRow.1.2.1.trans (by norm_num)
  have hrU : r ≤ |q.1| := by
    rw [abs_of_neg hqU]
    have hRad : r ≤ 3*(q.2-q.1)/4 := hiRow.1.2.2.2.2.2.1
    have hqNeg : q.2 < 0 := hq0.2
    linarith only [hRad,hqNeg,hqU]
  let K := curveCoeffEps c Λ 0
  obtain ⟨hc0,hc1,hK⟩ := (riaBc_campaign_compact (by omega : 2 ≤ n) hΛ).2 hparam
  have hSmallCut := ((HS (c^2) K hparam).2.2.2.2.1 |uIn| (abs_pos.mpr hu.ne)
    ((hU.trans (min_le_right _ _)).trans (min_le_right UT US))).2.1
  have hsmall : S^2*|q.1| *Z*|q.2| ≤ 1 := by
    have hh := riaEs_region_small (sq_nonneg c) hc1 hK zero_le_one hu hSmallCut hq
    have huSmall : |q.1|^2*X ≤ 1/64 := by simpa only [one_mul] using hh
    calc
      _ = (r*|q.1|)*(Z*|q.2|) := by rw [hSS]; ring
      _ ≤ (|q.1| *|q.1|)*X := mul_le_mul
        (mul_le_mul_of_nonneg_right hrU hUpos.le) hZV (by positivity) (by positivity)
      _ ≤ _ := by rw [← pow_two]; exact huSmall.trans (by norm_num)
  have hfb : |f q| ≤ C*r^3*Z := by
    have hh := hiRow.2.2.2.1.trans (mul_le_mul_of_nonneg_left (min_le_left _ _) hC.le)
    simpa only [mul_assoc] using hh
  have hfb' : |f q| ≤ C*r^2*Z*|q.2| := by
    have hh := hiRow.2.2.2.1.trans (mul_le_mul_of_nonneg_left (min_le_right _ _) hC.le)
    change |f q| ≤ C*(r^2*Z*|q.2|) at hh
    simpa only [mul_assoc] using hh
  have hfv : |partialV D.domain f q| ≤ C*r^2*Z := by
    rw [hDom]
    simpa only [mul_assoc] using hiRow.2.2.2.2.2.1
  have hfvv : |partialV D.domain (partialV D.domain f) q| ≤ C*r*X/|q.2| := by
    rw [hDom]
    calc
      _ ≤ C*r*|q.1|^(c^2)*|q.2|^(-c^2-1) := h2Row.2.2.1
      _ = _ := by rw [mul_assoc (C*r),hW,mul_div_assoc]
  have hrvv : |partialV D.domain (partialV D.domain D.radius) q| ≤ C*r*X*|q.1| / |q.2| := by
    rw [hDom]
    calc
      _ ≤ C*r*(|q.1| / |q.2|)^(c^2+1) := hRv.2.2.2.2
      _ = _ := by rw [heX]; ring
  have hDiffF : ContDiffOn ℝ 2 f D.domain :=
    (D.solution.2.2.2.2.1.of_le (by norm_num)).sub
      (((garfExact_smooth c).2.of_le (by norm_num)).mono hDd)
  have hProd := sqrtProduct_secondV D.solution.2.1
    (D.solution.2.2.2.1.of_le (by norm_num)) hDiffF (D.cone _ hv) hRp
  have hBQ : |Q| ≤ M*S^3*|q.1|^(c^2)*|q.2|^(-c^2-1) := by
    change |partialV D.domain (partialV D.domain (fun p => Real.sqrt (D.radius p)*f p)) q| ≤ _
    rw [hProd, mul_assoc (M*S^3),hW,← mul_div_assoc]
    have hh := r63b4_weightedSecondLeibnizBound (S := S) hS hUpos.le hVpos hX hZ hC.le hC.le
      hZT hsmall (by simpa only [hS6] using hfb) (by simpa only [hS4] using hfb')
      (by simpa only [hS4] using hfv) (by simpa only [hSS] using hfvv) hV
      (by simpa only [hSS] using hrvv)
    simpa only [M,mul_assoc,div_eq_mul_inv] using hh
  have hPow (x : ℝ) (hx : 0 ≤ x) : (Real.sqrt x)^3 = x^(3/2:ℝ) := by
    rw [Real.sqrt_eq_rpow,← Real.rpow_natCast,← Real.rpow_mul hx]
    norm_num
  rw [hPow r hRp.le] at hBQ
  have hTable := HT c eps uIn hc heps hcut hu
    ((hU.trans (min_le_right _ _)).trans (min_le_left UT US))
    D.OmegaSq D.radius D.phi hSol hData p hp ha {i} M Q QE (1-eps)
    hM.le hcoeff hScale
    (by simpa [i,tableT2Radius,tableT2U,tableT2V,r,q,mul_assoc] using hBQ)
  have hFinal := hTable.2 R hR
  have hR0 : 0 ≤ R := by linarith only [hR,hp.2.2.1]
  have hRS : (Real.sqrt R)^3 = R*Real.sqrt R := by
    rw [show (Real.sqrt R)^3 = (Real.sqrt R)^2*Real.sqrt R by ring,Real.sq_sqrt hR0]
  rw [← hRS,hPow R hR0]
  simpa [i,d,tableT2Radius,tableT2U,tableT2V,mul_assoc] using hFinal

end CriticalCollapse.RrChainA
