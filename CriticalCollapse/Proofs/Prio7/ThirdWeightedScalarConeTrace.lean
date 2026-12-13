module

public import CriticalCollapse.Proofs.Prio7.WeightedThirdConeProduct
public import CriticalCollapse.Proofs.Prio7.ClippedScalarConeTrace
public import CriticalCollapse.Proofs.RrChainA.HigherWeightedCone
public import CriticalCollapse.Proofs.RrChainA.ClippedUniform

@[expose] public section
namespace CriticalCollapse.Prio7
open Set DoubleNull NCData Elem GammaCe Ri211 Riabc272 Ria279 RrChainA GarfExact Rij276

/-- R63B-2 T2-8 and R63B-4 K6b (RR-63B-STEPS §§2 and 5.2).
The third weighted scalar jet on the actual outgoing data cone has
the transferred source weight at the clipped incoming start. -/
theorem r63b2_thirdWeightedScalarConeTrace {n : ℕ} {Λ : ℝ} (hn : 4 ≤ n) (hΛ : Λ < 0) :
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
      let we := fun q => Real.sqrt (D.radiusEps q)*fe q
      |partialV D.domainEps (partialV D.domainEps (partialV D.domainEps we)) (uEps eps,p.2)| ≤
        C*Real.sqrt R*(|p.1|^(ce^2+1)*|p.2|^(-ce^2-2)) := by
  obtain ⟨_,_,B,hB,UB,hUB,_,HB⟩ := rr63aU_estimates7 hn hΛ
  obtain ⟨UT,hUT,_,e,he,he16,HT⟩ := r63b2_actualTable hn hΛ
  obtain ⟨_,_,US,hUS,_,HS⟩ := r63b3_clippedUniform hn hΛ (C := 1) (F := 0) (by norm_num) le_rfl
  let B' := 4*B+3*B^2
  refine ⟨(2:ℝ)^60*B',by dsimp [B']; positivity,min UB (min UT US),
    lt_min hUB (lt_min hUT hUS),e,he,he16,?_⟩
  intro c eps uIn top hc he0 he1 hu huCut D hdom hd hDE p hp hAbove hTop R hGap ce fe we
  have hUB' := huCut.trans (min_le_left UB _)
  have hUT' := huCut.trans ((min_le_right UB _).trans (min_le_left UT US))
  have hUS' := huCut.trans ((min_le_right UB _).trans (min_le_right UT US))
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
  let q := (a,p.2)
  let f := fun z => D.phi z-phi c z
  let w := fun z => Real.sqrt (D.radius z)*f z
  let U := |a|
  let V := |p.2|
  let X := (U/V)^(c^2)
  let Z := U^(c^2-1/2)*V^(-c^2-1/2)
  have hq : q ∈ G := hpB
  have hq₀ := hDB (hdom.symm ▸ hpB)
  have hU : 0 < U := abs_pos.mpr (uEps_neg he0).ne
  have hV : 0 < V := abs_pos.mpr hq₀.2.ne
  have hVU : V ≤ U := by
    dsimp only [V,U]
    rw [abs_of_neg hq₀.2,abs_of_neg (uEps_neg he0)]
    exact neg_le_neg hAbove.le
  have hX : 0 ≤ X := by dsimp [X]; positivity
  have hZ : 0 ≤ Z := by dsimp [Z]; positivity
  have hZT : Z ≤ X/V := (le_div_iff₀ hV).2
    (ribB15_weights (d := c^2) hV hVU).2.2.1
  have hR : 0 < D.radius q := lt_of_le_of_ne (hdB.1 q hq).1
    (fun h => hAbove.ne ((hdB.1 q hq).2.mp h.symm))
  have huS : U ≤ US := by
    dsimp only [U]
    rw [abs_of_neg (uEps_neg he0)]
    rw [abs_of_neg hu] at hUS'
    exact (neg_le_neg hq.1).trans hUS'
  have hK := ((riaBc_campaign_compact (by omega : 2 ≤ n) hΛ).2 hparam).2.2
  have hsmall : U^2*X ≤ 1 := by
    have ht := ((HS _ _ hparam).2.2.2.2.1 U hU huS).2.1
    have hh := (riaEs_region_weight (sq_nonneg c) hK hq).trans
      (by simpa only [one_mul,epsilonK] using ht)
    exact hh.trans (by norm_num)
  obtain ⟨_,_,⟨HI,HC,H₂,_⟩,HL,H₃,_⟩ := HB c K uIn hparam hu hUB'
    D.OmegaSq D.radius D.phi hs hdB
  obtain ⟨⟨hRv₀,hRv₁,_,_,_,hRhi,_,_⟩,_,_,hF₀,_,hFV,_⟩ := HI q hq
  have hRU : D.radius q ≤ U := by
    dsimp only [U]
    rw [abs_of_neg (uEps_neg he0)]
    change D.radius q ≤ -a
    change D.radius q ≤ 3*(p.2-a)/4 at hRhi
    linarith only [hRhi,hq₀.2,uEps_neg he0]
  have hS₁ : (D.radius q)^2*X ≤ 1 :=
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hR.le hRU 2) hX).trans hsmall
  have hS₂ : D.radius q*U*Z*V ≤ 1 := by
    have h₁ := mul_le_mul_of_nonneg_left ((le_div_iff₀ hV).1 hZT) (show 0 ≤ D.radius q*U by positivity)
    have h₂ := mul_le_mul_of_nonneg_right hRU (show 0 ≤ U*X by positivity)
    nlinarith only [h₁,h₂,hsmall]
  have hRv : |partialV G D.radius q| ≤ 1 :=
    abs_le.mpr ⟨by linarith only [hRv₀],by linarith only [hRv₁]⟩
  have hT₁ : U^(c^2)*V^(-c^2-1) = X/V := c2phiMain_T_weight hU hV
  have hfVV' : |partialV G (partialV G f) q| ≤ B*D.radius q*X/V := by
    have hh := (H₂ q hq).2.2.1
    change |partialV G (partialV G f) q| ≤ B*D.radius q*U^(c^2)*V^(-c^2-1) at hh
    rw [mul_assoc (B*D.radius q),hT₁,← mul_div_assoc] at hh
    exact hh
  have hT₂ : U^(c^2+1)*V^(-c^2-2) = X*U/V^2 :=
    (ribF2_finalWeight (d := c^2) hU hV).symm
  have hfVVV := H₃.2.1 q hq
  change |partialV G (partialV G (partialV G f)) q| ≤ B*U^(c^2+1)*V^(-c^2-2) at hfVVV
  have hfVVV' : |partialV G (partialV G (partialV G f)) q| ≤ B*X*U/V^2 := by
    rwa [mul_assoc,hT₂,← mul_div_assoc,← mul_assoc] at hfVVV
  have hRvv := (HC q hq).2.2.2.2
  change |partialV G (partialV G D.radius) q| ≤ B*D.radius q*(U/V)^(c^2+1) at hRvv
  have eh : (U/V)^(c^2+1) = X*U/V := by
    dsimp only [X]
    rw [Real.rpow_add_one (div_pos hU hV).ne']
    ring
  have hRvv' : |partialV G (partialV G D.radius) q| ≤ B*D.radius q*X*U/V :=
    hRvv.trans_eq (by rw [eh]; ring)
  have hRvvv := (HL q hq).2.2.2.2.2.2.1
  change |partialV G (partialV G (partialV G D.radius)) q| ≤ B*U^(c^2+2)*V^(-c^2-2) at hRvvv
  have e₂ : U^(c^2+2)*V^(-c^2-2) = X*(U/V)^2 := by
    calc
      _ = (U/V)^(c^2+2) := by
        rw [Real.div_rpow hU.le hV.le,div_eq_mul_inv,← Real.rpow_neg hV.le]
        congr 1
        ring
      _ = _ := by dsimp only [X]; rw [Real.rpow_add (div_pos hU hV),Real.rpow_two]
  have hRvvv' : |partialV G (partialV G (partialV G D.radius)) q| ≤ B*X*(U/V)^2 := by
    rw [mul_assoc,e₂] at hRvvv
    exact hRvvv.trans_eq (by ring)
  have hs₃ : IsDoubleNullSolution 3 Λ G D.OmegaSq D.radius D.phi := hdom ▸ D.solution
  have hF₃ : ContDiffOn ℝ 3 f G := hs₃.2.2.2.2.1.sub
    (((garfExact_smooth c).2.of_le (by norm_num)).mono (hdom ▸ hDB))
  have hProd := r63b2_weightedThirdConeProduct hs.2.1 (hs₃.2.2.2.1.of_le (by norm_num)) hF₃
    hq hR hU.le hV hVU hX hZ hB.le hZT hS₁ hS₂ hF₀ hFV hfVV' hfVVV' hRv hRvv' hRvvv'
  let Q := partialV D.domain (partialV D.domain (partialV D.domain w)) q
  let QE := partialV D.domainEps (partialV D.domainEps (partialV D.domainEps we)) q
  have hScale : QE = (1-eps)*Q :=
    (r63b4_higherWeightedConeScaling D hDB hDE hd p.2 ⟨hAbove,hTop⟩).2
  have hCoeff : |1-eps| ≤ 1 := abs_le.mpr
    ⟨by linarith only [he1.trans he16],by linarith only [he0]⟩
  have hWeight (x u v d : ℝ) :
      (∑ i ∈ ({8} : Finset (Fin 13)),
        x^(tableT2Radius i)*|u|^(tableT2U d i)*|v|^(tableT2V d i)) =
        Real.sqrt x*(|u|^(d+1)*|v|^(-d-2)) := by
    simp only [Finset.sum_singleton]
    norm_num [tableT2Radius,tableT2U,tableT2V,Real.sqrt_eq_rpow]
    ring
  have hBound : |Q| ≤ B'*∑ i ∈ ({8} : Finset (Fin 13)),
      (D.radius q)^(tableT2Radius i)*|a|^(tableT2U (c^2) i)*|p.2|^(tableT2V (c^2) i) := by
    rw [hWeight]
    dsimp only [Q]
    rw [hdom]
    refine hProd.trans_eq ?_
    change (4*B+3*B^2)*Real.sqrt (D.radius q)*X*U/V^2 =
      B'*(Real.sqrt (D.radius q)*(U^(c^2+1)*V^(-c^2-2)))
    rw [hT₂]
    dsimp only [B']
    ring
  have hh := (HT c eps uIn hc he0 he1 hu hUT'
    D.OmegaSq D.radius D.phi hs hdB p hp hAbove {8} B' Q QE (1-eps)
    (by dsimp [B']; positivity) hCoeff hScale hBound).2 R hGap
  rw [hWeight] at hh
  exact hh.trans_eq (by ring)

end CriticalCollapse.Prio7
