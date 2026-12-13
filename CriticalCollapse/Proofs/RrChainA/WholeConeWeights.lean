module

public import CriticalCollapse.Proofs.RrChainA.OverlapPowers
public import CriticalCollapse.Proofs.RrChainA.OverlapGeometry
public import CriticalCollapse.Proofs.RrChainA.ConeChartWeights
public import CriticalCollapse.Proofs.RrChainA.OverlapAtV

@[expose] public section
namespace CriticalCollapse.RrChainA
open Set Elem GammaCe Rrx294 Ria279 Ri211

/-- Graph node RR-65-1 (P63-65-RERUNS L404–415), whole-cone
background supplier. Region I supplies the initial overlap and the complete
landed C0-II theorem supplies Region II. Continuity includes V=0. The
source chart identities are undifferentiated equalities, not estimates;
all quantitative weight inputs are discharged internally. -/
theorem rr651_wholeConeWeights (n : ℕ) (hn : 4 ≤ n) (Λ : ℝ) (hΛ : Λ < 0)
    (Ac : ℝ) (hAc : 0 < Ac) :
    ∃ U > 0, ∃ A ≥ (1 : ℝ), ∀ c : ℝ,
      c^2 = (2*(n : ℝ)-1)/(2*n) → ∀ uIn ∈ Ico (-U) 0,
      ∀ eps : ℝ, 0 < eps → uIn ≤ uEps eps →
      ∀ vC VC V0 : ℝ, VC < 0 → 0 ≤ V0 →
      ∀ (D : NonCollapsingInteriorData (uEps eps) eps Λ)
        (E : NonCollapsingExteriorData D vC VC V0),
      vC = inverseOutgoingChart n VC →
      let S := {p : ℝ × ℝ | uIn ≤ p.1 ∧ p.1 ≤ p.2 ∧ p.2 < 0}
      IsDoubleNullSolution 2 Λ S D.OmegaSq D.radius D.phi →
      HasCenterData S (phiCenterLog c) D.OmegaSq D.radius D.phi →
      HasCurveCData c Λ uIn (regionI c Λ uIn) Ac D.OmegaSq D.radius D.phi →
      (∀ V ∈ Icc VC 0, V < 0 →
        E.radius (uEps eps,V) = D.radius (Eiib299.chartW n (uEps eps,V))) →
      (∀ V ∈ Icc VC 0, V < 0 →
        E.OmegaSq (uEps eps,V) = (2*(n : ℝ)*|V|^(2*(n : ℝ)-1))*
          D.OmegaSq (Eiib299.chartW n (uEps eps,V))) →
      ∀ V ∈ Icc VC 0,
        (A⁻¹*(|uEps eps|^(c^2+2)+|V|^(2*(n : ℝ)-1)) ≤
          2*|uEps eps|^(c^2)/(E.OmegaSq (uEps eps,V)/partialV E.domain E.radius (uEps eps,V)) ∧
         2*|uEps eps|^(c^2)/(E.OmegaSq (uEps eps,V)/partialV E.domain E.radius (uEps eps,V)) ≤
          2*A*(|uEps eps|^(c^2+2)+|V|^(2*(n : ℝ)-1))) ∧
        (A⁻¹*(|uEps eps|^(c^2+2)+|V|^(2*(n : ℝ)-1)) ≤
          partialV E.domain E.radius (uEps eps,V) ∧
         partialV E.domain E.radius (uEps eps,V) ≤
          A*(|uEps eps|^(c^2+2)+|V|^(2*(n : ℝ)-1))) := by
  obtain ⟨UI,hUI,CI,hCI,HI⟩ := rr651_originalRegionWeights n hn Λ hΛ
  obtain ⟨U0,hU0,C0,hC0,H0⟩ := RiiOwnerB.c0EstimatesII_of_centerData n hn Λ hΛ Ac hAc
  obtain ⟨UG,hUG,HG⟩ := RiiOwnerB.globalBootstrap_of_centerData n hn Λ hΛ Ac hAc
  let q : ℝ := (2*(n : ℝ)-1)/(2*n)
  let K : ℝ := (4 : ℝ)^(-2-1/(2*q))*|Λ|^(1/q)
  have hK : 0 < K := by dsimp [K]; have := abs_pos.mpr hΛ.ne; positivity
  let F := 1+K^(-q)
  let AI := 4*(1+CI)*(1+F)*(1+2*(n : ℝ))
  let A := max 1 (max C0 AI)
  let U := min 1 (min UI (min U0 UG))
  have hU : 0 < U := lt_min (by norm_num) (lt_min hUI (lt_min hU0 hUG))
  have hA : 1 ≤ A := le_max_left _ _
  have hA0 : 0 < A := by linarith
  have hC0A : C0 ≤ A := (le_max_left _ _).trans (le_max_right _ _)
  have hAIA : AI ≤ A := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨U,hU,A,hA,?_⟩
  intro c hc uIn huIn eps heps hu vC VC V0 hVC hV0 D E hmatch S hSol hData hCurve hradius hlapse
  have hn1 : 1 ≤ n := by omega
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  have hU1 : U ≤ 1 := min_le_left _ _
  have hUI : U ≤ UI := (min_le_right _ _).trans (min_le_left _ _)
  have hU0' : U ≤ U0 := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hUG' : U ≤ UG := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  have huI : uIn ∈ Ico (-UI) 0 := ⟨by linarith [huIn.1],huIn.2⟩
  have hu0 : uIn ∈ Ico (-U0) 0 := ⟨by linarith [huIn.1],huIn.2⟩
  have huG : uIn ∈ Ico (-UG) 0 := ⟨by linarith [huIn.1],huIn.2⟩
  have hGeo := HG c hc uIn huG D.OmegaSq D.radius D.phi hSol hData hCurve
  have HC := H0 c hc uIn hu0 D.OmegaSq D.radius D.phi hSol hData hCurve
  have hRI := HI c hc uIn huI D.OmegaSq D.radius D.phi hGeo.1 hGeo.2.1
  have hchart := RiiOwnerB.regionII_source_chart_solution hn1 2 hGeo.2.2.1
  let P := regionIIV n c Λ uIn
  let R : ℝ × ℝ → ℝ := fun p => D.radius (Eiib299.chartW n p)
  have hconeChart := rr651_coneChart hn1 D E hVC hV0 hu hmatch hSol hradius hlapse
  have hcB := Phia285.canonicalParameter_bounds hn hc
  have hRID : regionI c Λ uIn ⊆ S := by
    intro p hp
    exact ⟨hp.1,hp.2.2.1,hp.2.2.2.trans_lt
      (Riixi300.xi_vCurve_neg_of_neg hcB.2.2 hΛ hp.2.1)⟩
  have hpartialRI {p : ℝ × ℝ} (hp : p ∈ regionI c Λ uIn) :
      partialV (regionI c Λ uIn) D.radius p = partialV S D.radius p :=
    Model2.partialV_subset hRID hGeo.1.2.1 hp
      (hSol.2.2.2.1.differentiableOn (by norm_num) _ (hRID hp))
  have hT : 0 < |uEps eps| := abs_pos.mpr (uEps_neg heps).ne
  have hT1 : |uEps eps| ≤ 1 := by
    rw [abs_of_neg (uEps_neg heps)]
    linarith [huIn.1]
  let g := fun V => E.OmegaSq (uEps eps,V)/partialV E.domain E.radius (uEps eps,V)
  let d := fun V => partialV E.domain E.radius (uEps eps,V)
  let w := fun V : ℝ => |uEps eps|^(c^2+2)+|V|^(2*(n : ℝ)-1)
  have hgp : ∀ V ∈ Icc VC 0, 0 < g V := fun V hV =>
    div_pos (E.solution.2.2.2.2.2.1 _ (E.cone V ⟨hV.1,hV.2.trans hV0⟩))
      (E.dRadius_pos V ⟨hV.1,hV.2.trans hV0⟩)
  have hb : ∀ V ∈ Ico VC 0,
      (A⁻¹*w V ≤ 2*|uEps eps|^(c^2)/g V ∧
        2*|uEps eps|^(c^2)/g V ≤ 2*A*w V) ∧
      (A⁻¹*w V ≤ d V ∧ d V ≤ A*w V) := by
    intro V hV
    have htrace := hconeChart V hV
    by_cases hside : vCurve c Λ (uEps eps) ≤ inverseOutgoingChart n V
    · have hp : (uEps eps,V) ∈ P := by
        refine ⟨(uEps eps,inverseOutgoingChart n V),
          ⟨hu,uEps_neg heps,hside,htrace.1.2.2⟩,?_⟩
        change (uEps eps,coordV n (inverseOutgoingChart n V)) = (uEps eps,V)
        refine Prod.ext rfl ?_
        rw [inverseOutgoingChart_eq_b0vOfV]
        exact B0.b0Vchart_b0vOfV hn1 hV.2
      let b := V/2
      have hb0 : b < 0 := by dsimp [b]; linarith [hV.2]
      have hVb : V < b := by dsimp [b]; linarith [hV.2]
      have hPV := (RiiOwnerB.regionIIV_vertical hn1 hp).1
      have hseg : ∀ y ∈ Icc V b, (uEps eps,y) ∈ P := by
        intro y hy
        exact (SmallB151.regionIIV_iff hn1 c Λ uIn _).mpr
          ⟨hu,uEps_neg heps,hPV.trans hy.1,hy.2.trans_lt hb0⟩
      have hsegE : ∀ y ∈ Icc V b, (uEps eps,y) ∈ E.domain := fun y hy =>
        E.cone y ⟨hV.1.trans hy.1,(hy.2.trans_lt hb0).le.trans hV0⟩
      have hde : partialV E.domain E.radius (uEps eps,V) = partialV P R (uEps eps,V) := by
        have H := partialV_eq_of_scaled_cone_data (c := 1) hVb hseg hsegE
          (hchart.2.2.2.1.differentiableOn (by norm_num))
          (E.solution.2.2.2.1.differentiableOn (by norm_num))
          (by
            intro y hy
            simpa only [one_mul] using (hradius y
              ⟨hV.1.trans hy.1,(hy.2.trans_lt hb0).le⟩ (hy.2.trans_lt hb0)))
          (show V ∈ Icc V b from ⟨le_rfl,hVb.le⟩)
        simpa only [one_mul] using H
      have hh := HC.2.1 _ hp
      dsimp only at hh
      rw [← hde,← hlapse V (Ico_subset_Icc_self hV) hV.2] at hh
      have hnorm := RrChainC.gammaComparison_normalized hC0 hT (abs_nonneg V)
        (hgp V (Ico_subset_Icc_self hV)) hh.2.1.1 hh.2.1.2
      have hInv : A⁻¹ ≤ C0⁻¹ := inv_anti₀ hC0 hC0A
      have hw : 0 ≤ w V := by dsimp [w]; positivity
      have hNp : 0 ≤ |uEps eps|^(c^2)/g V :=
        (div_pos (Real.rpow_pos_of_pos hT _) (hgp V (Ico_subset_Icc_self hV))).le
      refine ⟨⟨?_,?_⟩,⟨?_,?_⟩⟩
      · have H := (mul_le_mul_of_nonneg_right hInv hw).trans hnorm.1
        rw [mul_div_assoc]
        linarith only [H,hNp]
      · have H := hnorm.2.trans (mul_le_mul_of_nonneg_right hC0A hw)
        rw [mul_div_assoc]
        linarith only [H,hNp]
      · exact (mul_le_mul_of_nonneg_right hInv hw).trans hh.2.2.1.1
      · exact hh.2.2.1.2.trans (mul_le_mul_of_nonneg_right hC0A hw)
    · have hp : (uEps eps,inverseOutgoingChart n V) ∈ regionI c Λ uIn :=
        ⟨hu,uEps_neg heps,htrace.1.2.1,(lt_of_not_ge hside).le⟩
      have hweight := hRI _ hp
      rw [hpartialRI hp] at hweight
      have heK : (4 : ℝ)^zC c*|Λ|^(1/c^2) = K := by unfold K zC; rw [hc]
      have hpK := hp
      rw [regionI_eq_regionK (by linarith only [hcB.1] : 0 < c^2),heK] at hpK
      have hcurve : K*|uEps eps|^(c^2+2) ≤ |inverseOutgoingChart n V| := by
        rw [abs_of_neg htrace.1.2.2]
        linarith only [hpK.2.2.2]
      have H := rr651_overlapAtV hn1 hc hcB.2.1.le hV.2 hT hT1 hK hCI
        (hgp V (Ico_subset_Icc_self hV)) hcurve
        (by simpa only [g,htrace.2.2] using hweight.2.1)
        (by simpa only [g,htrace.2.2] using hweight.2.2)
        hweight.1.1 hweight.1.2 htrace.2.1
      have hFq : 1+K^(-c^2) = F := by simp only [F,hc,q]
      rw [hFq] at H
      have hAI : 0 < AI := lt_of_lt_of_le zero_lt_one H.1
      have hInv : A⁻¹ ≤ AI⁻¹ := inv_anti₀ hAI hAIA
      have hw : 0 ≤ w V := by dsimp only [w]; positivity
      have hlow := mul_le_mul_of_nonneg_right hInv hw
      have hhigh := mul_le_mul_of_nonneg_right hAIA hw
      refine ⟨⟨hlow.trans H.2.1.1,?_⟩,hlow.trans H.2.2.1,H.2.2.2.trans hhigh⟩
      have hh := H.2.1.2
      nlinarith only [hh,hhigh]
  have hcone : MapsTo (fun V : ℝ => (uEps eps,V)) (Icc VC 0) E.domain :=
    fun V hV => E.cone V ⟨hV.1,hV.2.trans hV0⟩
  have hpath : ContinuousOn (fun V : ℝ => (uEps eps,V)) (Icc VC 0) := by fun_prop
  have hdc : ContinuousOn d (Icc VC 0) :=
    (DoubleNull.contDiffOn_partialV (n := 1)
      (E.solution.2.2.2.1.of_le (by norm_num)) E.solution.2.1).continuousOn.comp hpath hcone
  have hgc : ContinuousOn g (Icc VC 0) :=
    (E.solution.2.2.1.continuousOn.comp hpath hcone).div hdc
      (fun V hV => (E.dRadius_pos V ⟨hV.1,hV.2.trans hV0⟩).ne')
  have hnc : ContinuousOn (fun V => 2*|uEps eps|^(c^2)/g V) (Icc VC 0) :=
    continuousOn_const.div hgc (fun V hV => (hgp V hV).ne')
  have hwc : ContinuousOn w (Icc VC 0) := continuousOn_const.add
    (continuous_abs.continuousOn.rpow_const (fun _ _ => Or.inr (by linarith : 0 ≤ 2*(n : ℝ)-1)))
  have hcl : closure (Ico VC 0) = Icc VC 0 := closure_Ico hVC.ne
  intro V hV
  refine ⟨⟨?_,?_⟩,⟨?_,?_⟩⟩
  · exact le_on_closure (fun x hx => (hb x hx).1.1)
      (hcl.symm ▸ hwc.const_mul A⁻¹) (hcl.symm ▸ hnc) (hcl.symm ▸ hV)
  · exact le_on_closure (fun x hx => (hb x hx).1.2)
      (hcl.symm ▸ hnc) (hcl.symm ▸ hwc.const_mul (2*A)) (hcl.symm ▸ hV)
  · exact le_on_closure (fun x hx => (hb x hx).2.1)
      (hcl.symm ▸ hwc.const_mul A⁻¹) (hcl.symm ▸ hdc) (hcl.symm ▸ hV)
  · exact le_on_closure (fun x hx => (hb x hx).2.2)
      (hcl.symm ▸ hdc) (hcl.symm ▸ hwc.const_mul A) (hcl.symm ▸ hV)

end CriticalCollapse.RrChainA
