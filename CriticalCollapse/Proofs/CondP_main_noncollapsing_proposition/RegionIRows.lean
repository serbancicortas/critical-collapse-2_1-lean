module

public import CriticalCollapse.Proofs.CondP_main_noncollapsing_proposition.FirstStripMatching
public import CriticalCollapse.Proofs.CondP_main_noncollapsing_proposition.RegionITransport
public import CriticalCollapse.Proofs.CondP_region_i_epsilon_proposition.LossWeights
public import CriticalCollapse.Proofs.RiEps.BondiFieldBridge
public import CriticalCollapse.Proofs.B0ChainB.PaperChart
public import CriticalCollapse.Proofs.RiiOwnerA.ContinuationGeometry
public import CriticalCollapse.Proofs.Skel.P_region_i_epsilon_proposition

@[expose] public section

namespace CriticalCollapse.Cond

open Set B0 B0x287 DoubleNull Elem Geom LocRi191 NCData

set_option autoImplicit false

/-- The audited Region I rows on the restriction of the common solution.
Both Bondi charts are compared to their original double-null carriers. -/
theorem mainNoncollapsing_regionIRows
    (hRegion : Skel.P_region_i_epsilon_proposition)
    (n : ℕ) (hn : 4 ≤ n) (Λ : ℝ) (hΛ : Λ < 0) :
    let c := b0c n
    ∃ η₀ > 0, ∀ η ∈ Ioo (0 : ℝ) η₀,
    ∃ U > 0, ∃ C > 0,
    ∀ a ∈ Ico (-U) 0, ∀ V₀ > (0 : ℝ),
    ∃ εRegion > 0, ∀ Cbg > (0 : ℝ),
    ∀ Ωb rb φb Ω2 r φ : ℝ × ℝ → ℝ,
    IsDoubleNullSolution 3 Λ (b0P n a V₀) Ωb rb φb →
    IsSection3to5Background n c Λ a V₀ Cbg
      (paperLapse n Ωb) (rb ∘ toUV n) (φb ∘ toUV n) Ωb rb φb →
    let D_bg := b0D a
    IsDoubleNullSolution 3 Λ D_bg Ω2 r φ →
    (∀ p ∈ D_bg, 0 < partialV D_bg r p) →
    EqOn (paperLapse n Ωb) Ω2 D_bg → EqOn (rb ∘ toUV n) r D_bg → EqOn (φb ∘ toUV n) φ D_bg →
    ∀ ε ∈ Ioo (0 : ℝ) (min εRegion (eps1 a)),
    let uEps := uEpsVal ε
    let cε := (1 - ε) * c
    let αε := alphaC cε
    let α := alphaC c
    let N : ℝ := n
    let vEps := vCurve cε Λ uEps
    let RIε := regionIEpsSet c Λ a ε
    let D1 := kM a uEps vEps
    ∀ Ω2ε rε φε : ℝ × ℝ → ℝ,
    a < uEps → RIε ⊆ D1 →
    D1 ⊆ closure (interior D1) →
    IsDoubleNullSolution 3 Λ D1 Ω2ε rε φε →
    HasCenterData D1 (phiCenterLog cε) Ω2ε rε φε →
    (∀ p ∈ D1, 0 < partialV D1 rε p) →
    (∀ v ∈ Icc uEps vEps, rε (uEps,v) = r (uEps,v) ∧ φε (uEps,v) = (1-ε) * φ (uEps,v)) →
          (∀ p ∈ RIε,
            let φtε : ℝ × ℝ → ℝ := fun q => φε q - garfinklePhi cε q
            let γε := lapseGamma D1 Ω2ε rε
            let γGε := garfinkleGamma cε
            let lΩε : ℝ × ℝ → ℝ := fun q => Real.log (Ω2ε q)
            let lΩGε : ℝ × ℝ → ℝ := fun q => Real.log (garfinkleOmega2 cε q)
            let γBarε := lapseGammaBar D1 rε
            let e₁ε : ℝ := e1Exponent cε
            C⁻¹ * |γGε p| ≤ |γε p| ∧ |γε p| ≤ C * |γGε p| ∧
            C⁻¹ * (|p.1| - |p.2|) ≤ rε p ∧ rε p ≤ C * (|p.1| - |p.2|) ∧
            |φtε p| ≤ C * (rε p * |p.1| ^ e₁ε) ∧
            |partialU D1 φtε p| ≤ C * |p.1| ^ e₁ε ∧
            |partialV D1 lΩε p - partialV D1 lΩGε p| ≤
              C * (|p.1| ^ ((3 / 2 : ℝ) + αε / (2 * cε ^ 2) - αε) /
                  |p.2| ^ (1 / 2 : ℝ)) +
                (if uEps < p.2 then C * ε * |uEps| ^ (c ^ 2 + 2) * |p.2| ^ (-c ^ 2 - 1)
                  else 0) ∧
            |partialV D1 (partialV D1 (partialV D1 rε)) p| ≤
              C * (|p.1| ^ (cε ^ 2 + 2) * |p.2| ^ (-cε ^ 2 - 2)) ∧
            |partialV D1 (partialV D1 (partialV D1 φtε)) p| ≤
              C * (|p.1| ^ (cε ^ 2 + 1) * |p.2| ^ (-cε ^ 2 - 2)) ∧
            |partialV D1 (partialV D1 (partialV D1 lΩε)) p -
                partialV D1 (partialV D1 (partialV D1 lΩGε)) p| ≤
              C * (|p.1| ^ (cε ^ 2 + 1) * |p.2| ^ (-cε ^ 2 - 2)) +
                (if uEps < p.2 then C * ε * |uEps| ^ (c ^ 2 + 2) * |p.2| ^ (-c ^ 2 - 3)
                  else 0) ∧
            |bondiDr1 D1 rε γε p| ≤ C * (|p.1 / p.2| ^ (cε ^ 2) * |p.2| ^ (-1 : ℝ)) ∧
            |bondiDr2 D1 rε γε p| ≤ C * (|p.1 / p.2| ^ (cε ^ 2) * |p.2| ^ (-2 : ℝ)) ∧
            |bondiDr3 D1 rε γε p| ≤ C * (|p.1 / p.2| ^ (cε ^ 2) * |p.2| ^ (-3 : ℝ)) ∧
            |γBarε p| ≤ C ∧
            |bondiDr1 D1 rε γBarε p| ≤ C * (rε p * |p.1 / p.2| ^ (cε ^ 2)) ∧
            |bondiDr2 D1 rε γBarε p| ≤
              C * (|p.1 / p.2| ^ (cε ^ 2) * |p.1| * |p.2| ^ (-1 : ℝ)) ∧
            |bondiDr3 D1 rε γBarε p| ≤
              C * (|p.1 / p.2| ^ (cε ^ 2) * |p.1| * |p.2| ^ (-2 : ℝ)) ∧
            |bondiDr1 D1 rε φε p| ≤ C * |p.1 * p.2| ^ (-(1 / 2) : ℝ) ∧
            |bondiDr2 D1 rε φε p| ≤
              C * (|p.1| ^ (-(1 / 2) : ℝ) * |p.2| ^ (-(3 / 2) : ℝ)) ∧
            |bondiDr3 D1 rε φε p| ≤
              C * (|p.1| ^ (-(1 / 2) : ℝ) * |p.2| ^ (-(5 / 2) : ℝ))) ∧
          (∀ p ∈ RIε,
            let γε := lapseGamma D1 Ω2ε rε
            let γ_bg := lapseGamma D_bg Ω2 r
            let γBarε := lapseGammaBar D1 rε
            let γBar_bg := lapseGammaBar D_bg r
            |γε p - γ_bg p| ≤ C * (ε * |p.1 / p.2| ^ (c ^ 2 + η / (10 * N))) ∧
            |bondiDr1 D1 rε γε p - bondiDr1 D_bg r γ_bg p| ≤
              C * (ε * |p.2| ^ (-1 : ℝ) * |p.1 / p.2| ^ (c ^ 2 + η / (10 * N))) ∧
            |bondiDr2 D1 rε γε p - bondiDr2 D_bg r γ_bg p| ≤
              C * (ε * |p.2| ^ (-2 : ℝ) * |p.1 / p.2| ^ (c ^ 2 + η / (10 * N))) ∧
            |γBarε p - γBar_bg p| ≤ C * (ε * r p * |p.1| ^ (1 - η / (10 * N))) ∧
            |bondiDr1 D1 rε γBarε p - bondiDr1 D_bg r γBar_bg p| ≤
              C * (ε * r p * |p.1 / p.2| ^ (c ^ 2 + η / (10 * N))) ∧
            |bondiDr2 D1 rε γBarε p - bondiDr2 D_bg r γBar_bg p| ≤
              C * (ε * |p.1 / p.2| ^ (c ^ 2 + 1 + η / (10 * N))) ∧
            |bondiDr1 D1 rε φε p - (1 - ε) * bondiDr1 D_bg r φ p| ≤
              C * (ε * r p * |p.1 / p.2| ^ (c ^ 2 + (1 / 2 : ℝ) + η / (10 * N))) ∧
            |bondiDr2 D1 rε φε p - (1 - ε) * bondiDr2 D_bg r φ p| ≤
              C * (ε * r p * |p.2| ^ (-1 : ℝ) *
                |p.1 / p.2| ^ (c ^ 2 + (1 / 2 : ℝ) + η / (10 * N))) ∧
            |partialU D1 φε p - (1 - ε) * partialU D_bg φ p| ≤
              C * (ε * |p.1| ^ (1 + α / (2 * c ^ 2) - α - η / (10 * N))) ∧
            |bondiDr1 D1 rε (partialU D1 φε) p -
                (1 - ε) * bondiDr1 D_bg r (partialU D_bg φ) p| ≤
              C * (ε * |p.1 / p.2| ^ (c ^ 2 + (1 / 2 : ℝ) + η / (10 * N)))) := by
  intro c
  obtain ⟨η₀,hη₀,hApply⟩ := hRegion n hn Λ hΛ
  obtain ⟨UD,hUD,hDomain⟩ := RiiOwnerA.riiBc_domain n hn Λ hΛ
  refine ⟨η₀,hη₀,?_⟩
  intro η hη
  obtain ⟨UR,hUR,B,hB,hBuild⟩ := hApply η ⟨hη.1,hη.2.le⟩
  let C := max B (|Λ| * B * (2 + B))
  have hBC : B ≤ C := le_max_left _ _
  have hC : 0 < C := hB.trans_le hBC
  refine ⟨min UR UD,lt_min hUR hUD,C,hC,?_⟩
  intro a ha V₀ hV₀
  have haR : a ∈ Ico (-UR) 0 := ⟨(neg_le_neg (min_le_left UR UD)).trans ha.1,ha.2⟩
  have haD : a ∈ Ico (-UD) 0 := ⟨(neg_le_neg (min_le_right UR UD)).trans ha.1,ha.2⟩
  obtain ⟨_,_,hFor⟩ := hBuild a haR
  obtain ⟨e,he,_,hFor⟩ := hFor V₀ hV₀
  refine ⟨e,he,?_⟩
  intro Cbg hCbg Ωb rb φb Ω2 r φ hBg hBgPaper D_bg hSolB hSlopeB hΩb hrb hφb
  have hDom : regionI c Λ a ∪ regionII c Λ a = b0D a :=
    hDomain c (b0c_sq_eq n hn) a haD
  have hCentre : HasCenterData (b0D a) (phiCenterLog c)
      (paperLapse n Ωb) (rb ∘ toUV n) (φb ∘ toUV n) := hDom ▸ hBgPaper.2.1
  intro ε hε t d αε α N v S D Ω R Φ hat hSub hClosure hSol hCentreE hSlope hTrace
  obtain ⟨src,hSrc,hSrcE,_,hSrcR,hSrcP,_,hCentreI,_,hSlopeI,hLogData,hNull,hTail⟩ :=
    hFor Cbg hCbg Ωb rb φb hBgPaper ε hε
  obtain ⟨_,_,_,hImage,hBondi,_,_⟩ := hTail
  have hSI : S = regionIEps a t c Λ ε := frozenRegionIEps_eq c Λ a ε
  have hSrcE' : src.domainEps = S := hSrcE.trans hSI.symm
  have hSrcSol : IsDoubleNullSolution 3 Λ S src.OmegaEpsSq src.radiusEps src.phiEps :=
    hSrcE' ▸ src.solutionEps
  have hCurveNeg (b u : ℝ) (hu : u < 0) : vCurve b Λ u < 0 := by
    have hL := abs_pos.mpr hΛ.ne
    have hU := abs_pos.mpr hu.ne
    unfold vCurve
    exact neg_neg_of_pos (by positivity)
  have hScope : S ⊆ D_bg := by
    intro p hp
    exact ⟨hp.1,hp.2.2.1,hp.2.2.2.trans_lt (hCurveNeg d p.1
      (hp.2.1.trans_lt (uEps_neg hε.1)))⟩
  have hvEq (s : ℝ) : vCurveEps c Λ ε s = vCurve d Λ s :=
    congrFun (Eps290.vCurveEps_eq_vCurve c Λ ε) s
  have ht : t < 0 := uEps_neg hε.1
  have hVneg : v < 0 := hCurveNeg d t ht
  have hNeg : D ⊆ GarfExact.D0 := fun p hp => ⟨hp.2.2.1,hp.2.2.2.trans_lt hVneg⟩
  have hS' : regionIEps a t c Λ ε ⊆ D := hSI ▸ hSub
  have hSolI := Model2.isDoubleNullSolution_mono hSol hS' (hSI ▸ hSrcSol.2.1)
  have hCentreI' := hasCenterData_restrict (gtContU_solution_two hSol) hCentreE hS' (hSI ▸ hSrcSol.2.1)
  have hBMem (w : ℝ) (hw : w ∈ Icc t (vCurveEps c Λ ε t)) : (t,w) ∈ D_bg :=
    hScope (hSI.symm ▸ (show (t,w) ∈ regionIEps a t c Λ ε from ⟨hat.le,le_rfl,hw.1,hw.2⟩))
  have hTrace' (w : ℝ) (hw : w ∈ Icc t (vCurveEps c Λ ε t)) :
      R (t,w) = (rb ∘ toUV n) (t,w) ∧ Φ (t,w) = (1-ε) * (φb ∘ toUV n) (t,w) := by
    obtain ⟨hR,hΦ⟩ := hTrace w (by rwa [hvEq] at hw)
    exact ⟨hR.trans (hrb (hBMem w hw)).symm,
      hΦ.trans (congrArg ((1-ε) * ·) (hφb (hBMem w hw))).symm⟩
  have hMatch := mainNoncollapsing_regionIMatching_of_source hΛ ht hat.le src hSrcE hSolI
    hCentreI' hCentreI hSrcR hSrcP hTrace'
  have hOM : EqOn src.OmegaEpsSq Ω S := (hSI.symm ▸ hMatch.1).symm
  have hRM : EqOn src.radiusEps R S := (hSI.symm ▸ hMatch.2.1).symm
  have hPM : EqOn src.phiEps Φ S := (hSI.symm ▸ hMatch.2.2).symm
  have hNullJets := mainNoncollapsing_regionINullJets (c := d) hSub hNeg hSol hSrcSol hOM hRM hPM
  have hBondiJets := mainNoncollapsing_regionalBondiRestriction hSub hSrcSol.2.1 hSol hSlope hOM hRM hPM
  have hSlopeS (p : ℝ × ℝ) (hp : p ∈ S) : 0 < partialV S src.radiusEps p :=
    lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1/4) (hSI.symm ▸ (hSlopeI p (hSI ▸ hp)).1.1)
  obtain ⟨hCompact,hSections⟩ := RiEps.epsilonRegion_compact_slices a t c Λ ε
  have hChart := Gt36.gt36_compact_chart hSrcSol.2.1 (hSI.symm ▸ hCompact) (hSI.symm ▸ hSections)
    (k := 3) hSrcSol.2.2.2.1 hSlopeS
  have hChartFields := frozenChart_fields hSrcSol hSlopeS hChart.1.injOn
    (hChart.2.2.2.2.of_le (by norm_num))
  have hSolPull := (B0ChainB.paperChart_solutionAndPartialV hn ha.2 hV₀ hBg).1
  have hSlopePull (p : ℝ × ℝ) (hp : p ∈ D_bg) : 0 < partialV D_bg (rb ∘ toUV n) p :=
    (partialV_congr hrb hp).symm ▸ hSlopeB p hp
  have ⟨hInjB,hInvB⟩ := mainNoncollapsing_paperBondiChart hSolPull.2.1
    (hSolPull.2.2.2.1.of_le (by norm_num)) hSlopePull
  have hChartB := frozenChart_fields hSolPull hSlopePull hInjB hInvB
  have hPaperJets := mainNoncollapsing_regionalBondiRestriction (Subset.refl D_bg) hSolB.2.1
    hSolB hSlopeB hΩb hrb hφb
  have hRpos (p : ℝ × ℝ) (hp : p ∈ D) := (hCentreE.1 p hp).1
  have hBabs : |Λ| * B * (2 + B) ≤ C := le_max_right _ _
  have hInvC : C⁻¹ ≤ B⁻¹ := inv_anti₀ hB hBC
  have liftBound {x w : ℝ} (h : x ≤ B * w) (hw : 0 ≤ w) : x ≤ C * w :=
    h.trans (mul_le_mul_of_nonneg_right hBC hw)
  refine forall_and.mp ?_
  intro p
  refine imp_and.mp ?_
  intro hp
  have hb := hScope hp
  have hFE1 := (hChartFields.1.2.1 hp).trans
    (show _ = bondiDr1 D R Φ p from ((hBondiJets.1 1 (by decide)).2.2 hp))
  have hFE2 := (hChartFields.1.2.2.1 hp).trans
    (show _ = bondiDr2 D R Φ p from ((hBondiJets.1 2 (by decide)).2.2 hp))
  have hFE3 := (hChartFields.1.2.2.2 hp).trans
    (show _ = bondiDr3 D R Φ p from ((hBondiJets.1 3 (by decide)).2.2 hp))
  have hGE0 := (hChartFields.2.1.1 hp).trans
    (show _ = (lapseGamma D Ω R) p from ((hBondiJets.1 0 (by decide)).1 hp))
  have hGE1 := (hChartFields.2.1.2.1 hp).trans
    (show _ = bondiDr1 D R (lapseGamma D Ω R) p from ((hBondiJets.1 1 (by decide)).1 hp))
  have hGE2 := (hChartFields.2.1.2.2.1 hp).trans
    (show _ = bondiDr2 D R (lapseGamma D Ω R) p from ((hBondiJets.1 2 (by decide)).1 hp))
  have hGE3 := (hChartFields.2.1.2.2.2 hp).trans
    (show _ = bondiDr3 D R (lapseGamma D Ω R) p from ((hBondiJets.1 3 (by decide)).1 hp))
  have hHE0 := (hChartFields.2.2.1.1 hp).trans
    (show _ = (lapseGammaBar D R) p from ((hBondiJets.1 0 (by decide)).2.1 hp))
  have hHE1 := (hChartFields.2.2.1.2.1 hp).trans
    (show _ = bondiDr1 D R (lapseGammaBar D R) p from ((hBondiJets.1 1 (by decide)).2.1 hp))
  have hHE2 := (hChartFields.2.2.1.2.2.1 hp).trans
    (show _ = bondiDr2 D R (lapseGammaBar D R) p from ((hBondiJets.1 2 (by decide)).2.1 hp))
  have hHE3 := (hChartFields.2.2.1.2.2.2 hp).trans
    (show _ = bondiDr3 D R (lapseGammaBar D R) p from ((hBondiJets.1 3 (by decide)).2.1 hp))
  have hNE0 := (hChartFields.2.2.2.1 hp).trans
    (show _ = (partialU D Φ) p from (hBondiJets.2 0 (by decide) hp))
  have hNE1 := (hChartFields.2.2.2.2.1 hp).trans
    (show _ = bondiDr1 D R (partialU D Φ) p from (hBondiJets.2 1 (by decide) hp))
  have hFB1 := (hChartB.1.2.1 hb).trans
    (show _ = bondiDr1 D_bg r φ p from ((hPaperJets.1 1 (by decide)).2.2 hb))
  have hFB2 := (hChartB.1.2.2.1 hb).trans
    (show _ = bondiDr2 D_bg r φ p from ((hPaperJets.1 2 (by decide)).2.2 hb))
  have hGB0 := (hChartB.2.1.1 hb).trans
    (show _ = (lapseGamma D_bg Ω2 r) p from ((hPaperJets.1 0 (by decide)).1 hb))
  have hGB1 := (hChartB.2.1.2.1 hb).trans
    (show _ = bondiDr1 D_bg r (lapseGamma D_bg Ω2 r) p from ((hPaperJets.1 1 (by decide)).1 hb))
  have hGB2 := (hChartB.2.1.2.2.1 hb).trans
    (show _ = bondiDr2 D_bg r (lapseGamma D_bg Ω2 r) p from ((hPaperJets.1 2 (by decide)).1 hb))
  have hHB0 := (hChartB.2.2.1.1 hb).trans
    (show _ = (lapseGammaBar D_bg r) p from ((hPaperJets.1 0 (by decide)).2.1 hb))
  have hHB1 := (hChartB.2.2.1.2.1 hb).trans
    (show _ = bondiDr1 D_bg r (lapseGammaBar D_bg r) p from ((hPaperJets.1 1 (by decide)).2.1 hb))
  have hHB2 := (hChartB.2.2.1.2.2.1 hb).trans
    (show _ = bondiDr2 D_bg r (lapseGammaBar D_bg r) p from ((hPaperJets.1 2 (by decide)).2.1 hb))
  have hNB0 := (hChartB.2.2.2.1 hb).trans
    (show _ = (partialU D_bg φ) p from (hPaperJets.2 0 (by decide) hb))
  have hNB1 := (hChartB.2.2.2.2.1 hb).trans
    (show _ = bondiDr1 D_bg r (partialU D_bg φ) p from (hPaperJets.2 1 (by decide) hb))
  have hεpos : 0 ≤ ε := hε.1.le
  have hSP := hSI ▸ hp
  have hpD := hSub hp
  have hpNeg := hNeg hpD
  have hV : 0 < |p.2| := abs_pos.mpr hpNeg.2.ne
  have hU : 0 < |p.1| := abs_pos.mpr (hpNeg.1.trans_lt hpNeg.2).ne
  have hUV : |p.2| ≤ |p.1| := by
    rw [abs_of_neg hpNeg.2,abs_of_neg (hpNeg.1.trans_lt hpNeg.2)]
    exact neg_le_neg hpNeg.1
  obtain ⟨_,_,_,_,_,_,_,_,_,_,hGammaLo,hGammaHi,
    _,hRadiusLo,hRadiusHi,_,_,_,_,_,_,_,_,_,
    hSizeG,hE,hEu,_,hL1,_,_,_,_,_,_,_,
    _,_,_,_,_,_,_,_,_,_,hR3,_,
    _,hE3,hL3⟩ := hNull p hSP
  have hUM := hNullJets.1 hp
  have hError3 := hNullJets.2.1 3 (by decide) hp
  have hLogG1 := hNullJets.2.2.1 1 (by decide) hp
  have hLogG3 := hNullJets.2.2.1 3 (by decide) hp
  have hLog1 := hNullJets.2.2.2.1 1 (by decide) hp
  have hLog3 := hNullJets.2.2.2.1 3 (by decide) hp
  have hRadius3 := hNullJets.2.2.2.2 3 (by decide) hp
  have hG0 := (hBondiJets.1 0 (by decide)).1 hp
  simp only [Function.iterate_succ_apply', Function.iterate_zero, id_eq] at hError3 hLogG1 hLogG3 hLog1 hLog3 hRadius3 hG0
  change lapseGamma S src.OmegaEpsSq src.radiusEps p = lapseGamma D Ω R p at hG0
  have hRen (A : Set (ℝ × ℝ)) (O R : ℝ × ℝ → ℝ) :
      Model2.renormLapse A O R = lapseGamma A O R := rfl
  have hGarfBar (A : Set (ℝ × ℝ)) (R : ℝ × ℝ → ℝ) :
      Gt36.bondiGammabar A R = lapseGammaBar A R := rfl
  have hDomainRaw : regionIEps a (Elem.uEps ε) (b0c n) Λ ε = S := hSI.symm
  have hdRaw : cEps (b0c n) ε = d := rfl
  simp only [hDomainRaw, hdRaw, hRM hp, hPM hp, hUM, hError3, hLogG1, hLogG3, hLog1, hLog3, hRadius3,
    hRen, hG0] at hGammaLo hGammaHi hRadiusLo hRadiusHi hSizeG hE hEu hL1 hR3 hE3 hL3
  obtain ⟨_,hHigh,_,_,_,_,hBar,_,_,_,hGdiff,hBdiff,hBFDiff,hNdiff,hN1diff⟩ :=
    hBondi p hSP
  have hHigh1 := hHigh 1 (by decide) (by decide)
  have hHigh2 := hHigh 2 (by decide) (by decide)
  have hHigh3 := hHigh 3 (by decide) (by decide)
  have hGdiff0 := hGdiff 0 (by decide)
  have hGdiff1 := hGdiff 1 (by decide)
  have hGdiff2 := hGdiff 2 (by decide)
  have hBFDiff1 := hBFDiff 1 (by decide) (by decide)
  have hBFDiff2 := hBFDiff 2 (by decide) (by decide)
  dsimp only [D_bg] at hFB1 hFB2 hGB0 hGB1 hGB2 hHB0 hHB1 hHB2 hNB0 hNB1
  simp only [Function.comp_def, ← hRen, ← hGarfBar] at hFE1 hFE2 hFE3 hGE0 hGE1 hGE2 hGE3 hHE0 hHE1 hHE2 hHE3 hNE0 hNE1 hFB1 hFB2 hGB0 hGB1 hGB2 hHB0 hHB1 hHB2 hNB0 hNB1
  simp only [hDomainRaw, hdRaw, Function.iterate_succ_apply', Function.iterate_zero, id_eq, Function.comp_def,
    hFE1, hFE2, hFE3, hGE0, hGE1, hGE2, hGE3, hHE0, hHE1, hHE2, hHE3,
    hFB1, hFB2, hGB0, hGB1, hGB2, hHB0, hHB1, hHB2] at hHigh1 hHigh2 hHigh3 hBar hGdiff0 hGdiff1 hGdiff2 hBdiff hBFDiff1 hBFDiff2
  simp only [hDomainRaw, Function.comp_def, hNE0, hNB0] at hNdiff
  simp only [hDomainRaw, Function.comp_def, hNE1, hNB1] at hN1diff
  have hbRadius : rb (toUV n p) = r p := hrb hb
  have hbNonneg : 0 ≤ r p := hbRadius ▸ (hCentre.1 p hb).1
  simp only [hbRadius] at hBdiff hBFDiff1 hBFDiff2
  have hGamma : |lapseGamma D Ω R p| ≤ B * |p.1 / p.2| ^ (d^2) := by
    have hPos : 0 < lapseGamma D Ω R p := div_pos (hSol.2.2.2.2.2.1 p hpD) (hSlope p hpD)
    rw [abs_of_pos hPos]
    exact hSizeG
  have hBar1 : |bondiDr1 D R (lapseGammaBar D R) p| ≤ C * (R p * |p.1 / p.2| ^ (d^2)) := by
    rw [frozenBondiDr1GammaBar hSol hClosure hpD, abs_mul, abs_mul, abs_neg,
      abs_of_nonneg (hRpos p hpD)]
    calc
      _ ≤ (|Λ| * R p) * (B * |p.1 / p.2| ^ (d^2)) := by exact mul_le_mul_of_nonneg_left hGamma (mul_nonneg (abs_nonneg _) (hRpos p hpD))
      _ = |Λ| * B * (R p * |p.1 / p.2| ^ (d^2)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right
        ((le_mul_of_one_le_right (mul_nonneg (abs_nonneg _) hB.le) (by linarith)).trans hBabs)
        (mul_nonneg (hRpos p hpD) (by positivity))
  have hF1 := hHigh1.1
  have hF2 := hHigh2.1
  have hF3 := hHigh3.1
  rw [show 1 - 1 = (0 : ℕ) by decide, frozenBondi_scalar_weight hU hV] at hF1
  rw [show 2 - 1 = (1 : ℕ) by decide, frozenBondi_scalar_weight hU hV] at hF2
  rw [show 3 - 1 = (2 : ℕ) by decide, frozenBondi_scalar_weight hU hV] at hF3
  norm_num only [Nat.cast_zero,Nat.cast_one,Nat.cast_ofNat,neg_zero,Real.rpow_zero,mul_one,
    Nat.reduceSub, Nat.cast_sub, add_zero, sub_zero, sub_self,
    show (-((1/2 : ℝ) + 0)) = -(1/2) by norm_num,
    show (-((1/2 : ℝ) + 1)) = -(3/2) by norm_num,
    show (-((1/2 : ℝ) + 2)) = -(5/2) by norm_num,
    show (1 - 2 : ℝ) = -1 by norm_num, show (2 - 1 : ℝ) = 1 by norm_num] at hF1 hF2 hF3 hGdiff0 hGdiff1 hGdiff2 hBFDiff1 hBFDiff2
  have hExp1 : (b0c n : ℝ) ^ 2 + 1 - 1 = (b0c n : ℝ) ^ 2 := by ring
  have hExp2 : (b0c n : ℝ) ^ 2 + 2 - 1 = (b0c n : ℝ) ^ 2 + 1 := by ring
  simp only [hExp1,hExp2,pow_one,pow_zero,mul_one] at hBFDiff1 hBFDiff2
  have uPower (x : ℝ) : 0 ≤ |p.1| ^ x := Real.rpow_nonneg (abs_nonneg _) _
  have vPower (x : ℝ) : 0 ≤ |p.2| ^ x := Real.rpow_nonneg (abs_nonneg _) _
  have ratioPower (x : ℝ) : 0 ≤ |p.1 / p.2| ^ x := Real.rpow_nonneg (abs_nonneg _) _
  have seamWeight (x : ℝ) : 0 ≤ ε * (|t| ^ (c ^ 2 + 2) * |p.2| ^ x) :=
    mul_nonneg hεpos (mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _) (vPower _))
  rw [abs_mul, Real.mul_rpow hU.le hV.le]
  constructor
  · refine ⟨?_, liftBound hGammaHi (abs_nonneg _), ?_, liftBound hRadiusHi (sub_nonneg.mpr hUV),
      liftBound hE (mul_nonneg (hRpos p hpD) (uPower _)), liftBound hEu (uPower _),
      ?_, liftBound hR3 (mul_nonneg (uPower _) (vPower _)),
      liftBound hE3 (mul_nonneg (uPower _) (vPower _)), ?_, ?_, ?_, ?_,
      hBar.trans hBC, hBar1, ?_, ?_,
      liftBound hF1 (mul_nonneg (uPower _) (vPower _)),
      liftBound hF2 (mul_nonneg (uPower _) (vPower _)),
      liftBound hF3 (mul_nonneg (uPower _) (vPower _))⟩
    · exact (mul_le_mul_of_nonneg_right hInvC (abs_nonneg _)).trans hGammaLo
    · exact (mul_le_mul_of_nonneg_right hInvC (sub_nonneg.mpr hUV)).trans hRadiusLo
    · have htEq : Elem.uEps ε = t := rfl
      by_cases h : t < p.2
      · simp only [htEq,ite_eq_left h,mul_assoc] at hL1 ⊢
        exact hL1.trans (add_le_add
          (mul_le_mul_of_nonneg_right hBC (div_nonneg (uPower _) (vPower _)))
          (mul_le_mul_of_nonneg_right hBC (seamWeight _)))
      · simp only [htEq,ite_eq_right h,add_zero] at hL1 ⊢
        exact liftBound hL1 (div_nonneg (uPower _) (vPower _))
    · have htEq : Elem.uEps ε = t := rfl
      by_cases h : t < p.2
      · simp only [htEq,ite_eq_left h,mul_assoc] at hL3 ⊢
        exact hL3.trans (add_le_add
          (mul_le_mul_of_nonneg_right hBC (mul_nonneg (uPower _) (vPower _)))
          (mul_le_mul_of_nonneg_right hBC (seamWeight _)))
      · simp only [htEq,ite_eq_right h,add_zero] at hL3 ⊢
        exact liftBound hL3 (mul_nonneg (uPower _) (vPower _))
    · apply hHigh1.2.1.trans
      rw [Real.rpow_neg hV.le, Real.rpow_one]
      simp only [pow_one, div_eq_mul_inv, mul_assoc]
      exact mul_le_mul_of_nonneg_right hBC (mul_nonneg (ratioPower _) (inv_nonneg.mpr hV.le))
    · apply hHigh2.2.1.trans
      rw [Real.rpow_neg hV.le, Real.rpow_two]
      simp only [div_eq_mul_inv, mul_assoc]
      exact mul_le_mul_of_nonneg_right hBC
        (mul_nonneg (ratioPower _) (inv_nonneg.mpr (pow_nonneg hV.le _)))
    · have hPower : |p.2| ^ (-3 : ℝ) = (|p.2| ^ (3 : ℕ))⁻¹ := by
        rw [Real.rpow_neg hV.le]
        exact congrArg Inv.inv (Real.rpow_natCast |p.2| 3)
      rw [hPower]
      exact hHigh3.2.1.trans (by
        rw [div_eq_mul_inv, mul_assoc]
        exact mul_le_mul_of_nonneg_right hBC
          (mul_nonneg (ratioPower _) (inv_nonneg.mpr (pow_nonneg hV.le _))))
    · have hBound := hHigh2.2.2
      norm_num only [Nat.reduceSub,pow_one] at hBound
      rw [Real.rpow_neg hV.le, Real.rpow_one]
      refine hBound.trans ?_
      rw [div_eq_mul_inv (B * |p.1 / p.2| ^ (d^2) * |p.1|), mul_assoc B, mul_assoc B]
      exact mul_le_mul_of_nonneg_right hBC
        (mul_nonneg (mul_nonneg (ratioPower _) hU.le) (inv_nonneg.mpr hV.le))
    · have hBound := hHigh3.2.2
      norm_num only [Nat.reduceSub] at hBound
      rw [Real.rpow_neg hV.le, Real.rpow_two]
      refine hBound.trans ?_
      rw [div_eq_mul_inv (B * |p.1 / p.2| ^ (d^2) * |p.1|), mul_assoc B, mul_assoc B]
      exact mul_le_mul_of_nonneg_right hBC
        (mul_nonneg (mul_nonneg (ratioPower _) hU.le) (inv_nonneg.mpr (pow_nonneg hV.le _)))
  · refine ⟨hGdiff0.trans ?_,hGdiff1.trans ?_,hGdiff2.trans ?_,hBdiff.trans ?_,
      hBFDiff1.1.trans ?_,hBFDiff2.1.trans ?_,hBFDiff1.2.trans ?_,hBFDiff2.2.trans ?_,
      hNdiff.trans ?_,hN1diff.trans ?_⟩
    all_goals
      simp only [mul_assoc]
      apply mul_le_mul_of_nonneg_right hBC
      repeat' apply mul_nonneg
      all_goals
        first
        | exact hεpos
        | exact hbNonneg
        | exact Real.rpow_nonneg (abs_nonneg _) _

end CriticalCollapse.Cond
