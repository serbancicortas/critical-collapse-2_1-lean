module

public import CriticalCollapse.Proofs.Prio11.StripCornerChart
public import CriticalCollapse.Proofs.P66ExtB.AttainedCornerJets
public import CriticalCollapse.Proofs.P66ExtB.CommonDataFromJacobian
public import CriticalCollapse.Proofs.P66ExtB.PrescribedWithConstructedJacobian
public import CriticalCollapse.Proofs.Prio11.LandedBackground
public import CriticalCollapse.Proofs.BnChainA.PrescribedSecondStripSlope
public import CriticalCollapse.Proofs.NonColl.LandedBackgroundJetCompatibility
public import CriticalCollapse.Proofs.Phia285.TraceExport
public import CriticalCollapse.Proofs.B0ChainA.InteriorSelected
public import CriticalCollapse.Proofs.B0ChainA.FrozenRegions
public import CriticalCollapse.Proofs.RiiOwnerB.DuPhiSource

public import CriticalCollapse.Proofs.P66ExtA.PrescribedNormalizedFamily
public import CriticalCollapse.Proofs.P66ExtA.IncomingLowerTrace

set_option autoImplicit false

@[expose] public section
namespace CriticalCollapse.P66ExtB
open Set B0 B0x287 B0ChainB DoubleNull Elem Geom NCData P51x289
open P66ExtA GammaCe RrChainC RrChainD Rrx294 BnChainA Gcc258 LocRi191

/-- The full normalized negative strip with its attained matching-side
radius trace and width estimates (P66-BOOTSTRAP §1.4 and STRIP2-CLOSE).
All fields and radius estimates come from the same prescribed development. -/
theorem p66_attainedStrip_with_lower_radius_on_source_background
    (n : ℕ) (hn : 4 ≤ n) (Λ : ℝ) (hΛ : Λ < 0) (C_H : ℝ) (hCH : 1 ≤ C_H)
    (η : ℝ) (hη : 0 < η) (hηn : η ≤ 1/(4*(n : ℝ))) :
    let κ := kappaLN n (b0c n) Λ
    ∃ U > 0, ∃ Vstar > 0, ∃ CG ≥ (1 : ℝ), ∃ A₀ > 0, ∃ K_W ≥ (1 : ℝ), ∀ uIn V0 : ℝ,
      uIn < 0 → |uIn| ≤ U → 0 < V0 → V0 ≤ Vstar →
      ∀ Ω r φ : ℝ × ℝ → ℝ,
      (IsDoubleNullSolution 3 Λ (b0P n uIn V0) Ω r φ ∧
        (∀ k : ℕ, ContDiffOn ℝ k (paperLapse n Ω) (b0D uIn) ∧
          ContDiffOn ℝ k (fun p => r (toUV n p)) (b0D uIn) ∧
          ContDiffOn ℝ k (fun p => φ (toUV n p)) (b0D uIn)) ∧
        ∀ u ∈ Ico uIn 0, r (u,b0VGamma n u) = 0 ∧
          hawkingMass Λ (b0P n uIn V0) Ω r (u,b0VGamma n u) = 0 ∧
          φ (u,b0VGamma n u) = -b0c n*Real.log (-u) ∧
          partialV (b0P n uIn V0) r (u,b0VGamma n u)/
            (2*(n:ℝ)*|b0VGamma n u|^(2*(n:ℝ)-1)) = 1/2) →
      ∀ (B : ExteriorBackground 3 n Λ κ C_H uIn) (F₀ : ExteriorAuxiliaryFamily B V0),
        localCkLimit 3 uIn V0 F₀.lapse Ω →
        localCkLimit 4 uIn V0 F₀.radius r →
        localCkLimit 3 uIn V0 F₀.scalar φ →
      ∃ e > 0, ∀ eps ∈ Ioo (0 : ℝ) e, uIn < uEps eps →
        let b := uEps eps
        let q := b0c n^2
        let m := (n : ℝ)
        let x := epsilonVSeam n (b0c n) Λ eps
        let γ := fun z => Ω (b,z)/derivWithin (fun t => r (b,t)) (Icc x V0) z
        let F := fun z => ∫ t in (0 : ℝ)..z, (2*|b|^q/γ t)^(eps*(2-eps))
        let V := Function.invFunOn F (Icc x V0)
        let N := Icc uIn b ×ˢ Icc (F x) 0
        ∃ Ωw rw φw : ℝ × ℝ → ℝ, ∃ rBelow : ℝ → ℝ,
          F x < 0 ∧ 0 < F V0 ∧ IsDoubleNullSolution 3 Λ N Ωw rw φw ∧ ContDiffOn ℝ 3 φw N ∧
          ContDiffOn ℝ 3 (fun p => Real.log (Ωw p)) N ∧ ContDiffOn ℝ 4 rw N ∧
          (∀ z ∈ Icc (F x) 0,
            rw (b,z) = r (b,V z) ∧ φw (b,z) = (1-eps)*φ (b,V z) ∧
              Real.log (Ωw (b,z)) = -eps*q*(2-eps)*Real.log |b|+Real.log (Ω (b,V z))) ∧
          (∀ p ∈ N,
        CG⁻¹*(|p.1|^(q+2)+|p.2|^(2*m-1)) ≤ partialV (N) rw p ∧
        partialV (N) rw p ≤ CG*(|p.1|^(q+2)+|p.2|^(2*m-1)) ∧
        CG⁻¹*(|p.1|^q/(|p.1|^(q+2)+|p.2|^(2*m-1))) ≤ (Ωw p / (partialV (N) rw p)) ∧
        (Ωw p / (partialV (N) rw p)) ≤ CG*(|p.1|^q/(|p.1|^(q+2)+|p.2|^(2*m-1))) ∧
        CG⁻¹*|p.1|^q ≤ Ωw p ∧ Ωw p ≤ CG*|p.1|^q ∧
        |partialV (N) φw p| ≤ CG*(|p.1|^(q+1)+|p.2|^(m-1)*|p.1|^(-(1 : ℝ)/2)) ∧
        |partialV (N) (fun p => Real.log (Ωw p)) p| ≤ CG*(|p.1|^(q+1)+|p.2|^(m-1-m/(q+2))) ∧
        |partialV (N) (partialV (N) rw) p| ≤ CG*(|p.1|^(2*q+3)+|p.1|^(q+2)*|p.2|^(m-1-m/(q+2))+|p.2|^(2*m-2)) ∧
        |partialV (N) (partialV (N) φw) p| ≤ CG*(|p.1|^(2*q+2)+|p.2|^(m-2)*|p.1|^(-(1 : ℝ)/2)) ∧
        |partialV (N) (partialV (N) (fun p => Real.log (Ωw p))) p| ≤ CG*(|p.1|^(2*q+2)+|p.2|^(m-2-m/(q+2))) ∧
        |partialV (N) (partialV (N) (partialV (N) rw)) p| ≤ CG*(|p.1|^(3*q+4)+|p.1|^(q+2)*|p.2|^(m-2-m/(q+2))+|p.2|^(2*m-3)) ∧
        |partialV (N) (partialV (N) (partialV (N) φw)) p| ≤ CG*(|p.1|^(3*q+3)+|p.2|^(m-3)*|p.1|^(-(1 : ℝ)/2)+|p.2|^(m-2-m/(q+2))*|p.1|^(q+1)) ∧
        |partialU N φw p| ≤ CG*|p.1|^(-1 : ℝ)) ∧
          |F x| ≤ 1 ∧ |F x| ≤ K_W*|b|^((q+2)/(2*m)) ∧
          ∀ u ∈ Icc uIn b, rw (u,F x) = rBelow u ∧
            |rBelow u+u/2| ≤ A₀*|u|^((1-eps)^2*q+2) ∧
            |derivWithin rBelow (Icc uIn b) u+1/2| ≤ A₀*|u|^(2 : ℝ) := by
  intro κ
  have hc := Phia285.canonicalParameter_bounds hn (b0c_sq_eq n hn)
  let A := Phia285.sourceCurveDataConstant Λ hΛ (b0c n) hc.1 hc.2.1
  have hA : 0 < A := Phia285.sourceCurveDataConstant_pos Λ hΛ (b0c n) hc.1 hc.2.1
  obtain ⟨UI,hUI,HI⟩ := Phia285.sourceCurveDataConstant_bounds Λ hΛ (b0c n) hc.1 hc.2.1
  obtain ⟨UG,hUG,_,HG⟩ := B0ChainA.b0_source_cutoff n Λ hΛ
  obtain ⟨UD,hUD,hUD1,e,he,_,CG,hCG,_,_,_,_,A₀,hA₀,K_W,hKW,HD⟩ :=
    P66ExtA.exteriorStrip_prescribedFullChart hn hΛ hη hηn A hA
  obtain ⟨UE,VE,CE,hUE,hVE,hCE,HE⟩ := Prio11.p66_sourceBackgroundCharts n hn Λ hΛ C_H hCH
  have hκ : 0 < κ := by
    have hnR : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
    have hL : 0 < |Λ| := abs_pos.mpr hΛ.ne
    dsimp [κ,kappaLN]
    positivity
  have hα := (b0Par_two_sub_alpha n hn).2.1
  have hCEpos : 0 < CE := zero_lt_one.trans_le hCE
  let UP := min (1/2 : ℝ) ((κ/(4*CE))^(1/(2-b0alpha n)))
  have hUP : 0 < UP := lt_min (by norm_num)
    (Real.rpow_pos_of_pos (div_pos hκ (by positivity)) _)
  let U := min (min (UD/2) UI) (min UG (min UE UP))
  refine ⟨U,lt_min (lt_min (half_pos hUD) hUI) (lt_min hUG (lt_min hUE hUP)),
    min 1 VE,lt_min one_pos hVE,CG,hCG,A₀,hA₀,K_W,hKW,?_⟩
  intro uIn V0 hu hU hV hWidth Ω r φ hBg B F₀ hΩ hr hφ
  have hUL : U ≤ min (UD/2) UI := min_le_left _ _
  have hUR : U ≤ min UG (min UE UP) := min_le_right _ _
  have hUER : U ≤ min UE UP := hUR.trans (min_le_right _ _)
  have huD : uIn ∈ Ico (-UD) 0 := by
    refine ⟨?_,hu⟩
    have hh := hU.trans (hUL.trans (min_le_left (UD/2) UI))
    linarith only [neg_abs_le uIn,hh,hUD]
  have hu1 : -1 < uIn := by
    have hh := hU.trans (hUL.trans (min_le_left (UD/2) UI))
    linarith only [neg_abs_le uIn,hh,hUD1]
  obtain ⟨_,_,_,_,_,_,_,hRows,_⟩ :=
    HE uIn V0 1 hu (hU.trans (hUER.trans (min_le_left _ _)))
      hV (hWidth.trans (min_le_right _ _)) one_pos Ω r φ hBg B F₀ hΩ hr hφ
  have hFromRows := exteriorPositivity_from_source_rows hCEpos hκ hα uIn V0 r φ Ω
    hRows uIn ⟨le_rfl,hu⟩ (hU.trans (hUER.trans (min_le_right _ _)))
  have hRegion : regionExt uIn V0 = Ico uIn 0 ×ˢ Icc 0 V0 := by
    ext p
    simp [regionExt,and_assoc]
  have hExt : ∀ p ∈ regionExt uIn V0,
      κ/4*|p.1|^(b0c n^2+2) ≤ partialV (regionExt uIn V0) r p ∧
      0 < κ/4*|p.1|^(b0c n^2+2) := by
    rw [hRegion]
    exact hFromRows
  obtain ⟨hPaper,hCenter⟩ :=
    NonColl.nonCollapsingDataDefinition_smoothPaperBackground hn hΛ hu hV hBg
  have huI : uIn ∈ Ico (-UI) 0 :=
    ⟨neg_le_of_abs_le (hU.trans (hUL.trans (min_le_right _ _))),hu⟩
  have hGap := HG uIn (hU.trans (hUR.trans (min_le_left _ _)))
  obtain ⟨hRegI,_,_⟩ := B0ChainA.glue_physical_domains hΛ hu hGap
  have hRI := B0in286.b0RegionI_eq_regionI hn Λ uIn
  have hSub : regionI (b0c n) Λ uIn ⊆ b0D uIn := by
    rw [← hRI,← B0.regionI_union_regionII hΛ (B0ChainA.glue_curve_gap hΛ hu hGap)]
    exact subset_union_left
  have hDiff : UniqueDiffOn ℝ (regionI (b0c n) Λ uIn) := hRI ▸ hRegI.unique
  have hTwo := hPaper 2 le_rfl
  have hCurve := HI uIn huI _ _ _ (Model2.isDoubleNullSolution_mono hTwo hSub hDiff)
    (RiiOwnerB.centerData_restrict hTwo hDiff hSub hCenter)
  refine ⟨e,he,?_⟩
  intro eps heps hb b q m x γ F V N
  have hRange := (bn01_between_iff hu hu1 heps.1).mp ⟨hb,uEps_neg heps.1⟩
  obtain ⟨K,J,O,G,XL,d,hMax,hJ,hK,hChart,hMixed,hCone,hNeg,hO,hOpos,hO0,hRay,
    I,E,hDom,hEO,hER,hEF,_,_,hx,hwl,hwW,hSmallWidth,hPower,hDiff,hDiffK,hCover,hSol,hLower,hOut,
    ⟨hRegφ,hRegΩ,hRegR,hQuant⟩,_,_⟩ :=
    HD uIn huD V0 ⟨hV,hWidth.trans (min_le_left _ _)⟩ Ω r φ hBg hExt hCurve eps heps.1
      heps.2 hRange
  let w := tildeV eps q |b| (fun z => Ω (b,z)/partialV (b0P n uIn V0) r (b,z))
  let fi := Function.invFunOn w (Icc x V0)
  let χ := K ∘ fi
  let Ωw := outgoingChartLapse (Icc (w x) (w V0)) χ d.lapse
  let rw := outgoingChartField χ d.radius
  let φw := outgoingChartField χ d.scalar
  have hData (z : ℝ) (_ : z ∈ Icc x V0) :
      E.OmegaSq (b,z) = Ω (b,z) ∧ E.radius (b,z) = r (b,z) ∧ E.phi (b,z) = φ (b,z) := by
    rw [hEO,hER,hEF]
    exact ⟨rfl,rfl,rfl⟩
  obtain ⟨hLo,hHi,hChartW,hLink⟩ := Prio11.p66Corner_stripChartIdentification (q := q) E hx hV hData
  have hwF : EqOn w F (Icc x V0) := by
    simpa only [hDom,hEO,hER] using hChartW
  have hxS : x ∈ Icc x V0 := ⟨le_rfl,(hx.trans hV).le⟩
  have hEnd : w x = F x := hwF hxS
  have hTop : w V0 = F V0 := hwF ⟨hxS.2,le_rfl⟩
  have hN : kR uIn b (w x) 0 = N := by rw [hEnd]; rfl
  have hInv (z : ℝ) (hz : z ∈ Icc (F x) 0) : fi z = V z := by
    have hzT : z ∈ Icc (w x) (w V0) := by rw [hEnd,hTop]; exact ⟨hz.1,hz.2.trans hHi.le⟩
    obtain ⟨hin,_,_,_,_⟩ := hLink z hz
    have hin' : Function.invFunOn w (Icc x 0) z = V z := by
      simpa only [hDom,hEO,hER] using hin
    have hzSmall : z ∈ Icc
        (tildeV eps q |b| (fun t => E.OmegaSq (b,t)/partialV E.domain E.radius (b,t)) x) 0 := by
      have hzW : z ∈ Icc (w x) (0 : ℝ) := by rwa [hEnd]
      simpa only [hDom,hEO,hER] using hzW
    have hSmall := strip2G_actualChartC4 (a := q) E hx hV.le
    have hinDom : Function.invFunOn w (Icc x 0) z ∈ Icc x 0 := by
      simpa only [hDom,hEO,hER] using hSmall.mapsTo_inv hzSmall
    have hinRight : w (Function.invFunOn w (Icc x 0) z) = z := by
      simpa only [hDom,hEO,hER] using hSmall.rightInvOn hzSmall
    rw [← hin']
    exact hDiff.strictMonoOn.injOn (hDiff.mapsTo_inv hzT)
      ⟨hinDom.1,hinDom.2.trans hV.le⟩ ((hDiff.rightInvOn hzT).trans hinRight.symm)
  have hRows : ∀ p ∈ N, _ := hN ▸ hQuant
  refine ⟨Ωw,rw,φw,fun u => d.radius (u,epsilonSeam (b0c n) Λ eps),
    hLo,hHi,hN ▸ hSol,hN ▸ hRegφ,hN ▸ hRegΩ,hN ▸ hRegR,?_,hRows,?_,?_,?_⟩
  · intro z hz
    have hzT : z ∈ Icc (w x) (w V0) := by rw [hEnd,hTop]; exact ⟨hz.1,hz.2.trans hHi.le⟩
    have h := hOut z hzT
    change (rw (b,z),Real.log (Ωw (b,z)),φw (b,z)) =
      (r (b,fi z),-eps*q*(2-eps)*Real.log |b|+Real.log (Ω (b,fi z)),(1-eps)*φ (b,fi z)) at h
    rw [hInv z hz] at h
    exact ⟨congrArg Prod.fst h,congrArg (fun t => t.2.2) h,congrArg (fun t => t.2.1) h⟩
  · exact hEnd ▸ hSmallWidth
  · exact hEnd ▸ hPower
  · intro u hu
    rw [← hEnd]
    exact hLower u hu

end CriticalCollapse.P66ExtB
