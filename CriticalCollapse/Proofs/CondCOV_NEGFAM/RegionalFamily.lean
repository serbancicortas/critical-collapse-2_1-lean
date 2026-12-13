module

public import CriticalCollapse.Proofs.CondCOV_NEGFAM.Developments
public import CriticalCollapse.Proofs.CondCOV_NEGFAM.RadialEstimates
public import CriticalCollapse.Proofs.CondCOV_NEGFAM.InteriorComparison
public import CriticalCollapse.Proofs.CondCOV_NEGFAM.FirstStripSize
public import CriticalCollapse.Proofs.CondCOV_NEGFAM.RegionISize
public import CriticalCollapse.Proofs.CondCOV_NEGFAM.ExteriorTransfer
public import CriticalCollapse.Proofs.CondCOV_NEGFAM.OuterSizes
public import CriticalCollapse.Proofs.CondCOV_NEGFAM.LowerPatch
import CriticalCollapse.Proofs.RiEps.EpsilonOrder
import CriticalCollapse.Proofs.RrChainC.WeightGeometry

@[expose] public section

namespace CriticalCollapse.Cond

open Set Function Filter Topology B0 B0x287 B0ChainB BnChainA BnChainB DoubleNull Elem
  FrontierBP Geom NCData Rrx294

set_option autoImplicit false

/-- The region estimates and the radius attained before the first strip,
on the same selected family. Rays up to the earlier of the matching label
and the terminal time meet the normalized centre. -/
theorem COV_NEGFAM_regional_estimates_with_native (h₆ : Skel.COV_V6) (Λ : ℝ) (hΛ : Λ < 0)
    (n : ℕ) (hn : 4 ≤ n) :
    ∃ η ∈ Ioc (0:ℝ) (min (1/(4*(n:ℝ))) ((2-alphaC (b0c n))/4)),
    ∃ A > (0:ℝ), ∀ κ CE CI : ℝ, ∃ U ∈ Ioo (0:ℝ) 1, ∃ W > (0:ℝ),
    ∀ a ∈ Ico (-U) (0:ℝ), ∀ V₀ ∈ Ioc (0:ℝ) W, ∀ Ωb rb φb : ℝ × ℝ → ℝ,
    IsB0Background n Λ κ CE CI a V₀ Ωb rb φb →
    let c := b0c n
    let S := min (min 1 (κ/(2*CE)) * (4:ℝ)^(-(c^2+2)) * V₀/2) V₀
    ∀ u ∈ Ioo a 0, ∃ Cd > (0:ℝ), ∃ δ ∈ Ioc (0:ℝ) (min 1 (eps1 u)),
    ∃ (K : ℝ → ℝ → ℝ) (Ω r φ : ℝ → ℝ × ℝ → ℝ),
    let T := bnTildeV n u V₀ Ωb rb
    let cut := fun ε w => invFunOn (T ε) (Icc 0 V₀) w
    let X := fun ε => K ε (cut ε S)
    let d := fun ε => coneDatum u u (X ε) (r ε) (φ ε)
    let f := initialScalar n u V₀ rb φb
    let F := fun ε v => if v ≤ uEps ε then v else K ε (b0Vchart n v)
    let ρI := fun ε => r ε (u,F ε (vCurveEps c Λ ε u))
    let ρS := fun ε => r ε (u,K ε (epsilonVSeam n c Λ ε))
    let ρE := fun ε => r ε (u,K ε 0)
    ∃ M > 0, ∃ C > 0,
    (∀ ε ∈ Ioo 0 δ,
      IsDoubleNullSolution 3 Λ (kM u (uEps ε) (X ε)) (Ω ε) (r ε) (φ ε) ∧
      0 < ρI ε ∧ ρI ε < ρS ε ∧ ρS ε < ρE ε ∧ ρE ε < r ε (u,X ε) ∧
      ContDiffOn ℝ 3 (d ε) (Icc 0 (r ε (u,X ε))) ∧
      d ε 0 = (1-ε)*f 0 ∧
      |ρE ε - rb (u,0)| ≤ Cd*ε*|u|^(c^2+2-2*η) ∧
      (A ≤ CE → ∀ w ∈ Icc 0 S,
        |r ε (u,K ε (cut ε w)) - rb (u,w)| ≤ Cd*ε*|u|^(c^2+2-2*η))) ∧
    (∀ ε ∈ Ioo 0 δ,
      let I := Icc 0 (ρI ε)
      let B := Icc 0 (rb (u,V₀))
      (∀ j ≤ 3, ∀ ρ ∈ I, |iteratedDerivWithin j (d ε) I ρ| ≤ M) ∧
      (I ⊆ B ∧ ∀ i ≤ 2, ∀ ρ ∈ I,
        |iteratedDerivWithin i (d ε) I ρ - iteratedDerivWithin i f B ρ| ≤ C*ε) ∧
      Icc 0 (ρE ε) ⊆ B ∧
      ρE ε - ρS ε ≤ M*ε ∧
      ∀ P ∈ [Icc 0 (ρI ε), Icc (ρI ε) (ρS ε), Icc (ρS ε) (ρE ε), Icc (ρE ε) (r ε (u,X ε))],
        ∀ j ∈ Icc (1:ℕ) 3, ∀ ρ ∈ P, |iteratedDerivWithin j (d ε) P ρ| ≤ M) ∧
    (∀ ε ∈ Ioo 0 δ, RetainedCone n Λ u V₀ S ε Ωb rb φb (K ε) (Ω ε) (r ε) (φ ε)) ∧
    (∀ ε ∈ Ioo 0 δ, RetainedFirstStrip n Λ u ε (X ε) (K ε) (Ω ε) (r ε) (φ ε) rb φb) ∧
    (∀ ε ∈ Ioo 0 δ, (min (uEps ε) (vCurveEps c Λ ε u) - u)/2 ≤ ρI ε) ∧
    (∀ e ≤ δ, Tendsto (fun lam : ℝ => if lam < 0 then d (-lam) 0 else f 0)
      (𝓝[Ioc (-e) 0] 0) (𝓝 (f 0))) ∧
    ∃ B > (0:ℝ), ∃ N > (0:ℝ), ∀ ε ∈ Ioo 0 δ,
      let RE := fun w => r ε (u,K ε (cut ε w))
      let JE := Icc (ρE ε) (RE S)
      (∀ w ∈ Icc 0 S, |RE w-rb (u,w)| ≤ B*ε*|u|^(c^2+2-2*η) ∧
        |iteratedDerivWithin 2 (d ε) JE (RE w) -
          (1-ε)*iteratedDerivWithin 2 f (Icc 0 (rb (u,V₀))) (rb (u,w))| ≤ N*ε) ∧
      SurjOn RE (Icc 0 S) JE := by
  obtain ⟨η,hη,A,hA,hFamily⟩ := COV_NEGFAM_physical_family h₆ Λ hΛ n hn
  obtain ⟨UG,hUG,hG⟩ := RiEps.epsilonRegion_uniform_order hn hΛ
  obtain ⟨US,hUS,eS,heS,hSize⟩ := COV_NEGFAM_regionI_size hn hΛ
  obtain ⟨UC,hUC,eC,heC,hCmp⟩ := COV_NEGFAM_regionI_comparison hn hΛ
  obtain ⟨UT,hUT,eT,heT,heT₁,hSeamOrder⟩ := RrChainD.strip2G_sourceSeamBetween n hn hΛ
  obtain ⟨UF,hUF,hFS⟩ := COV_NEGFAM_first_strip_size hn hΛ
  let UI := min UG (min US (min UC UT))
  have hUI : 0 < UI := lt_min hUG.1 (lt_min hUS (lt_min hUC hUT))
  refine ⟨η,hη,A,hA,?_⟩
  intro κ CE CI
  obtain ⟨U,hU,W,hW,hEach⟩ := hFamily κ CE CI
  obtain ⟨UO,hUO,WO,hWO,hOuter⟩ :=
    COV_NEGFAM_outer_sizes hn hΛ hη.1 (hη.2.trans (min_le_left _ _)) κ CE CI
  obtain ⟨UX,hUX,WX,hWX,hx⟩ := COV_NEGFAM_exterior_transfer h₆ hn hΛ hη CE CI
  obtain ⟨UB,hUB,restr⟩ := NegativeCut.admissible_cone n hn Λ hΛ
  let Uold := min (min U UO) (min UI UF)
  have hOld : Uold ∈ Ioo (0:ℝ) 1 := ⟨lt_min (lt_min hU.1 hUO) (lt_min hUI hUF),
    ((min_le_left _ _).trans (min_le_left _ _)).trans_lt hU.2⟩
  refine ⟨min Uold (min UX UB),⟨lt_min hOld.1 (lt_min hUX hUB.1),(min_le_left _ _).trans_lt hOld.2⟩,
    min (min W WO) WX,lt_min (lt_min hW hWO) hWX,?_⟩
  intro a ha' V₀ hV' Ωb rb φb hBg c S u hu
  have ha : a ∈ Ico (-Uold) 0 := ⟨(neg_le_neg (min_le_left _ _)).trans ha'.1,ha'.2⟩
  have hV : V₀ ∈ Ioc (0:ℝ) (min W WO) := ⟨hV'.1,hV'.2.trans (min_le_left _ _)⟩
  have ⟨_,bgU⟩ := restr ⟨(neg_le_neg ((min_le_right _ _).trans (min_le_right UX UB))).trans ha'.1,ha'.2⟩ hu hV.1 hBg
  obtain ⟨δX,hδX,BE,hBE,ME,hME,extcmp⟩ := hx u
    ⟨(neg_le_neg ((min_le_right _ _).trans (min_le_left UX UB))).trans (ha'.1.trans hu.1.le),hu.2⟩
    V₀ ⟨hV'.1,hV'.2.trans (min_le_right _ _)⟩ Ωb rb φb bgU
  have haU : a ∈ Ico (-U) 0 := ⟨(neg_le_neg ((min_le_left _ _).trans (min_le_left _ _))).trans ha.1,ha.2⟩
  have haO : a ∈ Ico (-UO) 0 :=
    ⟨(neg_le_neg ((min_le_left _ _).trans (min_le_right _ _))).trans ha.1,ha.2⟩
  obtain ⟨MO,hMO,eO,heO,hO⟩ := hOuter a haO u hu V₀
    ⟨hV.1,hV.2.trans (min_le_right _ _)⟩ Ωb rb φb hBg
  have huAt {v : ℝ} (h : UI ≤ v) : u ∈ Ico (-v) 0 :=
    ⟨(neg_le_neg ((min_le_right (min U UO) (min UI UF)).trans ((min_le_left UI UF).trans h))).trans (ha.1.trans hu.1.le),hu.2⟩
  have huG := huAt (min_le_left UG _)
  have huT := huAt ((min_le_right UG _).trans ((min_le_right US _).trans (min_le_right UC UT)))
  obtain ⟨M,hM,hMSize⟩ := hSize u (huAt ((min_le_right _ _).trans (min_le_left _ _)))
  obtain ⟨MF,hMF,eF,heF,hFirstSize⟩ := hFS u
    ⟨(neg_le_neg ((min_le_right _ _).trans (min_le_right UI UF))).trans (ha.1.trans hu.1.le),hu.2⟩
  obtain ⟨C,hC,hCComp⟩ := hCmp u (huAt ((min_le_right _ _).trans
    ((min_le_right _ _).trans (min_le_left _ _))))
  have hSolB := CovRootA.covRestrictDerived_sol_of_inputs hn ⟨hu.1.le,hu.2⟩ hV.1 hBg.1
  have hExtB := B0Univ.b0Extpos_restrict hV.1 hBg.1 hBg.2.2.1 ⟨hu.1.le,hu.2⟩
  have hκ := NegativeCut.background_coefficient hn hΛ ha.2 hV.1 hBg
  rw [hκ] at hExtB
  obtain ⟨hPaper,hCentreB⟩ := NonColl.nonCollapsingDataDefinition_smoothPaperBackground
    hn hΛ hu.2 hV.1 hSolB
  obtain ⟨Cd,hCd,δ,hδ,K,Ω,r,φ,h⟩ := hEach a haU V₀ ⟨hV.1,hV.2.trans (min_le_left _ _)⟩ Ωb rb φb hBg u hu
  have hGauge := b0GaugeFf_fromSolution_of_inputs hn hΛ hu.2 hSolB hExtB hV.1
  have hMono : StrictMonoOn (gaugeF u rb) (Icc (b0VGamma n u) V₀) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc _ _) hGauge.1.continuousOn
    intro v hv
    rw [← derivWithin_of_mem_nhds (mem_interior_iff_mem_nhds.mp hv)]
    exact (hGauge.2.1 v (interior_subset hv)).2
  have hL₀ := (b0Vchart_neg (n := n) hu.2).le
  have hMonoEnd := hMono ⟨hL₀,hV.1.le⟩ ⟨hL₀.trans hV.1.le,le_rfl⟩ hV.1
  change 2*rb (u,0) < 2*rb (u,V₀) at hMonoEnd
  let B := Cd*|u|^(c^2+2-2*η)
  have hB : 0 < B := mul_pos hCd (Real.rpow_pos_of_pos (abs_pos.mpr hu.2.ne) _)
  let margin := (rb (u,V₀)-rb (u,0))/B
  have hMargin : 0 < margin := div_pos (by linarith only [hMonoEnd]) hB
  let σ := min (min δ (min eO (min margin eF))) (min eS (min eC (min eT δX)))
  refine ⟨Cd,hCd,σ,⟨lt_min (lt_min hδ.1 (lt_min heO (lt_min hMargin heF))) (lt_min heS (lt_min heC (lt_min heT hδX))),((min_le_left _ _).trans (min_le_left _ _)).trans hδ.2⟩,K,Ω,r,φ,?_⟩
  intro T cut X d f F ρI ρS ρE
  refine ⟨max M (max MF MO),hM.trans_le (le_max_left _ _),C,hC,?_⟩
  have hBgCentre := hBg.1.2.2 u ⟨hu.1.le,hu.2⟩
  let L := b0VGamma n u
  have hL : L ≤ V₀ := (b0Vchart_neg (n := n) hu.2).le.trans hV.1.le
  have hz : (0:ℝ) ∈ gaugeF u rb '' Icc L V₀ :=
    ⟨L,⟨le_rfl,hL⟩,by change 2*rb (u,L) = 0; rw [hBgCentre.1,mul_zero]⟩
  let z := invFunOn (gaugeF u rb) (Icc L V₀) 0
  have hzL : z = L := by
    by_contra hne
    have hmem : z ∈ Icc L V₀ := invFunOn_mem hz
    have hp := hBg.2.2.2.1.1 (u,z) ⟨⟨hu.1.le,hu.2,hmem⟩,fun hc => hne hc.2.2⟩
    have hval : 2*rb (u,z) = 0 := invFunOn_eq hz
    linarith
  have hf : f 0 = phiCenterLog c u := by
    change φb (u,invFunOn (gaugeF u rb) (Icc L V₀) (2*0)) = _
    rw [mul_zero]
    change φb (u,z) = _
    rw [hzL]
    exact hBgCentre.2.2.1
  let exterior := fun ε =>
    let RE := fun w => r ε (u,K ε (cut ε w))
    let JE := Icc (ρE ε) (RE S)
    (∀ w ∈ Icc 0 S, |RE w-rb (u,w)| ≤ BE*ε*|u|^(c^2+2-2*η) ∧
      |iteratedDerivWithin 2 (d ε) JE (RE w) -
        (1-ε)*iteratedDerivWithin 2 f (Icc 0 (rb (u,V₀))) (rb (u,w))| ≤ ME*ε) ∧
      SurjOn RE (Icc 0 S) JE
  suffices hBoth : ∀ ε ∈ Ioo 0 σ, _ ∧ exterior ε ∧
      RetainedFirstStrip n Λ u ε (X ε) (K ε) (Ω ε) (r ε) (φ ε) rb φb ∧
      (min (uEps ε) (vCurveEps c Λ ε u) - u)/2 ≤ ρI ε ∧ _ by
    refine ⟨fun ε he => (hBoth ε he).1,fun ε he => (hBoth ε he).2.2.2.2, ?_,
      fun ε he => (hBoth ε he).2.2.1,fun ε he => (hBoth ε he).2.2.2.1,?_,BE,hBE,ME,hME,fun ε he => (hBoth ε he).2.1⟩
    · intro ε he
      have member := h ε ⟨he.1,he.2.trans_le ((min_le_left _ _).trans (min_le_left _ _))⟩
      exact ⟨member.1,member.2.2.2.2⟩
    intro e he
    refine COV_NEGFAM_zero_join_of_rate (g := fun ε => d ε 0)
      (show 0 < |f 0|+1 by positivity) ?_ he
    intro ε hε
    rw [(hBoth ε hε).1.2.2.2.2.2.2.1,show (1-ε)*f 0-f 0 = -(f 0*ε) by ring,
      abs_neg,abs_mul,abs_of_pos hε.1]
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hε.1.le
  intro ε hε
  have heδ : ε ∈ Ioo 0 δ := ⟨hε.1,hε.2.trans_le ((min_le_left _ _).trans (min_le_left _ _))⟩
  have heT' : ε < eT := hε.2.trans_le ((min_le_right _ _).trans
    ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left eT δX))))
  have he16 := heT'.trans_le heT₁
  have horder := (hG c (b0c_sq_eq n hn) u huG ε ⟨hε.1,lt_min he16
    (heδ.2.trans_le (hδ.2.trans (min_le_right _ _)))⟩).2.1
  obtain ⟨⟨hut,htZero,hZeroCut,hSol,hZero,hSlope⟩,hSeam,_,hExt,hNat⟩ := h ε heδ
  obtain ⟨_,ht,hCut,hK,hInner,J,XL,hJ,dev,_,hDom,hΩ,hr,hφ,hTop,_⟩ := hNat
  let t := uEps ε
  let vI := vCurveEps c Λ ε u
  let vS := epsilonSeam c Λ ε
  let V₂ := epsilonVSeam n c Λ ε
  let old := Icc (b0VGamma n t) V₀
  have hn₁ : 1 ≤ n := by omega
  have hc : cEps c ε ≠ 0 := mul_ne_zero (by linarith only [he16]) (b0Par_c_pos n hn).ne'
  have hvI : vI < 0 := vCurveEps_neg _ _ _ _ hΛ hc hu.2
  have hvS : vS < 0 := vCurveEps_neg _ _ _ _ hΛ hc ht
  have hIS : vI < vS := RrChainC.rr64bW_curveStrictMono hΛ hc hu.2.le ht.le hut
  have hV₂ : V₂ < 0 := b0Vchart_neg hvS
  have hL₂ : b0VGamma n t < V₂ := (b0Vchart_lt_iff hn₁ ht hvS).2 (horder t ⟨hut.le,le_rfl⟩)
  have h₂ : V₂ ∈ old := ⟨hL₂.le,hV₂.le.trans hV.1.le⟩
  have h0 : (0:ℝ) ∈ old := ⟨(hL₂.trans hV₂).le,hV.1.le⟩
  have hLeft : b0VGamma n t ∈ old := ⟨le_rfl,h0.1.trans h0.2⟩
  have ht₂ : t < K ε V₂ := (hK.mapsTo hLeft).1.trans_lt (hK.strictMonoOn hLeft h₂ hL₂)
  have hCut₂ := hK.strictMonoOn h₂ h0 hV₂
  have hFirst : u < F ε vI ∧ F ε vI < K ε V₂ := by
    by_cases hv : vI ≤ t
    · rw [show F ε vI = vI from ite_eq_left hv]
      exact ⟨horder u ⟨le_rfl,hut.le⟩,hv.trans_lt ht₂⟩
    · have hVI : b0Vchart n vI < V₂ := (b0Vchart_lt_iff hn₁ hvI hvS).2 hIS
      have hi : b0Vchart n vI ∈ old := ⟨((b0Vchart_lt_iff hn₁ ht hvI).2 (lt_of_not_ge hv)).le,
        hVI.le.trans h₂.2⟩
      rw [show F ε vI = K ε (b0Vchart n vI) from ite_eq_right hv]
      exact ⟨hut.trans_le (hK.mapsTo hi).1,hK.strictMonoOn hi h₂ hVI⟩
  have hEnd : K ε 0 < X ε := hZeroCut
  let I := Icc u (X ε)
  let radius := fun v => r ε (u,v)
  obtain ⟨hR,hReg⟩ := COV_NEGFAM_radial_datum hut (htZero.trans hEnd) hSol hZero hSlope
  have huX := hut.trans (htZero.trans hEnd)
  have huI : u ∈ I := left_mem_Icc.mpr huX.le
  have h₃I : K ε 0 ∈ I := ⟨(hut.trans htZero).le,hEnd.le⟩
  have h₂I : K ε V₂ ∈ I := ⟨(hut.trans ht₂).le,hCut₂.le.trans hEnd.le⟩
  have h₁I : F ε vI ∈ I := ⟨hFirst.1.le,hFirst.2.le.trans h₂I.2⟩
  have hZeroI : 0 < ρI ε := hZero ▸ hR.strictMonoOn huI h₁I hFirst.1
  have hCentre := (dev.centre (u,u)
    ⟨dev.contains (Or.inl ⟨rfl,le_rfl,hut.le⟩),rfl⟩).2.2.2
  have hInv : invFunOn radius I 0 = u := hZero ▸ hR.leftInvOn huI
  have hScalar : d ε 0 = (1-ε)*f 0 := by
    change φ ε (u,invFunOn radius I 0) = _
    rw [hInv,← hφ,hCentre,hf]
    simp only [phiCenterLog]
    ring
  refine ⟨⟨hSol,hZeroI,hR.strictMonoOn h₁I h₂I hFirst.2,hR.strictMonoOn h₂I h₃I hCut₂,
    hR.strictMonoOn h₃I (right_mem_Icc.mpr huX.le) hEnd,hReg,hScalar,hSeam,hExt⟩,?_⟩
  obtain ⟨hts,hsb,hb,_,_⟩ := hSeamOrder u hu.2 (by rw [abs_of_neg hu.2]; exact neg_le.mp huT.1)
    ε hε.1 heT'.le hut
  have hex : exterior ε := by
    have hεX : ε ∈ Ioo 0 δX := ⟨hε.1,hε.2.trans_le ((min_le_right _ _).trans
      ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right eT δX))))⟩
    have ⟨hS,hWide,_,_⟩ := NegativeCut.cut_chart (ε := ε) ((neg_lt_neg hU.2).trans_le haU.1)
      hV.1 hu hBg ⟨hε.1,heδ.2.le.trans hδ.2⟩
    change 0 < S at hS
    change 2*S ≤ T ε V₀ at hWide
    have hh := extcmp ε hεX S ⟨hS,min_le_right _ _⟩ (le_trans (by linarith only [hS] : S ≤ 2*S) hWide)
      hCut (hts.trans hsb) hb dev hDom hK hInner hJ (hr.symm ▸ hφ.symm ▸ hTop)
    simpa only [hr,hφ] using hh
  refine ⟨hex,?_⟩
  obtain ⟨hzF,hsF,hsX,hLower,hAxis,hPos,hTr⟩ :=
    COV_NEGFAM_lower_patch hn hΛ hu.1.le hut hCut hBg hts hsb hb hIS.le hK hInner hJ
      dev hDom (hr.symm ▸ hφ.symm ▸ hTop)
  rw [hΩ,hr,hφ] at hLower hAxis
  rw [hr] at hPos
  rw [hr,hφ] at hTr
  change F ε vI = vI at hzF
  refine ⟨⟨hzF,hsF,hut,hts,hsb.trans hb,(horder u ⟨le_rfl,hut.le⟩).le,hIS.le,
    hsX,hLower,hAxis,fun v hv => hPos (t,v) ⟨hut.le,le_rfl,hv⟩,hTr,hR.strictMonoOn⟩,?_⟩
  dsimp only [ρI]
  rw [hzF]
  let x := min t vI
  have hux : u ≤ x := le_min hut.le (horder u ⟨le_rfl,hut.le⟩).le
  have hxI : x ≤ vI := min_le_right _ _
  have hreach := (NonColl.innerIncomingCone_radiusLower hΛ.le hux
    (min_le_left t vI) (hxI.trans hIS.le) hLower hAxis).2
  have hIX := hIS.le.trans hsX
  refine ⟨hreach.trans (hR.strictMonoOn.monotoneOn ⟨hux,hxI.trans hIX⟩
    ⟨hux.trans hxI,hIX⟩ hxI),?_⟩
  have he1 := heδ.2.trans_le (hδ.2.trans (min_le_right _ _))
  have hεS : ε ∈ Ioo 0 (min eS (eps1 u)) :=
    ⟨hε.1,lt_min (hε.2.trans_le ((min_le_right _ _).trans (min_le_left _ _))) he1⟩
  have hεC : ε ∈ Ioo 0 (min eC (eps1 u)) := ⟨hε.1,lt_min
    (hε.2.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))) he1⟩
  have hMSize' := hMSize _ _ _ (hPaper 3 (by decide)) hCentreB ε hεS _ _ _ (X ε)
    (horder u ⟨le_rfl,hut.le⟩) (hIS.le.trans hsX) hLower hAxis hTr hR.strictMonoOn hReg
  have hCComp' := hCComp V₀ hV.1 Ωb rb φb hSolB hExtB ε hεC _ _ _ (X ε) hsX hLower hAxis hPos hTr
      hR.strictMonoOn hIS.le
  have heOM : ε < min eO (min margin eF) := hε.2.trans_le ((min_le_left _ _).trans (min_le_right _ _))
  have hSizes := hO ε ⟨hε.1,heOM.trans_le (min_le_left _ _)⟩
    he1 hut (hts.trans hsb) hb hL₂ hV₂ _ hCut hK hInner hJ dev hDom (hr.symm ▸ hφ.symm ▸ hTop)
  dsimp only at hSizes
  rw [hr,hφ] at hSizes
  have hRoom := (lt_div_iff₀ hB).mp (heOM.trans_le ((min_le_right _ _).trans (min_le_left _ _)))
  have hSeamBound := (abs_le.mp hSeam).2
  change ρE ε - rb (u,0) ≤ Cd*ε*|u|^(c^2+2-2*η) at hSeamBound
  dsimp only [B] at hRoom
  have hE : ρE ε ≤ rb (u,V₀) := by linarith only [hSeamBound,hRoom]
  have hFS' := hFirstSize V₀ hV.1 Ωb rb φb hSolB.1 hCentreB ε
    ⟨hε.1,lt_min (heOM.trans_le ((min_le_right _ _).trans (min_le_right _ _))) he1⟩
    hut hts (horder u ⟨le_rfl,hut.le⟩).le hIS.le _ _ _ (X ε) hsX hLower hAxis
    (fun v hv => hPos _ ⟨hut.le,le_rfl,hv⟩) hTr hR.strictMonoOn
  refine ⟨fun j hj ρ hρ => (hMSize' j hj ρ hρ).trans (le_max_left _ _),hCComp',
    Icc_subset_Icc_right hE,hSizes.1.trans (mul_le_mul_of_nonneg_right
      ((le_max_right _ _).trans (le_max_right _ _)) hε.1.le),?_⟩
  intro P hP j hj ρ hρ
  rcases List.mem_cons.mp hP with rfl | hP
  · exact (hMSize' j hj.2 ρ hρ).trans (le_max_left _ _)
  rcases List.mem_cons.mp hP with rfl | hP
  · change ρ ∈ Icc (r ε (u,vI)) (r ε (u,K ε V₂)) at hρ
    change |iteratedDerivWithin j _ (Icc (r ε (u,vI)) (r ε (u,K ε V₂))) ρ| ≤ _
    rw [show K ε V₂ = vS from hsF] at hρ ⊢
    exact (hFS' j hj.2 ρ hρ).trans ((le_max_left _ _).trans (le_max_right _ _))
  exact (hSizes.2 P hP j hj ρ hρ).trans ((le_max_right _ _).trans (le_max_right _ _))

theorem COV_NEGFAM_regional_estimates_with_reach (h₆ : Skel.COV_V6) (Λ : ℝ) (hΛ : Λ < 0)
    (n : ℕ) (hn : 4 ≤ n) :
    ∃ η ∈ Ioc (0:ℝ) (min (1/(4*(n:ℝ))) ((2-alphaC (b0c n))/4)),
    ∃ A > (0:ℝ), ∀ κ CE CI : ℝ, ∃ U ∈ Ioo (0:ℝ) 1, ∃ W > (0:ℝ),
    ∀ a ∈ Ico (-U) (0:ℝ), ∀ V₀ ∈ Ioc (0:ℝ) W, ∀ Ωb rb φb : ℝ × ℝ → ℝ,
    IsB0Background n Λ κ CE CI a V₀ Ωb rb φb →
    let c := b0c n
    let S := min (min 1 (κ/(2*CE)) * (4:ℝ)^(-(c^2+2)) * V₀/2) V₀
    ∀ u ∈ Ioo a 0, ∃ Cd > (0:ℝ), ∃ δ ∈ Ioc (0:ℝ) (min 1 (eps1 u)),
    ∃ (K : ℝ → ℝ → ℝ) (Ω r φ : ℝ → ℝ × ℝ → ℝ),
    let T := bnTildeV n u V₀ Ωb rb
    let cut := fun ε w => invFunOn (T ε) (Icc 0 V₀) w
    let X := fun ε => K ε (cut ε S)
    let d := fun ε => coneDatum u u (X ε) (r ε) (φ ε)
    let f := initialScalar n u V₀ rb φb
    let F := fun ε v => if v ≤ uEps ε then v else K ε (b0Vchart n v)
    let ρI := fun ε => r ε (u,F ε (vCurveEps c Λ ε u))
    let ρS := fun ε => r ε (u,K ε (epsilonVSeam n c Λ ε))
    let ρE := fun ε => r ε (u,K ε 0)
    ∃ M > 0, ∃ C > 0,
    (∀ ε ∈ Ioo 0 δ,
      IsDoubleNullSolution 3 Λ (kM u (uEps ε) (X ε)) (Ω ε) (r ε) (φ ε) ∧
      0 < ρI ε ∧ ρI ε < ρS ε ∧ ρS ε < ρE ε ∧ ρE ε < r ε (u,X ε) ∧
      ContDiffOn ℝ 3 (d ε) (Icc 0 (r ε (u,X ε))) ∧
      d ε 0 = (1-ε)*f 0 ∧
      |ρE ε - rb (u,0)| ≤ Cd*ε*|u|^(c^2+2-2*η) ∧
      (A ≤ CE → ∀ w ∈ Icc 0 S,
        |r ε (u,K ε (cut ε w)) - rb (u,w)| ≤ Cd*ε*|u|^(c^2+2-2*η))) ∧
    (∀ ε ∈ Ioo 0 δ,
      let I := Icc 0 (ρI ε)
      let B := Icc 0 (rb (u,V₀))
      (∀ j ≤ 3, ∀ ρ ∈ I, |iteratedDerivWithin j (d ε) I ρ| ≤ M) ∧
      (I ⊆ B ∧ ∀ i ≤ 2, ∀ ρ ∈ I,
        |iteratedDerivWithin i (d ε) I ρ - iteratedDerivWithin i f B ρ| ≤ C*ε) ∧
      Icc 0 (ρE ε) ⊆ B ∧
      ρE ε - ρS ε ≤ M*ε ∧
      ∀ P ∈ [Icc 0 (ρI ε), Icc (ρI ε) (ρS ε), Icc (ρS ε) (ρE ε), Icc (ρE ε) (r ε (u,X ε))],
        ∀ j ∈ Icc (1:ℕ) 3, ∀ ρ ∈ P, |iteratedDerivWithin j (d ε) P ρ| ≤ M) ∧
    (∀ ε ∈ Ioo 0 δ, RetainedFirstStrip n Λ u ε (X ε) (K ε) (Ω ε) (r ε) (φ ε) rb φb) ∧
    (∀ ε ∈ Ioo 0 δ, (min (uEps ε) (vCurveEps c Λ ε u) - u)/2 ≤ ρI ε) ∧
    (∀ e ≤ δ, Tendsto (fun lam : ℝ => if lam < 0 then d (-lam) 0 else f 0)
      (𝓝[Ioc (-e) 0] 0) (𝓝 (f 0))) ∧
    ∃ B > (0:ℝ), ∃ N > (0:ℝ), ∀ ε ∈ Ioo 0 δ,
      let RE := fun w => r ε (u,K ε (cut ε w))
      let JE := Icc (ρE ε) (RE S)
      (∀ w ∈ Icc 0 S, |RE w-rb (u,w)| ≤ B*ε*|u|^(c^2+2-2*η) ∧
        |iteratedDerivWithin 2 (d ε) JE (RE w) -
          (1-ε)*iteratedDerivWithin 2 f (Icc 0 (rb (u,V₀))) (rb (u,w))| ≤ N*ε) ∧
      SurjOn RE (Icc 0 S) JE := by
  obtain ⟨η,hη,A,hA,each⟩ := COV_NEGFAM_regional_estimates_with_native h₆ Λ hΛ n hn
  refine ⟨η,hη,A,hA,?_⟩
  intro κ CE CI
  obtain ⟨U,hU,W,hW,cones⟩ := each κ CE CI
  refine ⟨U,hU,W,hW,?_⟩
  intro a ha V₀ hV Ωb rb φb bg c S u hu
  obtain ⟨Cd,hCd,δ,hδ,K,Ω,r,φ,M,hM,C,hC,geo,rows,_,rest⟩ :=
    cones a ha V₀ hV Ωb rb φb bg u hu
  exact ⟨Cd,hCd,δ,hδ,K,Ω,r,φ,M,hM,C,hC,geo,rows,rest⟩

/-- Regional estimates with the original exterior comparison on the retained family. -/
theorem COV_NEGFAM_regional_exterior_estimates (h₆ : Skel.COV_V6) (Λ : ℝ) (hΛ : Λ < 0)
    (n : ℕ) (hn : 4 ≤ n) :
    ∃ η ∈ Ioc (0:ℝ) (min (1/(4*(n:ℝ))) ((2-alphaC (b0c n))/4)),
    ∃ A > (0:ℝ), ∀ κ CE CI : ℝ, ∃ U ∈ Ioo (0:ℝ) 1, ∃ W > (0:ℝ),
    ∀ a ∈ Ico (-U) (0:ℝ), ∀ V₀ ∈ Ioc (0:ℝ) W, ∀ Ωb rb φb : ℝ × ℝ → ℝ,
    IsB0Background n Λ κ CE CI a V₀ Ωb rb φb →
    let c := b0c n
    let S := min (min 1 (κ/(2*CE)) * (4:ℝ)^(-(c^2+2)) * V₀/2) V₀
    ∀ u ∈ Ioo a 0, ∃ Cd > (0:ℝ), ∃ δ ∈ Ioc (0:ℝ) (min 1 (eps1 u)),
    ∃ (K : ℝ → ℝ → ℝ) (Ω r φ : ℝ → ℝ × ℝ → ℝ),
    let T := bnTildeV n u V₀ Ωb rb
    let cut := fun ε w => invFunOn (T ε) (Icc 0 V₀) w
    let X := fun ε => K ε (cut ε S)
    let d := fun ε => coneDatum u u (X ε) (r ε) (φ ε)
    let f := initialScalar n u V₀ rb φb
    let F := fun ε v => if v ≤ uEps ε then v else K ε (b0Vchart n v)
    let ρI := fun ε => r ε (u,F ε (vCurveEps c Λ ε u))
    let ρS := fun ε => r ε (u,K ε (epsilonVSeam n c Λ ε))
    let ρE := fun ε => r ε (u,K ε 0)
    ∃ M > 0, ∃ C > 0,
    (∀ ε ∈ Ioo 0 δ,
      IsDoubleNullSolution 3 Λ (kM u (uEps ε) (X ε)) (Ω ε) (r ε) (φ ε) ∧
      0 < ρI ε ∧ ρI ε < ρS ε ∧ ρS ε < ρE ε ∧ ρE ε < r ε (u,X ε) ∧
      ContDiffOn ℝ 3 (d ε) (Icc 0 (r ε (u,X ε))) ∧
      d ε 0 = (1-ε)*f 0 ∧
      |ρE ε - rb (u,0)| ≤ Cd*ε*|u|^(c^2+2-2*η) ∧
      (A ≤ CE → ∀ w ∈ Icc 0 S,
        |r ε (u,K ε (cut ε w)) - rb (u,w)| ≤ Cd*ε*|u|^(c^2+2-2*η))) ∧
    (∀ ε ∈ Ioo 0 δ,
      let I := Icc 0 (ρI ε)
      let B := Icc 0 (rb (u,V₀))
      (∀ j ≤ 3, ∀ ρ ∈ I, |iteratedDerivWithin j (d ε) I ρ| ≤ M) ∧
      (I ⊆ B ∧ ∀ i ≤ 2, ∀ ρ ∈ I,
        |iteratedDerivWithin i (d ε) I ρ - iteratedDerivWithin i f B ρ| ≤ C*ε) ∧
      Icc 0 (ρE ε) ⊆ B ∧
      ρE ε - ρS ε ≤ M*ε ∧
      ∀ P ∈ [Icc 0 (ρI ε), Icc (ρI ε) (ρS ε), Icc (ρS ε) (ρE ε), Icc (ρE ε) (r ε (u,X ε))],
        ∀ j ∈ Icc (1:ℕ) 3, ∀ ρ ∈ P, |iteratedDerivWithin j (d ε) P ρ| ≤ M) ∧
    (∀ e ≤ δ, Tendsto (fun lam : ℝ => if lam < 0 then d (-lam) 0 else f 0)
      (𝓝[Ioc (-e) 0] 0) (𝓝 (f 0))) ∧
    ∃ B > (0:ℝ), ∃ N > (0:ℝ), ∀ ε ∈ Ioo 0 δ,
      let RE := fun w => r ε (u,K ε (cut ε w))
      let JE := Icc (ρE ε) (RE S)
      (∀ w ∈ Icc 0 S, |RE w-rb (u,w)| ≤ B*ε*|u|^(c^2+2-2*η) ∧
        |iteratedDerivWithin 2 (d ε) JE (RE w) -
          (1-ε)*iteratedDerivWithin 2 f (Icc 0 (rb (u,V₀))) (rb (u,w))| ≤ N*ε) ∧
      SurjOn RE (Icc 0 S) JE := by
  obtain ⟨η,hη,A,hA,allCones⟩ := COV_NEGFAM_regional_estimates_with_reach h₆ Λ hΛ n hn
  refine ⟨η,hη,A,hA,?_⟩
  intro κ CE CI
  obtain ⟨U,hU,W,hW,cones⟩ := allCones κ CE CI
  refine ⟨U,hU,W,hW,?_⟩
  intro a ha V₀ hV Ωb rb φb bg c S u hu
  obtain ⟨Cd,hCd,δ,hδ,K,Ω,r,φ,M,hM,C,hC,geo,rows,_,_,center,ext⟩ :=
    cones a ha V₀ hV Ωb rb φb bg u hu
  exact ⟨Cd,hCd,δ,hδ,K,Ω,r,φ,M,hM,C,hC,geo,rows,center,ext⟩

/-- On the selected family the Region I jets through order two approach the
background at rate ε. The size bounds on all four closed radial pieces
hold with a single constant down to ε = 0 on the fixed cone. -/
theorem COV_NEGFAM_regional_estimates (h₆ : Skel.COV_V6) (Λ : ℝ) (hΛ : Λ < 0)
    (n : ℕ) (hn : 4 ≤ n) :
    ∃ η ∈ Ioc (0:ℝ) (min (1/(4*(n:ℝ))) ((2-alphaC (b0c n))/4)),
    ∃ A > (0:ℝ), ∀ κ CE CI : ℝ, ∃ U ∈ Ioo (0:ℝ) 1, ∃ W > (0:ℝ),
    ∀ a ∈ Ico (-U) (0:ℝ), ∀ V₀ ∈ Ioc (0:ℝ) W, ∀ Ωb rb φb : ℝ × ℝ → ℝ,
    IsB0Background n Λ κ CE CI a V₀ Ωb rb φb →
    let c := b0c n
    let S := min (min 1 (κ/(2*CE)) * (4:ℝ)^(-(c^2+2)) * V₀/2) V₀
    ∀ u ∈ Ioo a 0, ∃ Cd > (0:ℝ), ∃ δ ∈ Ioc (0:ℝ) (min 1 (eps1 u)),
    ∃ (K : ℝ → ℝ → ℝ) (Ω r φ : ℝ → ℝ × ℝ → ℝ),
    let T := bnTildeV n u V₀ Ωb rb
    let cut := fun ε w => invFunOn (T ε) (Icc 0 V₀) w
    let X := fun ε => K ε (cut ε S)
    let d := fun ε => coneDatum u u (X ε) (r ε) (φ ε)
    let f := initialScalar n u V₀ rb φb
    let F := fun ε v => if v ≤ uEps ε then v else K ε (b0Vchart n v)
    let ρI := fun ε => r ε (u,F ε (vCurveEps c Λ ε u))
    let ρS := fun ε => r ε (u,K ε (epsilonVSeam n c Λ ε))
    let ρE := fun ε => r ε (u,K ε 0)
    ∃ M > 0, ∃ C > 0,
    (∀ ε ∈ Ioo 0 δ,
      IsDoubleNullSolution 3 Λ (kM u (uEps ε) (X ε)) (Ω ε) (r ε) (φ ε) ∧
      0 < ρI ε ∧ ρI ε < ρS ε ∧ ρS ε < ρE ε ∧ ρE ε < r ε (u,X ε) ∧
      ContDiffOn ℝ 3 (d ε) (Icc 0 (r ε (u,X ε))) ∧
      d ε 0 = (1-ε)*f 0 ∧
      |ρE ε - rb (u,0)| ≤ Cd*ε*|u|^(c^2+2-2*η) ∧
      (A ≤ CE → ∀ w ∈ Icc 0 S,
        |r ε (u,K ε (cut ε w)) - rb (u,w)| ≤ Cd*ε*|u|^(c^2+2-2*η))) ∧
    (∀ ε ∈ Ioo 0 δ,
      let I := Icc 0 (ρI ε)
      let B := Icc 0 (rb (u,V₀))
      (∀ j ≤ 3, ∀ ρ ∈ I, |iteratedDerivWithin j (d ε) I ρ| ≤ M) ∧
      (I ⊆ B ∧ ∀ i ≤ 2, ∀ ρ ∈ I,
        |iteratedDerivWithin i (d ε) I ρ - iteratedDerivWithin i f B ρ| ≤ C*ε) ∧
      Icc 0 (ρE ε) ⊆ B ∧
      ρE ε - ρS ε ≤ M*ε ∧
      ∀ P ∈ [Icc 0 (ρI ε), Icc (ρI ε) (ρS ε), Icc (ρS ε) (ρE ε), Icc (ρE ε) (r ε (u,X ε))],
        ∀ j ∈ Icc (1:ℕ) 3, ∀ ρ ∈ P, |iteratedDerivWithin j (d ε) P ρ| ≤ M) ∧
    ∀ e ≤ δ, Tendsto (fun lam : ℝ => if lam < 0 then d (-lam) 0 else f 0)
      (𝓝[Ioc (-e) 0] 0) (𝓝 (f 0)) := by
  obtain ⟨η,hη,A,hA,H⟩ := COV_NEGFAM_regional_exterior_estimates h₆ Λ hΛ n hn
  refine ⟨η,hη,A,hA,?_⟩
  intro κ CE CI
  obtain ⟨U,hU,W,hW,cones⟩ := H κ CE CI
  refine ⟨U,hU,W,hW,?_⟩
  intro a ha V₀ hV Ωb rb φb hBg c S u hu
  obtain ⟨Cd,hCd,δ,hδ,K,Ω,r,φ,M,hM,C,hC,geo,rows,center,_⟩ :=
    cones a ha V₀ hV Ωb rb φb hBg u hu
  exact ⟨Cd,hCd,δ,hδ,K,Ω,r,φ,M,hM,C,hC,geo,rows,center⟩

/-- Strict ordering of the four radial pieces and the centre trace for the
chosen physical family, uniformly down to zero. The mixed coordinate on the
moving curve uses the identity on the left of the terminal label. -/
theorem COV_NEGFAM_regional_family (h₆ : Skel.COV_V6) (Λ : ℝ) (hΛ : Λ < 0)
    (n : ℕ) (hn : 4 ≤ n) :
    ∃ η ∈ Ioc (0:ℝ) (min (1/(4*(n:ℝ))) ((2-alphaC (b0c n))/4)),
    ∃ A > (0:ℝ), ∀ κ CE CI : ℝ, ∃ U ∈ Ioo (0:ℝ) 1, ∃ W > (0:ℝ),
    ∀ a ∈ Ico (-U) (0:ℝ), ∀ V₀ ∈ Ioc (0:ℝ) W, ∀ Ωb rb φb : ℝ × ℝ → ℝ,
    IsB0Background n Λ κ CE CI a V₀ Ωb rb φb →
    let c := b0c n
    let S := min (min 1 (κ/(2*CE)) * (4:ℝ)^(-(c^2+2)) * V₀/2) V₀
    ∀ u ∈ Ioo a 0, ∃ Cd > (0:ℝ), ∃ δ ∈ Ioc (0:ℝ) (min 1 (eps1 u)),
    ∃ (K : ℝ → ℝ → ℝ) (Ω r φ : ℝ → ℝ × ℝ → ℝ),
    let T := bnTildeV n u V₀ Ωb rb
    let cut := fun ε w => invFunOn (T ε) (Icc 0 V₀) w
    let X := fun ε => K ε (cut ε S)
    let d := fun ε => coneDatum u u (X ε) (r ε) (φ ε)
    let f := initialScalar n u V₀ rb φb
    let F := fun ε v => if v ≤ uEps ε then v else K ε (b0Vchart n v)
    let ρI := fun ε => r ε (u,F ε (vCurveEps c Λ ε u))
    let ρS := fun ε => r ε (u,K ε (epsilonVSeam n c Λ ε))
    let ρE := fun ε => r ε (u,K ε 0)
    (∀ ε ∈ Ioo 0 δ,
      IsDoubleNullSolution 3 Λ (kM u (uEps ε) (X ε)) (Ω ε) (r ε) (φ ε) ∧
      0 < ρI ε ∧ ρI ε < ρS ε ∧ ρS ε < ρE ε ∧ ρE ε < r ε (u,X ε) ∧
      ContDiffOn ℝ 3 (d ε) (Icc 0 (r ε (u,X ε))) ∧
      d ε 0 = (1-ε)*f 0 ∧
      |ρE ε - rb (u,0)| ≤ Cd*ε*|u|^(c^2+2-2*η) ∧
      (A ≤ CE → ∀ w ∈ Icc 0 S,
        |r ε (u,K ε (cut ε w)) - rb (u,w)| ≤ Cd*ε*|u|^(c^2+2-2*η))) ∧
    ∀ e ≤ δ, Tendsto (fun lam : ℝ => if lam < 0 then d (-lam) 0 else f 0)
      (𝓝[Ioc (-e) 0] 0) (𝓝 (f 0)) := by
  obtain ⟨η,hη,A,hA,H⟩ := COV_NEGFAM_regional_estimates h₆ Λ hΛ n hn
  refine ⟨η,hη,A,hA,?_⟩
  intro κ CE CI
  obtain ⟨U,hU,W,hW,cones⟩ := H κ CE CI
  refine ⟨U,hU,W,hW,?_⟩
  intro a ha V₀ hV Ωb rb φb hBg c S u hu
  obtain ⟨Cd,hCd,δ,hδ,K,Ω,r,φ,_,_,_,_,hGeom,_,hCentre⟩ :=
    cones a ha V₀ hV Ωb rb φb hBg u hu
  exact ⟨Cd,hCd,δ,hδ,K,Ω,r,φ,hGeom,hCentre⟩

end CriticalCollapse.Cond
