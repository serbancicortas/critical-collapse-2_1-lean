module

public import CriticalCollapse.Proofs.CondCOV_NEGFAM.IncomingData
public import CriticalCollapse.Proofs.CondCOV_NEGFAM.StandingMember
public import CriticalCollapse.Proofs.CondCOV_NEGFAM.CutGeometry
public import CriticalCollapse.Proofs.B0Univ.Background
public import CriticalCollapse.Proofs.Rii283.UniformCurveData
public import CriticalCollapse.Proofs.Skel.COV_V6

@[expose] public section

namespace CriticalCollapse.Cond

open Set Function B0 B0x287 BnChainA DoubleNull Elem FrontierBP Geom LocRi191 P66ExtA

set_option autoImplicit false
set_option maxRecDepth 4096

/-- The full physical domain, retained cut, and seam comparison for the same
standing member. The physical cut uses the original exterior coefficient.
The error estimate extends across that cut when this coefficient also covers
the uniform curve-data bound. -/
theorem COV_NEGFAM_retained_member (h₆ : Skel.COV_V6)
    (n : ℕ) (hn : 4 ≤ n) (Λ : ℝ) (hΛ : Λ < 0)
    (η : ℝ) (hη : η ∈ Ioc (0 : ℝ) (min (1/(4*(n:ℝ))) ((2-alphaC (b0c n))/4))) :
    ∃ A > (0 : ℝ), ∀ κ CE CI : ℝ, ∃ U ∈ Ioo (0:ℝ) 1, ∃ W > (0:ℝ), ∃ Cd > (0:ℝ),
    ∀ a ∈ Ico (-U) (0:ℝ), ∀ V₀ ∈ Ioc (0:ℝ) W, ∀ Ω r φ : ℝ × ℝ → ℝ,
    IsB0Background n Λ κ CE CI a V₀ Ω r φ →
    let q := b0c n^2
    let S := min (min 1 (κ/(2*CE)) * (4:ℝ)^(-(q+2)) * V₀/2) V₀
    ∀ u ∈ Ioo a 0, ∃ δ ∈ Ioc (0:ℝ) (min 1 (eps1 u)), ∀ ε ∈ Ioo (0:ℝ) δ,
    let t := uEps ε
    let L := Icc (b0VGamma n t) V₀
    let T := bnTildeV n u V₀ Ω r ε
    let cut := invFunOn T (Icc 0 V₀)
    let datum := phiCenterLog ((1-ε)*b0c n)
    let DB := b0P n u V₀
    ∃ (K J : ℝ → ℝ) (XL : ℝ → ℝ × ℝ × ℝ),
    ∃ dev : BackwardDevelopment 3 Λ (kM u t (K V₀)) (dataM u t (K V₀)) centerLine datum
      (fun p => Real.exp (Gcc258.mixedDatum t datum XL p).2.1)
      (fun p => (Gcc258.mixedDatum t datum XL p).1)
      (fun p => (Gcc258.mixedDatum t datum XL p).2.2),
      IsMaximalBackwardDevelopment dev ∧ dev.domain = kM u t (K V₀) ∧
      IsIncrDiffeoOn 4 K (invFunOn K L) L (Icc t (K V₀)) ∧
      (∀ V, HasDerivAt K (J V) V ∧ 0 < J V) ∧
      EqOn K (GammaCe.inverseOutgoingChart n) (Icc (b0VGamma n t) (b0VC n Λ t)) ∧
      (∀ V ∈ L, dev.radius (t,K V) = r (t,V) ∧ dev.scalar (t,K V) = (1-ε)*φ (t,V) ∧
         dev.lapse (t,K V)*J V = (2:ℝ)^(ε*(2-ε)) *
            (Gt36.bondiGamma DB Ω r (t,V))^((1-ε)^2) * partialV DB r (t,V)) ∧
      (∀ V ∈ Icc 0 V₀, dev.lapse (t,K V)*J V / bnTildeJacobian n u V₀ Ω r ε V =
        |t|^(-ε*q*(2-ε))*Ω (t,V)) ∧
      cut S ∈ Ioo 0 V₀ ∧ T (cut S) = S ∧
      u < t ∧ t < K 0 ∧ K 0 < K (cut S) ∧
      IsDoubleNullSolution 3 Λ (kM u t (K (cut S))) dev.lapse dev.radius dev.scalar ∧
      dev.radius (u,u) = 0 ∧
      (∀ v ∈ Icc u (K (cut S)), 0 < partialV (kM u t (K (cut S))) dev.radius (u,v)) ∧
      |dev.radius (u,K 0) - r (u,0)| ≤ Cd*ε*|u|^(q+2-2*η) ∧
      (∀ w ∈ Icc 0 (min (min 1 (κ/(2*(max 1 (max A CE)))) * (4:ℝ)^(-(q+2)) * V₀/2) V₀),
        |dev.radius (u,K (cut w)) - r (u,w)| ≤ Cd*ε*|u|^(q+2-2*η)) ∧
      (A ≤ CE → ∀ w ∈ Icc 0 S,
        |dev.radius (u,K (cut w)) - r (u,w)| ≤ Cd*ε*|u|^(q+2-2*η)) := by
  obtain ⟨UD,hUD,A,hA,hCurves⟩ := COV_NEGFAM_curve_data_domains n hn Λ hΛ
  obtain ⟨UM,hUM,hMember⟩ := COV_NEGFAM_standing_member n hn Λ hΛ
  refine ⟨A,hA,?_⟩
  intro κ CE CI
  let B := max 1 (max A CE)
  have hB : 1 ≤ B := le_max_left _ _
  have hAB : A ≤ B := (le_max_left _ _).trans (le_max_right _ _)
  have hCEB : CE ≤ B := (le_max_right _ _).trans (le_max_right _ _)
  have hPackage := h₆ n hn Λ hΛ η hη B hB
  refine hPackage.elim (fun U₆ hU' => hU'.2.2.elim (fun W hW' => hW'.2.2.elim ?_))
  intro Cd hCd
  let U := min (1/2:ℝ) (min UD (min UM U₆))
  have hU : 0 < U := lt_min (by norm_num) (lt_min hUD (lt_min hUM hU'.1))
  have hUlt : U < 1 := (min_le_left _ _).trans_lt (by norm_num)
  refine ⟨U,⟨hU,hUlt⟩,W,hW'.1,Cd,hCd.1,?_⟩
  intro a ha V₀ hV Ω r φ hBg q S u hu
  have hκ := NegativeCut.background_coefficient hn hΛ ha.2 hV.1 hBg
  subst κ
  have hOne := NegativeCut.exterior_constant ha.2 hV.1 hBg
  have haD : a ∈ Ico (-UD) 0 :=
    ⟨(neg_le_neg ((min_le_right _ _).trans (min_le_left _ _))).trans ha.1,ha.2⟩
  have hCurve := Rii283.hasCurveCData_mono hAB (hCurves a haD V₀ hV.1 Ω r φ hBg.1).2
  have hBgB := NegativeCut.enlarge_exterior hCEB hBg
  obtain ⟨hPaper,hCenter⟩ := NonColl.nonCollapsingDataDefinition_smoothPaperBackground
    hn hΛ ha.2 hV.1 hBg.1
  have ha₆ : a ∈ Ico (-(min U U₆)) 0 :=
    ⟨by simpa only [min_eq_left (show U ≤ U₆ from
      (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))] using ha.1, ha.2⟩
  have hw := hCd.2 U W hU hW'.1 a ha₆ V₀ (by simpa using hV) Ω r φ hBg.1.1
    hPaper hCenter hCurve hBgB.2.2.2.2.2.2.2.2
  have hu' : u ∈ Ico a 0 := ⟨hu.1.le,hu.2⟩
  have hCone := hw.2 u hu'
  obtain ⟨_,_,δ₆,hδ₆,hδLe,hCover⟩ := hCone
  have huM : |u| ≤ UM := by
    rw [abs_of_neg hu.2]
    exact (neg_le.mp (ha.1.trans hu.1.le)).trans
      ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  obtain ⟨δM,hδM,hM⟩ := hMember u V₀ huM hu.2 hV.1 (hV.2.trans hW'.2.1)
  have hSol := CovRootA.covRestrictDerived_sol_of_inputs hn hu' hV.1 hBg.1
  have hExt := B0Univ.b0Extpos_restrict hV.1 hBg.1 hBg.2.2.1 hu'
  refine ⟨min δM δ₆,⟨lt_min hδM hδ₆,(min_le_right _ _).trans hδLe⟩,?_⟩
  intro ε hε t L T cut datum DB
  obtain ⟨K,J,XL,hut,ht,hJ,hInner,hK,dev,hMax,hTr,hScale⟩ :=
    hM Ω r φ hSol hExt ε ⟨hε.1,hε.2.trans_le (min_le_left _ _)⟩
  have hc := hCover ε ⟨hε.1,hε.2.trans_le (min_le_right _ _)⟩ K J XL hK hJ hInner dev hMax hTr
  rcases hc with ⟨_,_,hT,hSharp,_,hWidth,hDomain,_,_,_,hError⟩
  have hCorner : (u,T V₀) ∈ outgoingChartDomain (Icc u t) (Icc 0 (T V₀)) (K ∘ cut) dev.domain := by
    rw [hDomain]
    exact ⟨⟨le_rfl,hut.le⟩,⟨by linarith only [hWidth,hSharp],le_rfl⟩⟩
  have hOld : (u,K (cut (T V₀))) ∈ dev.domain := hCorner.2
  rw [show cut (T V₀) = V₀ from hT.leftInvOn ⟨hV.1.le,le_rfl⟩] at hOld
  have hFull : dev.domain = kM u t (K V₀) := Subset.antisymm dev.sub
    (fun p hp => dev.past.2 _ hOld p hp ⟨hp.1,hp.2.2.2⟩)
  have hAdmiss : ε ∈ Ioc 0 (min 1 (eps1 u)) :=
    ⟨hε.1,(hε.2.le.trans (min_le_right _ _)).trans hδLe⟩
  obtain ⟨hS,hDouble,hZero,hInv⟩ := NegativeCut.cut_chart
    ((neg_lt_neg hUlt).trans_le ha.1) hV.1 hu hBg hAdmiss
  obtain ⟨hcut,himage⟩ := hInv S ⟨hS.le,le_rfl⟩
  change T (cut S) = S at himage
  have hcutOpen : cut S ∈ Ioo 0 V₀ := by
    constructor
    · refine lt_of_le_of_ne hcut.1 ?_
      intro he
      rw [← he] at himage
      have hz : T 0 = 0 := by simp [T,bnTildeV]
      linarith only [hz,himage,hS]
    · refine lt_of_le_of_ne hcut.2 ?_
      intro he
      rw [he] at himage
      linarith only [himage,hDouble,hS]
  obtain ⟨hStart,hEnd,hRet,hCentre,hSlope⟩ := NegativeCut.retained_cut
    hn hΛ hu.1.le hut ht hcutOpen hBg hK hJ dev hFull (fun V hv => (hTr V hv).1)
  refine ⟨K,J,XL,dev,hMax,hFull,hK,hJ,hInner,hTr,hScale,hcutOpen,himage,hut,hStart,hEnd,hRet,hCentre,hSlope,?_,(fun w hw => (hError (u,w) ⟨⟨le_rfl,hut.le⟩,hw⟩).1),?_⟩
  · have H := (hError (u,0) ⟨⟨le_rfl,hut.le⟩,⟨le_rfl,hSharp.le⟩⟩).1
    change |dev.radius (u,K (cut 0)) - r (u,0)| ≤ _ at H
    rwa [show cut 0 = 0 from hZero] at H
  · intro hAC w hw'
    have he : B = CE := by simp only [B,max_eq_right hAC,max_eq_right hOne]
    apply (hError (u,w) ⟨⟨le_rfl,hut.le⟩,?_⟩).1
    simpa only [he] using hw'

end CriticalCollapse.Cond
