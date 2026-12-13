module

public import CriticalCollapse.Proofs.Skel.P_exterior_region_epsilon_proposition
public import CriticalCollapse.Proofs.CondP_exterior_region_epsilon_proposition.NativeRealization
public import CriticalCollapse.Proofs.CondP_exterior_region_epsilon_proposition.NativeBackground
public import CriticalCollapse.Proofs.CondP_exterior_region_epsilon_proposition.NativeC3
public import CriticalCollapse.Proofs.CondP_exterior_region_epsilon_proposition.NativeBondiDifferences
public import CriticalCollapse.Proofs.CondP_exterior_region_epsilon_proposition.NativeEnergy
public import CriticalCollapse.Proofs.CondP_exterior_region_epsilon_proposition.NativeIncoming
public import CriticalCollapse.Proofs.CondP_exterior_region_epsilon_proposition.FrozenSharpEdge
public import CriticalCollapse.Proofs.CondP_exterior_region_epsilon_proposition.FrozenComparisonSizes
public import CriticalCollapse.Proofs.CondP_exterior_region_epsilon_proposition.NativeComparison
public import CriticalCollapse.Proofs.CondP_exterior_region_epsilon_proposition.NativeWeights
public import CriticalCollapse.Proofs.CondP_exterior_region_epsilon_proposition.IncomingAssembly
public import CriticalCollapse.Proofs.CondP_exterior_region_epsilon_proposition.CorrectedRectangle
public import CriticalCollapse.Proofs.BdSmall2.BdSmall
import CriticalCollapse.Proofs.FrontierCut.PaperEstimates

@[expose] public section

namespace CriticalCollapse.Cond

open Set B0 B0x287 BnChainA DoubleNull Elem Geom LocRi191 NCData P66ExtA Remainder
open scoped ContDiff

/-- The audited common width is chosen with the original exterior coefficient.
The absolute estimates may use a larger coefficient. -/
theorem P_exterior_region_epsilon_proposition_native_of_skel
    (hBoot : Skel.P_exterior_region_epsilon_proposition_difference_bootstrap_ext)
    (hC1 : Skel.P_exterior_region_epsilon_proposition_c1_differences_exterior) :
    Skel.P_exterior_region_epsilon_proposition := by
  intro n hn Λ hΛ c q α κ η hη CE hCE κ₁
  have hc : 0 < c := b0Par_c_pos n hn
  have hq : 0 ≤ q := sq_nonneg _
  have hlo : 7/8 ≤ q := (b0Par_c_sq_mem n hn).1.1
  have hGap : 0 < 2-α := (b0Par_two_sub_alpha n hn).2.1
  have hηn : η ≤ 1/(4*(n:ℝ)) := hη.2.trans (min_le_left _ _)
  have hηg : η ≤ (2-α)/4 := hη.2.trans (min_le_right _ _)
  have hη4 : η ≤ 1/4 := hηn.trans (by
    have hn' : (4:ℝ) ≤ n := by exact_mod_cast hn
    exact div_le_div_of_nonneg_left zero_le_one (by norm_num) (by linarith))
  have hκ : 0 < κ := by
    have hn' : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    have hΛ' := abs_pos.mpr hΛ.ne
    dsimp [κ,kappaLN]; positivity
  have hCEpos := zero_lt_one.trans_le hCE
  obtain ⟨UF,VF,CW,KB,hUF,hVF,hCW,hKB,finite⟩ :=
    exteriorFinite_attained n hn hΛ hη.1 hηn hCEpos
  obtain ⟨B,hB,UE,hUE,VE,hVE,edge⟩ :=
    exteriorFrozen_sharpZeroEdge_on_development n hn hΛ hCEpos hη.1 (by linarith)
  obtain ⟨UR,VR,eR,Cω,Cη,hUR,hVR,heR,hCω,hCη,ray⟩ :=
    exteriorFrozen_fullRangeLapse hn hΛ hCEpos hB.le ⟨hη.1,hηg⟩
  obtain ⟨UD,hUD,dom⟩ := RiiOwnerA.riiBc_domain n hn Λ hΛ
  obtain ⟨UG,hUG,geo⟩ := exteriorCorrectedSeam_in_fullCone n hn hc hΛ
  obtain ⟨UB,hUB,before⟩ := exteriorPerturbedSeam_below_background (by omega : 1 ≤ n) hc hΛ
  obtain ⟨US,hUS,small⟩ := finite_power_threshold (fun _ : Unit => CE)
    (fun _ => 2-α) (fun _ => (1/2:ℝ)) (fun _ => hGap) (by norm_num)
  obtain ⟨UA,hUA,above⟩ := finite_power_threshold (fun _ : Unit => b0K n Λ)
    (fun _ => q+1) (fun _ => (1/2:ℝ)) (fun _ => by positivity) (by norm_num)
  let A := max CW (max CE (4/κ))
  let CS := max 4 (max A (|Λ| *A*(3/8)))
  have hA : 0 < A := hCW.trans_le (le_max_left _ _)
  have hCS1 : 1 ≤ CS := (by norm_num : (1:ℝ) ≤ 4).trans (le_max_left _ _)
  have hCS : 0 < CS := zero_lt_one.trans_le hCS1
  obtain ⟨UM,hUM,smallR⟩ := exteriorComparison_smallRadius hA hq
  obtain ⟨UC,CB,CC,hUC,hCB,hCC,compare⟩ := exteriorNative_compare hBoot hC1
    n hn Λ hΛ η CE CS B Cω Cη ⟨hη.1,hηg⟩ hCE hCS1 hB hCω hCη
  obtain ⟨CD,hCD,diff⟩ := exteriorNative_estimates (q := q) (α := α) (η := η)
    hΛ.le hCS hCB.le hCC hq (by linarith) ⟨hη.1.le,by linarith⟩ (by linarith) (by linarith)
  obtain ⟨ep,hep,_,decay⟩ := BdSmall2.bdSmall_existsCutoff hη.1 (le_refl (1:ℝ))
  let Jc := 128*(max CE (max (4/κ) 1))^2
  have hJc : 0 < Jc := by dsimp [Jc]; positivity
  let U := min (1/2) (min UF (min UE (min UR (min UD (min UG (min UB (min US (min UA (min UM UC)))))))))
  let VS := min (min 1 Jc⁻¹) (min VF (min VE VR))
  let C := max (max CW KB) (max CC CD)
  have hC : 0 < C := hCW.trans_le ((le_max_left _ _).trans (le_max_left _ _))
  have hU : 0 < U := by
    simpa only [U,lt_min_iff] using
      And.intro (by norm_num : (0:ℝ) < 1/2) ⟨hUF,hUE,hUR,hUD,hUG,hUB,hUS.1,hUA.1,hUM.1,hUC.1⟩
  have hVS : 0 < VS := lt_min (lt_min one_pos (inv_pos.mpr hJc)) (lt_min hVF (lt_min hVE hVR))
  have hUH : U ≤ 1/2 := min_le_left _ _
  refine ⟨U,hU,hUH.trans (by norm_num),VS,hVS,by simp [VS,min_le_iff],C,hC,?_⟩
  intro a ha V₀ hV Ωb rb φb DB hDB hPaper hCenter hCurve hRaw
  let E := regionExt a V₀
  have cone {Z : ℝ} (hZ : U ≤ Z) : a ∈ Ico (-Z) 0 := ⟨(neg_le_neg hZ).trans ha.1,ha.2⟩
  have width {Z : ℝ} (hZ : VS ≤ Z) : V₀ ∈ Ioc 0 Z := ⟨hV.1,hV.2.trans hZ⟩
  have ab {Z : ℝ} (hZ : U ≤ Z) {u : ℝ} (hu : u ∈ Ico a 0) : |u| ≤ Z := by
    rw [abs_of_neg hu.2]
    exact (neg_le_neg hu.1).trans (neg_le.mp (cone hZ).1)
  have ha1 : -1 ≤ a := by linarith only [ha.1,hUH]
  have hd := dom c (b0c_sq_eq n hn) a (cone (by simp [U,min_le_iff]))
  have hAbove := FrontierCut.curveAboveCentre hΛ ha.2
    ((above _ ⟨abs_nonneg a,ab (by simp [U,min_le_iff]) ⟨le_rfl,ha.2⟩⟩ ()).trans_lt (by norm_num))
  have hSmall (p : ℝ × ℝ) (hp : p ∈ E) : CE * |p.1|^(2-α) ≤ 1/2 :=
    small _ ⟨abs_nonneg _,ab (by simp [U,min_le_iff]) ⟨hp.1,hp.2.1⟩⟩ ()
  have bg := exteriorNative_background hn hΛ ha.2 hV.1 hd hAbove hDB hPaper hCenter hCurve hSmall hRaw
  have ⟨liftΩ,liftR,liftφ⟩ := exteriorNative_lift_eq hn Ωb rb φb
  obtain ⟨eF,heF,runFinite⟩ := finite a (cone (by simp [U,min_le_iff])) V₀
    (width (by simp [VS,min_le_iff])) _ _ _ Ωb rb φb bg
  obtain ⟨eE,heE,runEdge⟩ := edge a (cone (by simp [U,min_le_iff])) V₀
    (width (by simp [VS,min_le_iff])) _ _ _ Ωb rb φb bg
  rw [liftΩ,liftR,liftφ] at runFinite runEdge
  have runRay := ray a (cone (by simp [U,min_le_iff])) V₀
    (width (by simp [VS,min_le_iff])) _ _ _ Ωb rb φb bg
  dsimp only at runRay
  rw [liftR,liftφ] at runRay
  obtain ⟨eG,heG,runGeo⟩ := geo a (cone (by simp [U,min_le_iff]))
  have hAxis := exteriorFinite_center hn hΛ ha.2 hV.1 hDB hCenter
  obtain ⟨hDP,_,_,_,_,_,allSlope⟩ := exteriorBackground_fullLift hn hΛ ha.2 hV.1 bg hd
  rw [hDP,liftR] at allSlope
  have bpos : ∀ p ∈ DB, 0 < partialV DB rb p := allSlope
  have hSub : E ⊆ DB := fun _ h => ⟨h.1,h.2.1,(b0Vchart_neg h.2.1).le.trans h.2.2.1,h.2.2.2⟩
  have hUExt := CovRootA.uniqueDiffOn_regionExt (uIn := a) hV.1
  have hE := Model2.isDoubleNullSolution_mono hDB hSub hUExt
  have subV (p : ℝ × ℝ) (hp : p ∈ E) : partialV E rb p = partialV DB rb p :=
    Model2.partialV_subset hSub hUExt hp (hDB.2.2.2.1.differentiableOn (by decide) _ (hSub hp))
  have hExtSlope (p : ℝ × ℝ) (hp : p ∈ E) : κ/4*|p.1|^(q+2) ≤ partialV E rb p := by
    let y := κ/2*|p.1|^(q+2)
    have hy : 0 < y := mul_pos (half_pos hκ) (Real.rpow_pos_of_pos (abs_pos.mpr hp.2.1.ne) _)
    have h := (hRaw p hp).2.2.2.2.2.2.2.2.1
    change |partialV E rb p-y| ≤ CE*(|y| *|p.1|^(2-α)) at h
    rw [abs_of_pos hy,mul_left_comm] at h
    have hs := mul_le_mul_of_nonneg_left (hSmall p hp) hy.le
    dsimp [y] at h hs
    linarith only [(abs_le.mp h).1,hs]
  have sR (p : ℝ × ℝ) (hp : p.1 ∈ Ico a 0) : A*|p.1|^(q+1) ≤ 1/4 :=
    smallR _ ⟨abs_pos.mpr hp.2.ne,ab (by simp [U,min_le_iff]) hp⟩
  have hSizeE (p : ℝ × ℝ) (hp : p ∈ E) : exteriorComparisonSizeRows q CS E Ωb rb φb p := by
    apply exteriorComparison_backgroundSize hV.1 hCEpos (le_max_of_le_right (le_max_left _ _)) bg
      (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) hE hp (sR p ⟨hp.1,hp.2.1⟩)
    have hLo : A⁻¹ ≤ κ/4 := by
      simpa only [inv_div] using inv_anti₀ (div_pos (by norm_num : (0:ℝ)<4) hκ)
        (show 4/κ ≤ A from le_max_of_le_right (le_max_right _ _))
    exact (mul_le_mul_of_nonneg_right hLo (by positivity)).trans (hExtSlope p hp)
  have hSizeB (p : ℝ × ℝ) (hp : p ∈ E) : exteriorComparisonSizeRows q CS DB Ωb rb φb p :=
    exteriorComparison_sizeRows_on_ambient hDB hSub hUExt hp (hSizeE p hp)
  intro Y hY
  let Ymax := min (κ₁*V₀/2) V₀
  have hκ₁ : κ₁ ≤ 1 := by
    have hpow := Real.rpow_le_one_of_one_le_of_nonpos (by norm_num : (1:ℝ) ≤ 4)
      (by linarith : -(q+2) ≤ 0)
    exact (mul_le_mul_of_nonneg_right (min_le_left 1 (κ/(2*CE))) (by positivity)).trans
      (by simpa only [one_mul] using hpow)
  have hYV : Y < V₀ := by
    have hy := hY.2.trans (min_le_left _ _)
    linarith only [hy,mul_le_of_le_one_left hV.1.le hκ₁,hV.1]
  have heps : 0 < eps1 a := by
    apply one_div_pos.mpr (Real.logb_pos (by norm_num) ?_)
    rw [lt_div_iff₀ (abs_pos.mpr ha.2.ne),one_mul,abs_of_neg ha.2]
    linarith only [ha.1,hUH]
  have hNeg : coordV n (vCurve c Λ a) < 0 :=
    b0Vchart_neg (Riixi300.xi_vCurve_neg_of_neg hc.ne' hΛ ha.2)
  let Pbg := regionIIV n c Λ a ∪ E
  have hBackground := bg.2.2.2.1
  have hBpos : ∀ p ∈ Pbg, 0 < partialV Pbg rb p := fun p hp =>
    (bg.2.2.2.2.2.2.1 p hp).2
  obtain ⟨eI,heI,CI,hCI,incoming⟩ :=
    exteriorIncoming_from_frozenComparisons (α := α) (loss := 2*η)
      (by omega : 1 ≤ n) ha.2 ha1 hNeg hY.1 hYV hC (by linarith) (by linarith)
      hBackground hBpos
  let e := min (min 1 (eps1 a)) (min eF (min eE (min eR (min eG (min (1/2) (min ep eI))))))
  have he : 0 < e :=
    lt_min (lt_min one_pos heps) (lt_min heF (lt_min heE (lt_min heR
      (lt_min heG (lt_min (by norm_num) (lt_min hep heI))))))
  refine ⟨e,he,min_le_left _ _,CI,hCI,?_⟩
  intro ε hε t T a₀ K J XL hK hJ hPrefix d hMax hData W H Q QSharp Ω r φ
  have cut {z : ℝ} (hz : e ≤ z) : ε ∈ Ioo 0 z := ⟨hε.1,hε.2.trans_le hz⟩
  have he1 := cut (z := 1) (by simp [e,min_le_iff])
  have heHalf := cut (z := 1/2) (by simp [e,min_le_iff])
  have hDecay : |t|^η ≤ ε := by
    simpa only [t,one_mul] using decay ε hε.1 ((cut (z := ep) (by simp [e,min_le_iff])).2.le)
  let S := Rrx294.epsilonVSeam n c Λ ε
  let F := Rrx294.tildeV ε q |t| (fun v => Ωb (t,v)/partialV DB rb (t,v))
  have hSeam : S = coordV n (vCurve ((1-ε)*c) Λ t) := by
    simp only [S,Rrx294.epsilonVSeam,Rrx294.epsilonSeam,Eps290.vCurveEps_eq_vCurve]
    rfl
  have ⟨ht,hs,_⟩ := runGeo ε (cut (by simp [e,min_le_iff]))
  change t ∈ Ioo a 0 at ht
  change coordV n (vCurve ((1-ε)*c) Λ t) ∈ Ioo (b0VGamma n t) 0 at hs
  rw [← hSeam] at hs
  have htI : t ∈ Ico a 0 := ⟨ht.1.le,ht.2⟩
  have hSC : S ≤ b0VC n Λ t := by
    rw [hSeam,(B0ChainA.hyp51_frozen_chart hn Λ a).2]
    exact (before t ⟨(cone (Z := UB) (by simp [U,min_le_iff])).1.trans ht.1.le,ht.2⟩ ε heHalf).le
  obtain ⟨Kf,Jf,_,_,XLf,df,_,hJf,hPrf,hKf,hDf,_,_,_,_,_,_,hKS,_,hFS,hFW,hChart,hKcut,
    _,hDomf,_,_,_,_,_,_,_,_,_,Of,rf,ff,eOf,erf,eff,_,_,hWeighted,hBondi⟩ :=
    runFinite ε (cut (by simp [e,min_le_iff]))
  have hTF : EqOn T F (Icc 0 V₀) := by
    intro v hv
    unfold T F bnTildeV bnTildeJacobian Rrx294.tildeV
    apply intervalIntegral.integral_congr
    intro z hz
    change (2*|t|^q/(Ωb (t,z)/partialV E rb (t,z)))^(ε*(2-ε)) =
      (2*|t|^q/(Ωb (t,z)/partialV DB rb (t,z)))^(ε*(2-ε))
    rw [subV (t,z) ⟨ht.1.le,ht.2,uIcc_subset_Icc ⟨le_rfl,hV.1.le⟩ hv hz⟩]
  have hWf : W = F V₀ := hTF ⟨hV.1.le,le_rfl⟩
  have hWpos : 0 < W := hWf.symm ▸ hFW
  have hBsl (v : ℝ) (hv : v ∈ Icc 0 V₀) : 0 < partialV DB rb (t,v) :=
    bpos _ (hSub ⟨ht.1.le,ht.2,hv⟩)
  obtain ⟨hT,hDomain,hK0,eΩ,er,eφ⟩ := exteriorNative_realization hΛ ht.1 ht.2 hV.1 hs.1 hs.2 hSC
    hKf hK hPrf hPrefix hChart intervalIntegral.integral_same hTF df d hDomf hMax
    (fun v hv => ⟨(hDf v hv).1.trans (hData v hv).1.symm,
      (hDf v hv).2.2.trans (hData v hv).2.1.symm⟩)
    (hDB.2.2.2.1.differentiableOn (by decide)) (hBsl _ ⟨hV.1.le,le_rfl⟩)
    (fun v hv => (hDf v ⟨(b0Vchart_neg ht.2).le.trans hv.1,hv.2⟩).1)
  obtain ⟨hImg,hSol,hPos,hTerm⟩ := exteriorNative_pullback hΛ ht.1 rfl ht.2 hV.1 hK hK0
    (fun v _ => (hJ v).1) hDB hBsl d hDomain
    (fun v hv => hData v ⟨(b0Vchart_neg ht.2).le.trans hv.1,hv.2⟩) hT
  have hQDiff : UniqueDiffOn ℝ Q := hSol.2.1
  have hWraw : W = Rrx294.tildeV ε (b0c n^2) |uEps ε|
      (fun z => Ωb (uEps ε,z)/partialV (b0P n a V₀) rb (uEps ε,z)) V₀ := hWf
  rw [← hWraw] at eOf erf eff hWeighted hBondi
  have eqO : EqOn Ω Of Q := eΩ.trans eOf.symm
  have eqR : EqOn r rf Q := er.trans erf.symm
  have eqφ : EqOn φ ff Q := eφ.trans eff.symm
  have hWeighted' (p : ℝ × ℝ) (hp : p ∈ Q) : ExteriorNativeWeightedRows q CW Q Ω r φ p :=
    exteriorNative_weighted_congr eqO eqR eqφ hp (hWeighted p hp)
  have hSizeT (p : ℝ × ℝ) (hp : p ∈ Q) : exteriorComparisonSizeRows q CS Q Ω r φ p :=
    exteriorNative_comparisonSize hCW (le_max_left _ _) hSol hp (hp.1.2.trans_lt ht.2)
      (sR p ⟨hp.1.1,hp.1.2.trans_lt ht.2⟩) (hWeighted' p hp)
  -- Apply the all-time seam estimate on the same attained development.
  let Pt := kR a t (F S) (F V₀)
  let Hf := Kf ∘ Function.invFunOn F (Icc S V₀)
  let Ot := outgoingChartLapse (Icc (F S) (F V₀)) Hf df.lapse
  let rt := outgoingChartField Hf df.radius
  let ft := outgoingChartField Hf df.scalar
  have hPt : IsDoubleNullSolution 3 Λ Pt Ot rt ft :=
    exteriorNative_twoSidedSolution ht.1 (hs.2.le.trans hV.1.le) hChart hKcut
      (hFS.trans hFW) hKS.le df hDomf
  have hQP : Q ⊆ Pt := fun _ hp => ⟨hp.1,hFS.le.trans hp.2.1,hWf ▸ hp.2.2⟩
  have hEd := runEdge ε (cut (by simp [e,min_le_iff])) Kf Jf XLf df hPrf hJf hKf
    (fun v hv => ⟨(hDf v hv).1,(hDf v hv).2.2⟩) hDomf hChart
    (hPt.2.2.2.1.differentiableOn (by decide)) (hPt.2.2.2.2.1.differentiableOn (by decide))
  have line (u : ℝ) (hu : u ∈ Icc a t) : (u,0) ∈ Q := ⟨hu,le_rfl,hWpos.le⟩
  have edgeQ := exteriorNative_restrictZeroEdge hQP hQDiff
    (hPt.2.2.2.1.differentiableOn (by decide)) (hPt.2.2.2.2.1.differentiableOn (by decide))
    er eφ line hEd
  have hT0 : T 0 = 0 := intervalIntegral.integral_same
  have term0 := hTerm 0 ⟨le_rfl,hV.1.le⟩
  change r (t,T 0) = rb (t,0) ∧ φ (t,T 0) = (1-ε)*φb (t,0) ∧
    Ω (t,T 0) = |t|^(-ε*q*(2-ε))*Ωb (t,0) at term0
  rw [hT0] at term0
  have lapseQ := runRay ε (cut (by simp [e,min_le_iff])) Q Ω r φ hSol line term0.1
    (by simpa only [neg_mul] using term0.2.2) edgeQ
  -- Use the audited background coefficient for the chart, independently of CS.
  have terminalE (v : ℝ) (hv : v ∈ Icc 0 V₀) : (t,v) ∈ E := ⟨ht.1.le,ht.2,hv⟩
  have hChartData (v : ℝ) (hv : v ∈ Icc 0 V₀) := by
    have hp := terminalE v hv
    obtain ⟨_,_,_,_,_,_,_,_,_,rv,_,_,ol,oh,_,lv,_⟩ := hRaw _ hp
    exact exteriorNative_chartRows hSub hUExt hDB hp ol oh (hExtSlope _ hp) rv lv
  have hVJ : V₀ ∈ Ioc 0 (min 1 Jc⁻¹) := width (min_le_left _ _)
  obtain ⟨hMaxW,points,rows⟩ := compare (cone (by simp [U,min_le_iff])) hVJ hDB hCenter
    hSizeE he1 ht.1 hs hDecay bpos hChartData hTF hSol hSizeT hTerm edgeQ lapseQ
  have hY2 : 2*Y ≤ W := (mul_le_mul_of_nonneg_left hY.2 (by norm_num)).trans hMaxW
  have hYW : Y ≤ W := by linarith only [hY.1,hY2]
  have hQE : QSharp ⊆ E := fun _ hp => ⟨hp.1.1,hp.1.2.trans_lt ht.2,hp.2.1,hp.2.2.trans hYV.le⟩
  have hQY : QSharp ⊆ Q := fun _ hp => ⟨hp.1,hp.2.1,hp.2.2.trans hYW⟩
  have toCompare : QSharp ⊆ exteriorRectangle a t Ymax :=
    fun _ hp => ⟨hp.1,hp.2.1,hp.2.2.trans hY.2⟩
  have point p (hp : p ∈ QSharp) := points p (toCompare hp)
  have crows loss (hloss : loss = η ∨ loss = 2*η) p (hp : p ∈ QSharp) :=
    rows loss hloss p (toCompare hp)
  obtain ⟨energy,differences⟩ := diff ht.1 ht.2 ha1
    ⟨hY.1,hYV.le.trans ((width (Z := 1) (by simp [VS,min_le_iff])).2)⟩
    ⟨hε.1.le,he1.2.le⟩ hDecay (hQE.trans hSub) hQY hDB hSol bpos
    (fun p hp => (hPos p hp).2) (fun p hp => hSizeB p (hQE hp))
    (fun p hp => hSizeT p (hQY hp)) (crows η (Or.inl rfl)) point
  have hCW_C : CW ≤ C := (le_max_left _ _).trans (le_max_left _ _)
  have hKB_C : KB ≤ C := (le_max_right _ _).trans (le_max_left _ _)
  have hCC_C : CC ≤ C := (le_max_left _ _).trans (le_max_right _ _)
  have hCD_C : CD ≤ C := (le_max_right _ _).trans (le_max_right _ _)
  have hPsub : Pbg ⊆ DB := by
    intro p hp
    rcases hp with hp|hp
    · change p ∈ b0P n a V₀
      rw [← hDP]
      exact Or.inl (Set.image_mono subset_union_right hp)
    · exact hSub hp
  have hPE : E ⊆ Pbg := subset_union_right
  have hYP : QSharp ⊆ Pbg := hQE.trans hPE
  have hrQ := hSol.2.2.2.1
  have hφQ := hSol.2.2.2.2.1
  have rpos (p : ℝ × ℝ) (hp : p ∈ Q) := (hPos p hp).2
  have hPdiff : UniqueDiffOn ℝ Pbg := hBackground.2.1
  have hInRows p (hp : p ∈ QSharp) := by
    obtain ⟨_,_,_,_,_,_,f₁,f₂,_,_⟩ := differences p hp
    exact exteriorNative_incomingRows hε.1.le hCC_C hCD_C hPsub hPdiff (hYP hp) hp.2.1
      hDB bpos (crows (2*η) (Or.inr rfl) p hp) f₁ f₂
  obtain ⟨partners,close⟩ := incoming ε (cut (by simp [e,min_le_iff])) t htI Q r φ hQY
    (hrQ.differentiableOn (by decide)) (hφQ.differentiableOn (by decide)) term0.1 term0.2.1 hInRows
  obtain ⟨hH0,hHW,hH⟩ := exteriorNative_composePositiveChart
    (b0Vchart_neg ht.2).le hV.1 hK hT hT0 rfl
  have hIncoming := exteriorNative_incomingComparison ht.1 ha.2 hY.1 hYW hV.1 hH
    (hH0.symm ▸ hK0.le) hHW d hDomain rfl rfl hSol rpos hPsub hPdiff hDB bpos
    (hAxis.2 a ⟨le_rfl,ha.2⟩).1 partners close
  dsimp only at hIncoming
  rw [hH0] at hIncoming
  have weightedOut p (hp : p ∈ Q) := exteriorNative_weightedBounds hCW hCW_C (hWeighted' p hp)
  have bondiOut := exteriorNative_bondiSizes ht.2 hWpos hKB hKB_C hSol rpos eqO eqR eqφ hBondi
  have energyOut p (hp : p ∈ QSharp) :=
    exteriorNative_energyMono (q := q) (α := α) (η := η) (Q := Q) (DB := DB) (t := t)
      hε.1.le hCD_C (energy p hp)
  have firstOut p (hp : p ∈ QSharp) :=
    ExteriorNativeFirstRows.mono hε.1.le hp.2.1 hCC_C (crows (2*η) (Or.inr rfl) p hp)
  have bondiDiffOut := exteriorNative_bondiDifferences ht.2 hWpos hV.1 hCD_C hε.1.le hQY
    (hQE.trans hSub) hSol hDB rpos bpos differences
  exact ⟨ht.1,ht.2,hT,hY.1,hYV,hY2,hImg,fun p hp => ⟨hSub (hQE hp),hQY hp⟩,
    hSol,hTerm,weightedOut,bondiOut,energyOut,firstOut,bondiDiffOut,hIncoming⟩

end CriticalCollapse.Cond
