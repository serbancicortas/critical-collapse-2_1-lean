module

public import CriticalCollapse.Proofs.Skel.P_region_ii_epsilon_part_1_proposition_existence_and_c3_uV_eps
public import CriticalCollapse.Proofs.Skel.P_region_i_epsilon_proposition
public import CriticalCollapse.Proofs.Skel.RIIE1_E
public import CriticalCollapse.Proofs.Skel.RR_F1_CH
import CriticalCollapse.Proofs.FrontierSIDES.Source
import CriticalCollapse.Proofs.FrontierW70.Main
import CriticalCollapse.Proofs.FrontierN02290.Main
import CriticalCollapse.Proofs.CondP_region_ii_epsilon_part_1_proposition_existence_and_c3_uV_eps.Background
import CriticalCollapse.Proofs.RrChainB.Chart
import CriticalCollapse.Proofs.RrChainB.FirstStripConstructedContract
public import CriticalCollapse.Proofs.CondP_region_ii_epsilon_part_1_proposition_existence_and_c3_uV_eps.Assembly

@[expose] public section

namespace CriticalCollapse.Cond
open Set Filter MeasureTheory Geom NCData Elem EpsChainB Gcc258 LocRi191 B0 B0x287 RrChainC
  RrChainD DoubleNull GammaCe Prio12 Rrx294 Ri211 RrChainB GarfEight
open scoped Topology

set_option autoImplicit false

set_option linter.unusedVariables false in
/-- Conditional first-strip existence and corrected-chart estimates.
RIIE1-E supplies the one-sided traces and the signed jumps at strict crossings.
The outgoing chain rule gives the first-order identity on the full strip. -/
theorem P_region_ii_epsilon_part_1_proposition_existence_and_c3_uV_eps_of_skel
    (h_P_region_i_epsilon_proposition : Skel.P_region_i_epsilon_proposition)
    (h_RIIE1_E : Skel.RIIE1_E)
    (h_RR_F1_CH : Skel.RR_F1_CH) :
    Skel.P_region_ii_epsilon_part_1_proposition_existence_and_c3_uV_eps := by
  intro n hn Λ hΛ
  obtain ⟨C₂₃,hC₂₃,Cγ,hCγ,Cd,hCd,Cr,hCr,Cu,hCu,lo,hlo,hi,hhi,C,hC,B,hB,J₀,hJ₀,
    ηE,hηE,HE⟩ := h_RIIE1_E n hn Λ hΛ
  -- The development and its estimates contain no occurrence of η.
  obtain ⟨C_B,hCB,UE,hUE,eE,heE,heEmax,HE⟩ := HE ηE ⟨hηE,le_rfl⟩
  -- Use the same common range as RIIE1-E and RR-64-B2.
  let hB1 := rr64B1_constructedSourceContract hn hΛ 0 le_rfl
  let ηSides : ℝ := (6 * (n : ℝ) - 1) / (320 * (n : ℝ)^2)
  have hnR : (4 : ℝ) ≤ n := by exact_mod_cast hn
  have hηSides : ηSides ∈ Ioc (0 : ℝ) ((6 * (n : ℝ) - 1) / (160 * (n : ℝ)^2)) := by
    have hnPos : 0 < (n : ℝ) := by linarith
    have hnum : 0 < 6 * (n : ℝ) - 1 := by linarith
    exact ⟨div_pos hnum (by positivity),
      div_le_div_of_nonneg_left hnum.le (by positivity) (by nlinarith [sq_nonneg (n : ℝ)])⟩
  let hSides := (FrontierSIDES.rr64b2Sides_source hn hΛ).choose_spec.2 ηSides hηSides
  let U₂ := min hB1.choose hSides.choose
  let e₂ := min (min hB1.choose_spec.2.choose hSides.choose_spec.2.choose) (1/3184 : ℝ)
  have hU₂ : 0 < U₂ := lt_min hB1.choose_spec.1 hSides.choose_spec.1
  have he₂ : 0 < e₂ :=
    lt_min (lt_min hB1.choose_spec.2.choose_spec.1 hSides.choose_spec.2.choose_spec.1) (by norm_num)
  have hc := b0Par_c_pos n hn
  have hc' : b0c n < 1 := by nlinarith [(b0Par_c_sq_mem n hn).1.2, sq_nonneg (b0c n-1)]
  obtain ⟨UP,hUP,HP⟩ := firstStrip_positive_of_relativeBounds hc.le hc' hCr hCd
  obtain ⟨UB,hUB,HB⟩ := firstStrip_background_to_RIIE1 n hn Λ hΛ
  obtain ⟨UD,hUD,HD⟩ := RiiOwnerA.riiBc_domain n hn Λ hΛ
  refine ⟨C₂₃,hC₂₃,Cγ,hCγ,Cd,hCd,Cr,hCr,Cu,hCu,lo,hlo,hi,hhi,C,hC,B,hB,J₀,hJ₀,C_B,hCB,
    ηE,hηE,?_⟩
  intro η hη
  let U := min UE (min UP (min UB UD))
  let e := min eE (1/2)
  have he₂max : e₂ ≤ 1 / 3184 := min_le_right _ _
  refine ⟨U,lt_min hUE (lt_min hUP (lt_min hUB hUD)),e,lt_min heE (by norm_num),
    (min_le_left _ _).trans heEmax,U₂,hU₂,e₂,he₂,he₂max,?_⟩
  intro uIn hu
  have cut (W : ℝ) (hW : U ≤ W) : uIn ∈ Ico (-W) 0 :=
    ⟨(neg_le_neg ((min_le_left U U₂).trans hW)).trans hu.1,hu.2⟩
  have huE : uIn ∈ Ico (-min UE U₂) 0 :=
    ⟨(neg_le_neg (min_le_min (min_le_left _ _) le_rfl)).trans hu.1,hu.2⟩
  obtain ⟨C_in,hC_in,HE⟩ := HE uIn huE
  refine ⟨C_in,hC_in,?_⟩
  intro V0 hV0 Cbg hCbg Ωb rb φb hbg eps he c t d a b m β K S I X
  obtain ⟨VB,hVB,ΩB,rB,φB,hBgSol,hBgCenter,hBgAgree⟩ :=
    HB uIn (cut UB ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))) hbg
  have hDom := HD (b0c n) (b0c_sq_eq n hn) uIn
    (cut UD ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))))
  have hd : d ∈ Icc (c/2) c := firstStrip_perturbed_parameter n he.1.le
    (he.2.le.trans ((min_le_left _ _).trans ((min_le_left _ _).trans (min_le_right _ _))))
  have hE := HE VB hVB ΩB rB φB hBgSol hBgCenter eps
    ⟨he.1, he.2.trans_le (min_le_min (min_le_min (min_le_left _ _) le_rfl) le_rfl)⟩
  obtain ⟨hSmooth,hNegative,ηMixed,XL,Ωm,rm,φm,hMixed,dev,hMax,
    hUnique,hID,hCenter,hData,hP₀D,hSD,hSolUnion,hSol,hSolPower,hBounds,hPullback,
    hMetric,hFirst,source,z,hz,hDomain,hDomainEps,hΩEq,hrEq,hφEq,hChart⟩ := hE
  refine ⟨hd,hSmooth,hNegative,ηMixed,XL,Ωm,rm,φm,hMixed,dev,hMax,?_⟩
  intro D Ω r φ F T VC uC Q w θ φC Φ ψ f g R L γ
  have hcut : d^2 < 1 := (pow_le_pow_left₀ ((div_nonneg hc.le (by norm_num : (0 : ℝ) ≤ 2)).trans hd.1) hd.2 2).trans_lt
    (b0Par_c_sq_mem n hn).1.2
  have hm : 0 < m := one_div_pos.mpr (mul_pos (by norm_num) (sub_pos.mpr hcut))
  have hX : X < 0 := vCurveEps_neg c Λ eps t hΛ
    (ne_of_gt (lt_of_lt_of_le (div_pos hc (by norm_num : (0 : ℝ) < 2)) hd.1)) (uEps_neg he.1)
  have hData' (v : ℝ) (hv : (t,v) ∈ I) :
      r (t,v) = rb (toUV n (t,v)) ∧ φ (t,v) = (1-eps)*φb (toUV n (t,v)) := by
    have hp : (t,v) ∈ b0D uIn := ⟨hv.1,hv.2.2.1,hv.2.2.2.trans_lt hX⟩
    exact ⟨(hData v hv).1.trans (hBgAgree _ hp).2.1,
      (hData v hv).2.trans (congrArg ((1-eps)*·) (hBgAgree _ hp).2.2)⟩
  refine ⟨hUnique,hID,hCenter,hData',hP₀D,hSD,hSolUnion,hSol,hSolPower,?_,hBounds,hPullback,
    hMetric,hFirst,?_⟩
  · intro p hp
    exact HP d Λ uIn p (dev.radius p) (partialV dev.domain dev.radius p) hd
      (cut UP ((min_le_right _ _).trans (min_le_left _ _))) hp.1.1
      (hp.1.2.1.trans_lt (uEps_neg he.1)) (hBounds p hp).2.2.2.2.1
      (hBounds p hp).2.2.2.1
  have hCone (v : ℝ) (hv : v ∈ Icc t X) : (t,v) ∈ I := by
    change (t,v) ∈ regionIEps uIn (uEps eps) (b0c n) Λ eps
    rw [← hDomainEps]
    exact source.coneEps v hv
  let identified := firstStrip_sourceWithBackground hbg hDom hΛ source hDomain
    (fun v hv => (hrEq (hCone v hv)).symm.trans (hData' v (hCone v hv)).1)
    (fun v hv => (hφEq (hCone v hv)).symm.trans (hData' v (hCone v hv)).2)
  refine ⟨identified,z,hz,?_⟩
  intro Vend J H₀ H χ Fhat That inv wHat rHat φHat LHat ψHat fHat gHat clean
  let seam := firstStripPowerV c eps t
  let oldH₀ := fun v => eps*(2-eps)*Real.log (2*partialV source.domain source.radius (t,v))
  let oldH := fun W => if seam < W then oldH₀ (outgoingPowerInverse m W)
    else oldH₀ (outgoingPowerInverse m seam)
  let oldχ := renormalizedV oldH Vend
  let oldF := fun q : ℝ × ℝ => (q.1,oldχ q.2)
  let oldT := oldF '' T
  let oldInv := Function.invFunOn oldχ J
  let oldW := fun q : ℝ × ℝ => (q.1,oldInv q.2)
  let oldL := fun q => L (oldW q)*Real.exp (-oldH (oldInv q.2))
  -- Both sources give the same correction on the outgoing chart interval.
  have hAgree := firstStrip_powerAnomalyAgreement identified source hm hX hz (fun _ _ => rfl)
  have hH : EqOn H oldH J := hAgree.1
  have hχ : EqOn χ oldχ J := hAgree.2.1
  have hj : EqOn (derivWithin H J) (derivWithin oldH J) J :=
    fun _ hx => derivWithin_congr hH (hH hx)
  obtain ⟨hOldH,hMap,hOldT,_,hHBound,hFirstHat,_,hHigher⟩ := hChart
  have hSeamEnd : seam ≤ Vend := by
    change -|t|^(1/(2*m)) ≤ -|X|^(1/(2*m))
    apply neg_le_neg
    rw [abs_of_neg hX,abs_of_neg (uEps_neg he.1)]
    exact Real.rpow_le_rpow (neg_nonneg.mpr hX.le) (neg_le_neg source.hab.le) (by positivity)
  have hLogIdentity := firstStrip_logLapseChartIdentity (hz.trans_le hSeamEnd) hOldH hMap hSolPower
  have hF : EqOn Fhat oldF T := fun _ hq => Prod.ext rfl (hχ (hMap hq))
  have hT : That = oldT := hF.image_eq
  have hInv : inv = oldInv := firstStrip_invFunOn_congr hχ
  have hW : wHat = oldW := congrArg (fun i : ℝ → ℝ => fun q : ℝ × ℝ => (q.1,i q.2)) hInv
  have hL : EqOn LHat oldL That := by
    rintro _ ⟨q,hq,rfl⟩
    have hmem : inv (Fhat q).2 ∈ J := Function.invFunOn_apply_mem (hMap hq)
    change L (wHat (Fhat q))*Real.exp (-H (inv (Fhat q).2)) = _
    rw [hH hmem,hInv,hW]
  have hLog (side : Set (ℝ × ℝ)) (hside : side ⊆ That) :
      EqOn (fun x => Real.log (LHat x)) (fun x => Real.log (oldL x)) side :=
    fun _ hx => congrArg Real.log (hL (hside hx))
  have hU {side : Set (ℝ × ℝ)} {f₁ f₂ : ℝ × ℝ → ℝ} (hf : EqOn f₁ f₂ side) :
      EqOn (partialU side f₁) (partialU side f₂) side := fun _ hx => Calc.partialU_congr hf hx
  have hV {side : Set (ℝ × ℝ)} {f₁ f₂ : ℝ × ℝ → ℝ} (hf : EqOn f₁ f₂ side) :
      EqOn (partialV side f₁) (partialV side f₂) side := fun _ hx => Calc.partialV_congr hf hx
  have hdne : d ≠ 0 := ne_of_gt (lt_of_lt_of_le (div_pos hc (by norm_num : (0 : ℝ) < 2)) hd.1)
  have hPowT : T = {q : ℝ × ℝ | uIn ≤ q.1 ∧ q.1 ≤ t ∧ VC q.1 ≤ q.2 ∧ q.2 ≤ VC t} :=
    firstStripPower_eq_realFirstStrip hΛ hdne hcut (uEps_neg he.1)
  have hK : 0 < K := Real.rpow_pos_of_pos (RrChainA.rrP_curveCoefficient_pos hΛ) _
  have hβ : 0 < β := by
    change 0 < 2-d^2*(d^2+1)
    nlinarith [mul_pos (sub_pos.mpr hcut) (show 0 < d^2+2 by positivity)]
  have hMatching (q : ℝ × ℝ) (hq : q ∈ T) :
      (uC q.2,q.2) ∈ T ∧ ∀ x ∈ Icc q.1 (uC q.2), (x,VC x) ∈ T := by
    rw [hPowT] at hq ⊢
    exact firstStrip_matchingGraph (uEps_neg he.1) hK hβ q hq
  refine ⟨hDomain,hDomainEps,fun _ _ => rfl,fun _ _ => rfl,fun _ _ => rfl,hΩEq,hrEq,hφEq,
    hOldH.congr hH, hMap, hT.symm ▸ hOldT,
    rrF1ChDef_normalization H Vend,
    ?_, ?_, ?_⟩
  · intro W hW
    simpa only [hH hW,hj hW] using hHBound W hW
  · intro q hq qc qHat qcHat VHat Uq Uc QHat weight Y low high large
    have hqc : qc ∈ T := (hMatching q hq).1
    have hqHat : qHat ∈ That := mem_image_of_mem _ hq
    have hqcHat : qcHat ∈ That := mem_image_of_mem _ hqc
    have hqJ := hMap hq
    have hqcJ := hMap hqc
    have hBox : QHat =
        {y : ℝ × ℝ | y.1 ∈ Icc q.1 qc.1 ∧ y.2 ∈ Icc (oldχ (VC y.1)) (oldF q).2} := by
      ext y
      change (y.1 ∈ Icc q.1 qc.1 ∧ y.2 ∈ Icc (χ (VC y.1)) (Fhat q).2) ↔
        (y.1 ∈ Icc q.1 qc.1 ∧ y.2 ∈ Icc (oldχ (VC y.1)) (oldF q).2)
      by_cases hy : y.1 ∈ Icc q.1 qc.1
      · have hyJ : VC y.1 ∈ J := hMap ((hMatching q hq).2 y.1 hy)
        simp only [hχ hyJ,hF hq]
      · simp only [hy,false_and]
    have hCurve : (q.1, VC q.1) ∈ T := by
      rw [hPowT] at hq ⊢
      exact ⟨hq.1,hq.2.1,le_rfl,hq.2.2.1.trans hq.2.2.2⟩
    have hLower : χ (VC q.1) = oldχ (VC q.1) := hχ (hMap hCurve)
    have hLogV := hV (hLog That subset_rfl)
    have hLogU := hU (hLog That subset_rfl)
    have hrChange : rHat = R ∘ oldW := congrArg (fun k => R ∘ k) hW
    have hφChange : φHat = (φ ∘ w) ∘ oldW := congrArg (fun k => (φ ∘ w) ∘ k) hW
    have hψChange : ψHat = ψ ∘ oldW := congrArg (fun k => ψ ∘ k) hW
    simp only [qHat,qcHat,VHat,Uq,Uc,weight,Y,low,high,large,clean,fHat,gHat,
      hBox,hLower,hL hqHat,hLogU hqHat,hLogV hqHat,hLogV hqcHat,hH hqJ,hj hqJ,hj hqcJ]
    simp only [hT,hF hq,hF hqc,hrChange,hφChange,hψChange]
    simpa only [and_assoc] using
      And.intro (hFirstHat q hq) (hLogIdentity q hq)
  intro σ left right leftOpen rightOpen logHat logPower scalar g' j' Q' dV
    radius₂ scalar₂ scalarMixed lapseMixed₁ radiusMixed₁ radiusMixed₂ lapseMixed₂
    c23 closedRows openRows
  let oldLog := fun q => Real.log (oldL q)
  let oldQ := fun f q => (Real.exp (-oldH q.2))^2 *
    (partialV T (partialV T f) q - derivWithin oldH J q.2 * partialV T f q)
  let oldDV := fun f q => Real.exp (-oldH q.2) * partialV T f q
  have hExp (q : ℝ × ℝ) (hq : q ∈ T) : g' q = Real.exp (-oldH q.2) :=
    congrArg (fun x => Real.exp (-x)) (hH (hMap hq))
  have hQ (f : ℝ × ℝ → ℝ) (q : ℝ × ℝ) (hq : q ∈ T) : Q' f q = oldQ f q := by
    dsimp only [Q',oldQ]
    rw [hExp q hq,show j' q = derivWithin oldH J q.2 from hj (hMap hq)]
  have hdV (f : ℝ × ℝ → ℝ) (q : ℝ × ℝ) (hq : q ∈ T) : dV f q = oldDV f q := by
    dsimp only [dV,oldDV]
    rw [hExp q hq]
  have hrChange : rHat = R ∘ oldW := congrArg (fun k => R ∘ k) hW
  have hφChange : φHat = (φ ∘ w) ∘ oldW := congrArg (fun k => (φ ∘ w) ∘ k) hW
  -- The corrected sides have identical domains, including their closed edges.
  have hSide (interval : Set ℝ) :
      (Fhat ∘ F) '' (S ∩ Prod.snd ⁻¹' interval) =
        (oldF ∘ F) '' (S ∩ Prod.snd ⁻¹' interval) :=
    Set.EqOn.image_eq (fun _ hp => hF (mem_image_of_mem _ hp.1))
  have hSideSub (interval : Set ℝ) :
      (Fhat ∘ F) '' (S ∩ Prod.snd ⁻¹' interval) ⊆ That := by
    rintro _ ⟨p,hp,rfl⟩
    exact mem_image_of_mem _ (mem_image_of_mem _ hp.1)
  have hLeftSub : left ⊆ That := hSideSub _
  have hRightSub : right ⊆ That := hSideSub _
  have hLeftOpenSub : leftOpen ⊆ That := hSideSub _
  have hRightOpenSub : rightOpen ⊆ That := hSideSub _
  obtain ⟨hRows,hContinuous,hOpenRows,hCancel,hJump,hTrace,hBondi⟩ := hHigher
  have hσ : σ ∈ J := ⟨hz.le,hSeamEnd⟩
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro q hq
    obtain ⟨hAll,hLeft,hRight,hLeftOpen,hRightOpen⟩ := hRows q hq
    refine ⟨?_,?_,?_,?_,?_⟩
    · simpa only [c23,radius₂,scalar₂,scalarMixed,lapseMixed₁,radiusMixed₁,radiusMixed₂,lapseMixed₂,
        hQ _ q hq,hdV _ q hq,hF hq] using hAll
    · intro hp
      have hVV := hV (hV (hLog left hLeftSub))
      simp only [closedRows,logHat,hVV hp]
      simp only [left,hSide,hF hq,hrChange,hφChange]
      exact hLeft (by simpa only [left,hSide,hF hq] using hp)
    · intro hp
      have hVV := hV (hV (hLog right hRightSub))
      simp only [closedRows,logHat,hVV hp]
      simp only [right,hSide,hF hq,hrChange,hφChange]
      exact hRight (by simpa only [right,hSide,hF hq] using hp)
    · intro hp
      have hVVV := hV (hV (hV (hLog leftOpen hLeftOpenSub)))
      simp only [openRows,logHat,hVVV hp]
      simp only [leftOpen,hSide,hF hq,hrChange]
      exact hLeftOpen (by simpa only [leftOpen,hSide,hF hq] using hp)
    · intro hp
      have hVVV := hV (hV (hV (hLog rightOpen hRightOpenSub)))
      simp only [openRows,logHat,hVVV hp]
      simp only [rightOpen,hSide,hF hq,hrChange]
      exact hRightOpen (by simpa only [rightOpen,hSide,hF hq] using hp)
  · intro k hk
    simp only [mem_insert_iff,mem_singleton_iff] at hk
    rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · refine (hContinuous _ ?_).congr (fun q hq => hQ R q hq)
      simp only [mem_insert_iff,mem_singleton_iff]
      exact Or.inl rfl
    · refine (hContinuous _ ?_).congr (fun q hq => 
        congrArg (fun v => Real.sqrt (R q)*v) (hQ scalar q hq))
      simp only [mem_insert_iff,mem_singleton_iff]
      exact Or.inr (Or.inl rfl)
    · refine (hContinuous _ ?_).congr (fun q hq => hQ (partialU T scalar) q hq)
      simp only [mem_insert_iff,mem_singleton_iff]
      exact Or.inr (Or.inr (Or.inl rfl))
    · refine (hContinuous _ ?_).congr (fun q hq => hdV (partialU T logPower) q hq)
      simp only [mem_insert_iff,mem_singleton_iff]
      exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
    · refine (hContinuous _ ?_).congr (fun q hq => hdV (partialU T (partialU T R)) q hq)
      simp only [mem_insert_iff,mem_singleton_iff]
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
    · refine (hContinuous _ ?_).congr (fun q hq => hQ (partialU T R) q hq)
      simp only [mem_insert_iff,mem_singleton_iff]
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
    · refine (hContinuous _ ?_).congr (fun q hq => hQ (partialU T logPower) q hq)
      simp only [mem_insert_iff,mem_singleton_iff]
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (rfl))))))
  · intro side hside q hq hp
    have hSub : side ⊆ That := by
      simp only [mem_insert_iff,mem_singleton_iff] at hside
      rcases hside with rfl|rfl
      · exact hLeftOpenSub
      · exact hRightOpenSub
    have hsideOld : side ∈ ({(oldF ∘ F) '' (S ∩ Prod.snd ⁻¹' Iio t),
        (oldF ∘ F) '' (S ∩ Prod.snd ⁻¹' Ioi t)} : Set (Set (ℝ × ℝ))) := by
      simpa only [leftOpen,rightOpen,hSide] using hside
    have hUV := hU (hV (hLog side hSub))
    have hUVV := hU (hV (hV (hLog side hSub)))
    simp only [radius₂,scalar₂,scalarMixed,lapseMixed₁,radiusMixed₁,radiusMixed₂,lapseMixed₂,
      hQ _ q hq,hdV _ q hq,logHat,hUV hp,hUVV hp]
    simp only [hF hq,hrChange,hφChange]
    exact hOpenRows side hsideOld q hq (by
      change oldF q ∈ side
      rw [← hF hq]
      exact hp)
  · intro q hq
    simpa only [hExp q hq] using hCancel q hq
  intro h₂ δ
  refine ⟨?_,?_,?_⟩
  · have hl : EqOn H oldH (Icc z σ) := hH.mono (Icc_subset_Icc le_rfl hσ.2)
    have hr : EqOn H oldH (Icc σ Vend) := hH.mono (Icc_subset_Icc hσ.1 le_rfl)
    simpa only [h₂,iteratedDerivWithin_congr hl ⟨hσ.1,le_rfl⟩,
      iteratedDerivWithin_congr hr ⟨le_rfl,hσ.2⟩] using hJump
  · intro q hq hqσ p scale vl vr traces
    have hPowerSeam : negativePowerChart b t = σ := by
      have hbExp : 1/(2*m) = b := firstStripPower_exponent hcut
      change -(-t)^b = -|t|^(1/(2*m))
      rw [abs_of_neg (uEps_neg he.1),hbExp]
    have ⟨hLeft,hRight⟩ : p ∈ left ∧ p ∈ right := by
      rcases hq with ⟨y,hy,rfl⟩
      have hyv : y.2 = t :=
        (negativePowerChart_diffeomorphism (sub_pos.mpr hcut) 1).strictMonoOn.injOn
          (hy.2.trans_lt hX) (uEps_neg he.1) (hqσ.trans hPowerSeam.symm)
      exact ⟨mem_image_of_mem _ ⟨hy,hyv.le⟩,mem_image_of_mem _ ⟨hy,hyv.ge⟩⟩
    have hTraceEq {side : Set (ℝ × ℝ)} (hsub : side ⊆ That) :
        EqOn ((partialV side)^[2] logHat) ((partialV side)^[2] oldLog) side := by
      simpa only [Function.iterate_succ_apply',Function.iterate_zero_apply] using
        hV (hV (hLog side hsub))
    have hLeftVV := hTraceEq hLeftSub
    have hRightVV := hTraceEq hRightSub
    have hLeftUVV := hU hLeftVV
    have hRightUVV := hU hRightVV
    have hTraceTransfer {f f' : Set (ℝ × ℝ) → ℝ × ℝ → ℝ}
        (hL : EqOn (f left) (f' left) left) (hR : EqOn (f right) (f' right) right)
        (hLO : EqOn (f leftOpen) (f' leftOpen) leftOpen)
        (hRO : EqOn (f rightOpen) (f' rightOpen) rightOpen) :
        traces f' → traces f := by
      intro h
      change Tendsto (f leftOpen) (𝓝[leftOpen] p) (𝓝 (f left p)) ∧
        Tendsto (f rightOpen) (𝓝[rightOpen] p) (𝓝 (f right p))
      rw [hL hLeft,hR hRight]
      exact ⟨h.1.congr' (hLO.symm.eventuallyEq_nhdsWithin),h.2.congr' (hRO.symm.eventuallyEq_nhdsWithin)⟩
    obtain ⟨hLogTrace,hRadiusTrace,hScalarTrace,hMixedTrace,hSignedJumps⟩ := hTrace q hq hqσ
    refine ⟨?_,?_,?_,?_,?_⟩
    · apply hTraceTransfer (f := fun side => (partialV side)^[2] logHat)
        (f' := fun side => (partialV side)^[2] oldLog)
        hLeftVV hRightVV (hTraceEq hLeftOpenSub) (hTraceEq hRightOpenSub)
      simpa only [traces,p,left,right,leftOpen,rightOpen,hSide,hF hq] using hLogTrace
    · simpa only [traces,p,left,right,leftOpen,rightOpen,hSide,hF hq,hrChange] using hRadiusTrace
    · simpa only [traces,p,left,right,leftOpen,rightOpen,hSide,hF hq,hrChange,hφChange] using hScalarTrace
    · apply hTraceTransfer (f := fun side => partialU side ((partialV side)^[2] logHat))
        (f' := fun side => partialU side ((partialV side)^[2] oldLog))
        hLeftUVV hRightUVV (hU (hTraceEq hLeftOpenSub)) (hU (hTraceEq hRightOpenSub))
      simpa only [traces,p,left,right,leftOpen,rightOpen,hSide,hF hq] using hMixedTrace
    · have hJumps : vCurveEps c Λ eps uIn < t →
          vr (vr logHat) p - vl (vl logHat) p = -scale^2*δ ∧
          vr (vr (vr rHat)) p - vl (vl (vl rHat)) p = -scale^3*δ*partialV T R q ∧
          Real.sqrt (rHat p) * (vr (vr (vr φHat)) p - vl (vl (vl φHat)) p) =
            -scale^3*δ*Real.sqrt (R q)*partialV T (φ ∘ w) q ∧
          partialU right (vr (vr logHat)) p = partialU left (vl (vl logHat)) p := by
        intro hCross
        obtain ⟨hLogJump,hRadiusJump,hScalarJump,hMixedJump⟩ := hSignedJumps hCross
        refine ⟨?_,?_,?_,?_⟩
        · have hl := hV (hV (hLog left hLeftSub)) hLeft
          have hr := hV (hV (hLog right hRightSub)) hRight
          change partialV right (partialV right logHat) p -
            partialV left (partialV left logHat) p = _
          simp only [logHat,hl,hr]
          simpa only [p,left,right,hSide,hF hq,scale,hH hσ] using hLogJump
        · simpa only [p,vl,vr,left,right,hSide,hF hq,hrChange,scale,hH hσ] using hRadiusJump
        · simpa only [p,vl,vr,left,right,hSide,hF hq,hrChange,hφChange,scale,hH hσ] using hScalarJump
        · have hl := hU (hV (hV (hLog left hLeftSub))) hLeft
          have hr := hU (hV (hV (hLog right hRightSub))) hRight
          change partialU right (partialV right (partialV right logHat)) p =
            partialU left (partialV left (partialV left logHat)) p
          simp only [logHat,hl,hr]
          simpa only [p,left,right,hSide,hF hq] using hMixedJump
      exact hJumps
  · intro Dr bar lapse
    obtain ⟨hPos,hCont,hBound,hFixed⟩ := hBondi
    refine ⟨hPos,hCont,?_,hFixed⟩
    intro q hq j hj₁ hj₃ Xq errorWeight
    simpa only [errorWeight,hF hq] using hBound q hq j hj₁ hj₃

end CriticalCollapse.Cond
