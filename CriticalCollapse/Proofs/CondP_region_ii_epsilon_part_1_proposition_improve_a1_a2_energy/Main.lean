module

public import CriticalCollapse.Proofs.Skel.P_region_i_epsilon_proposition
public import CriticalCollapse.Proofs.Skel.P_region_ii_epsilon_part_1_proposition_existence_and_c3_uV_eps
public import CriticalCollapse.Proofs.Skel.P_region_ii_epsilon_part_1_proposition_improve_a1_a2_energy
public import CriticalCollapse.Proofs.CondP_region_ii_epsilon_part_1_proposition_improve_a1_a2_energy.Identification
public import CriticalCollapse.Proofs.CondP_region_ii_epsilon_part_1_proposition_improve_a1_a2_energy.EnergyTransfer
public import CriticalCollapse.Proofs.FrontierW82.FirstStripEnergy
public import CriticalCollapse.Proofs.MiscBGB.FirstStripEpsilonChart
public import CriticalCollapse.Proofs.RrChainE.FirstStripLandedRadiusBackground

@[expose] public section

namespace CriticalCollapse.Cond

open Set B0 B0x287 Elem Geom NCData EpsChainB RiiEps RrChainE MiscBGB
open GammaCe LocRi191 DoubleNull MeasureTheory RiEps

set_option autoImplicit false

private theorem energyMultiplier {n : ℕ} (hn : 4 ≤ n) (ε V : ℝ) :
    vEpsFactor n ε V =
      ((1-(b0c n)^2)/(1-(cEps (b0c n) ε)^2)) *
        |V|^(2*(n : ℝ)*((cEps (b0c n) ε)^2-(b0c n)^2)) := by
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  have hc := b0Par_c_sq n hn
  have hcε : (cEps (b0c n) ε)^2 = (1 - ε)^2 * (1 - 1 / (2*(n:ℝ))) := by
    rw [cEps,mul_pow,hc]
  rw [vEpsFactor,nEps,hcε,hc,cSquaredEpsDifference, B0.b0vOfV, abs_neg,
    abs_of_nonneg (Real.rpow_nonneg (abs_nonneg V) _), Real.rpow_eq_pow,
    ← Real.rpow_mul (abs_nonneg V)]
  congr 1
  simp only [sub_sub_cancel, div_eq_mul_inv, mul_inv_rev, one_mul]
  ring

/-- The two scalar energies improve for every solution on the fixed first-strip
interface. The center and outgoing data identify it with the development of
the landed RR-64-C1 estimate. RR-63-D supplies the positive outgoing radius
slope on the terminal cone through the identified background. -/
theorem P_region_ii_epsilon_part_1_proposition_improve_a1_a2_energy_of_skel
    (h_P_region_i_epsilon_proposition : Skel.P_region_i_epsilon_proposition)
    (h_P_region_ii_epsilon_part_1_proposition_existence_and_c3_uV_eps :
      Skel.P_region_ii_epsilon_part_1_proposition_existence_and_c3_uV_eps) :
    Skel.P_region_ii_epsilon_part_1_proposition_improve_a1_a2_energy := by
  intro n hn Λ hΛ c α
  obtain ⟨ηI,hηI,HI⟩ := h_P_region_i_epsilon_proposition n hn Λ hΛ
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,ηS,hηS,HS⟩ :=
    h_P_region_ii_epsilon_part_1_proposition_existence_and_c3_uV_eps n hn Λ hΛ
  let η₀ := min 1 (min ηI ηS)
  refine ⟨η₀, lt_min one_pos (lt_min hηI hηS), ?_⟩
  intro η hη d₁ d₂ _hMargin θ β₁ β₂ A _hA
  have hη₁ : η ≤ 1 := hη.2.trans (min_le_left _ _)
  have hηI' : η ∈ Ioc (0 : ℝ) ηI :=
    ⟨hη.1,hη.2.trans ((min_le_right _ _).trans (min_le_left _ _))⟩
  have hηS' : η ∈ Ioc (0 : ℝ) ηS :=
    ⟨hη.1,hη.2.trans ((min_le_right _ _).trans (min_le_right _ _))⟩
  obtain ⟨UI,hUI,_⟩ := HI η hηI'
  obtain ⟨US,hUS,eS,heS,_,US₂,hUS₂,eS₂,heS₂,_,_⟩ := HS η hηS'
  obtain ⟨B₁,hB₁,B₂,hB₂,eC,heC,useC⟩ := FrontierW82.rr64C1 hn hΛ ⟨hη.1,hη₁⟩
  obtain ⟨UD,hUD₀,eD,heD,_,_,useD⟩ :=
    FrontierRR.rr63D_constructedSourceContract hn hΛ ⟨hη.1,hη₁⟩
  obtain ⟨UG,hUG,_,eG,heG,heG16,useG⟩ := bgStrip_curve_inclusion hn (b0Par_c_sq n hn) hΛ
  obtain ⟨UB,hUB,eB,heB,_,_,_,useB⟩ := rr64c1_landedRadiusBackground hn hΛ
  refine ⟨8*B₁, by positivity, 4*B₂, by positivity, ?_⟩
  intro M₃ M₄ hM₃ hM₄
  obtain ⟨UC,hUC,useC⟩ := useC M₃ M₄ hM₃ hM₄
  let U := min (1/2) (min UC (min (min UI (min US US₂))
    (min UD (min (bgSourceCutoff hn hΛ) (min UG UB)))))
  let e := min eC (min (min eS eS₂) (min eD (min eG eB)))
  have uCuts : U ≤ UC ∧ U ≤ UD ∧ U ≤ bgSourceCutoff hn hΛ ∧ U ≤ UG ∧ U ≤ UB := by
    simp [U,min_le_iff]
  have eCuts : e ≤ eC ∧ e ≤ eD ∧ e ≤ eG ∧ e ≤ eB := by simp [e,min_le_iff]
  refine ⟨U, lt_min (by norm_num) (lt_min hUC.1
    (lt_min (lt_min hUI (lt_min hUS hUS₂))
      (lt_min hUD₀ (lt_min (bgSourceCutoff_pos hn hΛ) (lt_min hUG hUB))))),
    e, lt_min heC (lt_min (lt_min heS heS₂) (lt_min heD (lt_min heG heB))), ?_⟩
  intro uIn hu V₀ hV₀ Ωb rb φb hBg hBgCentre ε hε cε I S T P₀ γ
    D Ωε rε φε hSub hSol _hSolS hCentre hCone δφ δr _hTrace
    F R Φ γε E₁ E₂ T' hPast _hCurve hBoot p hp
  have liftU {v : ℝ} (hv : U ≤ v) : uIn ∈ Ico (-v) 0 :=
    ⟨(neg_le_neg hv).trans hu.1,hu.2⟩
  have liftE {v : ℝ} (hv : e ≤ v) : ε ∈ Ioo (0 : ℝ) (min v (eps1 uIn)) :=
    ⟨hε.1,hε.2.trans_le (min_le_min_right _ hv)⟩
  have he₀ : 0 < ε := hε.1
  have heIn : ε < eps1 uIn := hε.2.trans_le (min_le_right _ _)
  have heSmall : ε ≤ e := hε.2.le.trans (min_le_left _ _)
  have he16 : ε ≤ 1/16 := heSmall.trans (eCuts.2.2.1.trans heG16)
  have he₁ : ε < 1 := he16.trans_lt (by norm_num)
  have huSmall : |uIn| ≤ U := by rw [abs_of_neg hu.2]; exact neg_le.mp hu.1
  let t := uEps ε
  let X := vCurveEps c Λ ε t
  let K := kM uIn t X
  let S₀ := {q : ℝ × ℝ | q.1 ∈ Icc uIn t ∧ vCurveEps c Λ ε q.1 ≤ q.2 ∧ q.2 ≤ X}
  have ht : t < 0 := uEps_neg he₀
  have hce : cε ≠ 0 := mul_ne_zero (sub_ne_zero.mpr he₁.ne') (b0Par_c_pos n hn).ne'
  have hX₀ : X < 0 := vCurveEps_neg c Λ ε t hΛ hce ht
  have huStrict : uIn < t :=
    ((bn01_between_iff hu.2 ((neg_lt_neg
      ((min_le_left _ _ : U ≤ (1:ℝ)/2).trans_lt (by norm_num))).trans_le hu.1)
      he₀).2 heIn).1
  have hOrder (x : ℝ) (hx : x ∈ Icc uIn t) : x ≤ vCurveEps c Λ ε x :=
    (useG ε uIn x he₀ (heSmall.trans eCuts.2.2.1) (huSmall.trans uCuts.2.2.2.1) hx).2.2.1
  have hUnion : I ∪ S₀ = K := firstStrip_rawDomain_eq_mixed ht.le hOrder
  have hS : S₀ = S := by
    ext q
    constructor
    · intro hq
      exact ⟨⟨hq.1.1,hq.1.2,hq.2.1,hq.2.2.trans hX₀.le⟩,hq.2.2⟩
    · intro hq
      exact ⟨⟨hq.1.1,hq.1.2.1⟩,hq.1.2.2.1,hq.2⟩
  have hKD : K ⊆ D := by rw [← hUnion,hS]; exact hSub
  have hIK : I ⊆ K := by rw [← hUnion]; exact subset_union_left
  obtain ⟨ηMixed,_,_,_,_,hMixed,dev,_,hCover,hDevData,hBgEq,_,hEnergy⟩ :=
    useC uIn (liftU uCuts.1) V₀ hV₀ Ωb rb φb hBg hBgCentre ε (liftE eCuts.1)
  have htX : t < X := by
    have hRight : t + ηMixed ≤ X := hMixed.eta_right
    linarith only [hRight,hMixed.eta_pos]
  obtain ⟨src,_,hSrcDomain,_,hSrcRadius,_⟩ :=
    useD c (b0c_sq_eq n hn) uIn (liftU uCuts.2.1) ε (liftE eCuts.2.1)
  change src.domainEps = I at hSrcDomain
  have hIUD : UniqueDiffOn ℝ I := hSrcDomain ▸ src.solutionEps.2.1
  have hBgPhysical :=
    Prio12.rr64A_standingBackgroundNegative hn hΛ (liftU uCuts.2.2.1) hV₀ hBg hBgCentre
  have hUD := gtContU_uniqueDiff_kM huStrict htX
  have hSK := Model2.isDoubleNullSolution_mono hSol hKD hUD
  have hConeI (v : ℝ) (hv : v ∈ Icc t X) : (t,v) ∈ I :=
    ⟨huStrict.le,le_rfl,hv.1,hv.2⟩
  have hConeK (v : ℝ) (hv : v ∈ Icc t X) : (t,v) ∈ K := hIK (hConeI v hv)
  have hConeV (v : ℝ) (hv : v ∈ Icc t X) : 0 < partialV K rε (t,v) := by
    have hh := partialV_eq_of_scaled_cone_data htX src.cone hConeK
      (src.solution.2.2.2.1.differentiableOn (by norm_num))
      (hSK.2.2.2.1.differentiableOn (by norm_num)) (c := 1)
      (fun x hx => by
        rw [one_mul]
        have hb : (t,x) ∈ b0D uIn := ⟨huStrict.le,hx.1,hx.2.trans_lt hX₀⟩
        exact ((hCone x (hConeI x hx)).1.trans (hBgPhysical _ hb).2.1).trans
          (hSrcRadius (src.cone x hx)).symm) hv
    rw [hh,one_mul]
    exact src.dRadius_pos v hv
  have hDevSol := Model2.isDoubleNullSolution_mono dev.solution hCover hUD
  have hAxis (x : ℝ) (hx : x ∈ Icc uIn t) : (x,x) ∈ I :=
    ⟨hx.1,hx.2,le_rfl,hOrder x hx⟩
  have hCent (x : ℝ) (hx : x ∈ Icc uIn t) :
      rε (x,x) = 0 ∧ partialV K rε (x,x) = 1/2 ∧ Ωε (x,x) = 1 ∧
        φε (x,x) = phiCenterLog cε x := by
    have h := hCentre.2 _ (hAxis x hx) rfl
    refine ⟨((hCentre.1 _ (hAxis x hx)).2.mpr rfl), ?_, h.2.2.2.2.1, h.2.1⟩
    rw [← Model2.partialV_subset hIK hIUD (hAxis x hx)
      (hSK.2.2.2.1.differentiableOn (by norm_num) _ (hIK (hAxis x hx)))]
    exact h.1
  have hCent' (x : ℝ) (hx : x ∈ Icc uIn t) :
      dev.radius (x,x) = 0 ∧ partialV K dev.radius (x,x) = 1/2 ∧ dev.lapse (x,x) = 1 ∧
        dev.scalar (x,x) = phiCenterLog cε x := by
    have hxK := hIK (hAxis x hx)
    have h := dev.centre (x,x) ⟨hCover hxK, rfl⟩
    rw [Model2.partialV_subset hCover hUD hxK
      (dev.solution.2.2.2.1.differentiableOn (by norm_num) _ (hCover hxK))]
    exact h
  obtain ⟨⟨hLapseEq,hRadiusEq,hScalarEq⟩,hPos⟩ :=
    regionIIEnergy_mixed_eq hΛ huStrict htX hSK (gtContU_solution_two hDevSol) hCent hCent'
      (fun v hv => ⟨(hCone v (hConeI v hv)).1.trans (hDevData v hv).1.symm,
        (hCone v (hConeI v hv)).2.trans (hDevData v hv).2.symm⟩) hConeV
  have hT : firstStripSourceDomain n Λ uIn ε = T :=
    first_strip_source_eq_image (by omega) hΛ
  have hTImage : T = firstStripCommonDomain n c Λ ε uIn := by
    change toUV n '' S = toUV n '' S₀
    rw [hS]
  have hKNeg (q : ℝ × ℝ) (hq : q ∈ K) : q.2 < 0 := hq.2.2.2.trans_lt hX₀
  have hRaw (q : ℝ × ℝ) (hq : q ∈ T) : F q ∈ S₀ := by
    rw [hTImage] at hq
    obtain ⟨z,hz,rfl⟩ := hq
    have hzK : z ∈ K := hUnion ▸ Or.inr hz
    change (z.1, b0vOfV n (b0Vchart n z.2)) ∈ S₀
    rw [(background_power_chart 2 hn).leftInvOn (hKNeg z hzK)]
    exact hz
  have hRawK (q : ℝ × ℝ) (hq : q ∈ T) : F q ∈ K := hUnion ▸ Or.inr (hRaw q hq)
  have hTNeg (q : ℝ × ℝ) (hq : q ∈ T) : q.2 < 0 := by
    rw [hTImage] at hq
    obtain ⟨z,hz,rfl⟩ := hq
    exact b0Vchart_neg (hKNeg z (hUnion ▸ Or.inr hz))
  have hTP : T ⊆ P₀ := by
    intro q hq
    rw [hTImage] at hq
    obtain ⟨z,hz,rfl⟩ := hq
    have hzK : z ∈ K := hUnion ▸ Or.inr hz
    have hv := hKNeg z hzK
    exact ⟨hzK.1,hzK.2.2.1.trans_lt hv,
      (b0Vchart_le_iff (by omega) (hzK.2.2.1.trans_lt hv) hv).2 hzK.2.2.1,
      (b0Vchart_neg hv).le.trans hV₀.le⟩
  let O := bgCommonLapse hn hΛ uIn
  let r := bgSourceRadius hn hΛ uIn ∘ F
  let φ := bgSourceScalar hn hΛ uIn ∘ F
  let Oc := fun q => dev.lapse (F q) * derivWithin (b0vOfV n) (Iio 0) q.2
  let Rc := dev.radius ∘ F
  let Φc := dev.scalar ∘ F
  let Oa := fun q => Ωε (F q) * derivWithin (b0vOfV n) (Iio 0) q.2
  have hOr : EqOn O Ωb T := fun q hq => (hBgEq q (hT.symm ▸ hq)).1
  have hRr : EqOn r rb T := fun q hq => (hBgEq q (hT.symm ▸ hq)).2.1
  have hPr : EqOn φ φb T := fun q hq => (hBgEq q (hT.symm ▸ hq)).2.2
  have hRc : EqOn Rc R T := fun q hq => (hRadiusEq (hRawK q hq)).symm
  have hΦc : EqOn Φc Φ T := fun q hq => (hScalarEq (hRawK q hq)).symm
  have hOc : EqOn Oc Oa T := fun q hq =>
    congrArg (fun z => z * derivWithin (b0vOfV n) (Iio 0) q.2)
      (hLapseEq (hRawK q hq)).symm
  obtain ⟨hChartSol,hChart⟩ := firstStrip_epsilon_solution_pullback hn (b0Par_c_sq n hn)
    hΛ he₀ he16 huStrict (le_refl 2) Ωε rε φε (hUnion.symm ▸ hSK)
  have hSolT : IsDoubleNullSolution 2 Λ T Oa R Φ := hTImage.symm ▸ hChartSol
  have hBgT := Model2.isDoubleNullSolution_mono hBg hTP hSolT.2.1
  have hBgPos := useB uIn ε (liftU uCuts.2.2.2.2) he₀ (heSmall.trans eCuts.2.2.2)
    (hT.symm ▸ hSolT.2.1)
  have hBgNonzeroT (q : ℝ × ℝ) (hq : q ∈ T) : partialV T r q ≠ 0 := by
    change partialV T (bgCommonRadius hn hΛ uIn) q ≠ 0
    rw [← hT]
    exact (hBgPos q (hT.symm ▸ hq)).1.ne'
  have hBgSlope (q : ℝ × ℝ) (hq : q ∈ T) :
      partialV T r q = partialV P₀ rb q := by
    rw [DoubleNull.partialV_congr hRr hq]
    exact Model2.partialV_subset hTP hSolT.2.1 hq
      (hBg.2.2.2.1.differentiableOn (by norm_num) _ (hTP hq))
  have hChartGamma (q : ℝ × ℝ) (hq : q ∈ T) :
      Oc q / partialV T Rc q = γε q := by
    rw [hOc hq,DoubleNull.partialV_congr hRc hq]
    have hz := hRaw q hq
    have hzK : F q ∈ K := hUnion ▸ Or.inr hz
    have hqInv : toUV n (F q) = q := Prod.ext rfl (b0Vchart_b0vOfV (by omega) (hTNeg q hq))
    have h := (hChart (F q) hz).2.2.2.2.2.2
    change Oa (toUV n (F q)) / partialV (firstStripCommonDomain n c Λ ε uIn) R (toUV n (F q)) =
      Ωε (F q) / partialV (I ∪ S₀) rε (F q) at h
    rw [hqInv,← hTImage,hUnion,Model2.partialV_subset hKD hUD hzK
      (hSol.2.2.2.1.differentiableOn (by norm_num) _ (hKD hzK))] at h
    exact h
  have hLogs (q : ℝ × ℝ) (hq : q ∈ T') :
      |Real.log (Oc q / partialV T Rc q) - Real.log (O q / partialV T r q)| ≤
        M₃ * ε * (1 + Real.log (1 / |q.1|)) ∧
      |Real.log (((1-c^2)/(1-cε^2))*|q.2|^(2*(n:ℝ)*(cε^2-c^2)) *
          partialV T Rc q) - Real.log (partialV T r q)| ≤
        M₄ * ε * (1 + Real.log (1 / |q.1|)) := by
    have hqT := hPast.1 hq
    have hqK := hRawK q hqT
    have hqD := hKD hqK
    have hBgGamma : O q / partialV T r q = γ q := by
      rw [hOr hqT,hBgSlope q hqT]
      rfl
    have hBgNonzero : γ q ≠ 0 := by
      rw [← hBgGamma,hOr hqT]
      exact div_ne_zero (hBg.2.2.2.2.2.1 _ (hTP hqT)).ne' (hBgNonzeroT q hqT)
    have hEpsNonzero : γε q ≠ 0 := by
      change Ωε (F q) / partialV D rε (F q) ≠ 0
      rw [← Model2.partialV_subset hKD hUD hqK
        (hSol.2.2.2.1.differentiableOn (by norm_num) _ hqD)]
      exact div_ne_zero (hSol.2.2.2.2.2.1 _ hqD).ne' (hPos _ hqK).ne'
    obtain ⟨_,_,hΓ,hSlope⟩ := hBoot q hq
    rw [Real.log_div hEpsNonzero hBgNonzero] at hΓ
    rw [hChartGamma q hqT,hBgGamma,← energyMultiplier hn,DoubleNull.partialV_congr hRc hqT,
      hBgSlope q hqT]
    exact ⟨hΓ,hSlope⟩
  let μ := fun V : ℝ => ((1-c^2)/(1-cε^2))*|V|^(2*(n:ℝ)*(cε^2-c^2))
  let P := fun q => μ q.2 * partialV T Φc q - (1-ε)*partialV T φ q
  let Q := fun q => partialU T Φc q - (1-ε)*partialU T φ q
  have hΦb : ContDiffOn ℝ 2 φb T := (hBgT.2.2.2.2.1.of_le (by norm_num))
  have hP : EqOn P (differenceV T n ε Φ (fun q => (1-ε)*φb q)) T := by
    intro q hq
    dsimp only [P,μ,differenceV]
    rw [energyMultiplier hn,DoubleNull.partialV_congr hΦc hq,
      DoubleNull.partialV_congr hPr hq,
      GT03.partialV_const_mul _ (hSolT.2.1 _ hq) (hΦb.differentiableOn (by norm_num) _ hq)]
  have hQ : EqOn Q (differenceU T Φ (fun q => (1-ε)*φb q)) T := by
    intro q hq
    dsimp only [Q,differenceU]
    rw [DoubleNull.partialU_congr hΦc hq,DoubleNull.partialU_congr hPr hq,
      GT03.partialU_const_mul _ (hSolT.2.1 _ hq) (hΦb.differentiableOn (by norm_num) _ hq)]
  have hPCont : ContinuousOn P T :=
    ((firstStrip_scalar_differences_contDiffOn hSolT.2.1 hTNeg hΦb
      hSolT.2.2.2.2.1).1.continuousOn).congr hP
  let Vc := fun x => -|vCurveEps c Λ ε x|^(1/(2*(n : ℝ)))
  let uc := fun q : ℝ × ℝ => Function.invFunOn Vc (Icc uIn t) q.2
  let W := fun q : ℝ × ℝ =>
    (Icc q.1 (uc q) ×ˢ Icc (Vc q.1) (Vc (uc q))) ∩ {z | Vc z.1 ≤ z.2}
  let E₁c := fun q : ℝ × ℝ =>
    (∫ y in Vc q.1..Vc (uc q), (P (q.1,y))^2) + (∫ z in W q, (P z)^2/|z.1|)
  let E₂c := fun q : ℝ × ℝ => ∫ x in q.1..uc q, |x|^(c^2)*(Q (x,q.2))^2
  have hEn (q : ℝ × ℝ) (hq : q ∈ T) : E₁c q = E₁ q ∧ E₂c q = E₂ q :=
    regionIIEnergy_integrals hn hΛ he₀ he₁ huStrict hP hQ hPCont q hq
  have hβ : (c^2)^2 + 2*(c^2)-1-4*θ = β₁ := by
    dsimp only [β₁,α,alphaC]
    ring
  have hRun := hEnergy T' (hT.symm ▸ hPast) (by rw [hT]; exact hLogs)
  simp only [hT] at hRun
  change (∀ q ∈ T', E₁c q ≤ (8*B₁)*ε^2*|q.1|^((c^2)^2+2*c^2-1-4*θ) ∧
      E₂c q ≤ (4*B₂)*ε^2*|q.1|^β₂) → ∀ q ∈ T',
      E₁c q ≤ ((8*B₁)/2)*ε^2*|q.1|^((c^2)^2+2*c^2-1-4*θ) ∧
      E₂c q ≤ ((4*B₂)/2)*ε^2*|q.1|^β₂ ∧
      E₁c q ≤ ((8*B₁)/2)*ε^2*|q.1|^(2-(8*(n:ℝ)-1)/(4*(n:ℝ)^2)-2*η) ∧
      E₂c q ≤ ((4*B₂)/2)*ε^2*|q.1|^d₂ at hRun
  rw [hβ] at hRun
  obtain ⟨h₁,h₂,h₃,h₄⟩ := hRun (fun q hq => by
    obtain ⟨hV,hU⟩ := hEn q (hPast.1 hq)
    rw [hV,hU]
    exact ⟨(hBoot q hq).1,(hBoot q hq).2.1⟩) p hp
  obtain ⟨hV,hU⟩ := hEn p (hPast.1 hp)
  rw [hV] at h₁
  rw [hU] at h₂ h₄
  rw [hV] at h₃
  have hnR : (4 : ℝ) ≤ n := by exact_mod_cast hn
  have hExp : d₁ ≤ 2-(8*(n:ℝ)-1)/(4*(n:ℝ)^2)-2*η := by
    dsimp only [d₁]
    have hn0 : (n : ℝ) ≠ 0 := by positivity
    have hEq : (8*(n:ℝ)-1)/(2*(n:ℝ)^2) = 2*((8*(n:ℝ)-1)/(4*(n:ℝ)^2)) := by
      field_simp
      ring
    rw [hEq]
    linarith only [div_nonneg (show 0 ≤ 8*(n:ℝ)-1 by linarith) (show 0 ≤ 4*(n:ℝ)^2 by positivity)]
  have hpC : p ∈ firstStripSourceDomain n Λ uIn ε := hT.symm ▸ hPast.1 hp
  have hpNeg : p.1 < 0 := hpC.2.1.trans_lt ht
  have hpUnit : |p.1| ≤ 1 := calc
    |p.1| ≤ |uIn| := by rw [abs_of_neg hpNeg,abs_of_neg hu.2]; exact neg_le_neg hpC.1
    _ ≤ 1 := huSmall.trans (uCuts.1.trans hUC.2)
  exact ⟨h₁,h₂,h₃.trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_ge (abs_pos.mpr hpNeg.ne) hpUnit hExp) (by positivity)),h₄⟩

end CriticalCollapse.Cond

#print axioms CriticalCollapse.Cond.P_region_ii_epsilon_part_1_proposition_improve_a1_a2_energy_of_skel
