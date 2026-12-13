module

public import CriticalCollapse.Proofs.Skel.P_region_i_epsilon_proposition_existence_and_weighted_c3
public import CriticalCollapse.Proofs.Skel.RR_F1_RI
public import CriticalCollapse.Proofs.FrontierSIDES.Source
public import CriticalCollapse.Proofs.RrChainA.RegionIBSource
public import CriticalCollapse.Proofs.RrChainB.FirstStripConstructedContract
public import CriticalCollapse.Proofs.RiEps.PureVLapseAnomaly
public import CriticalCollapse.Proofs.Prio12.BackgroundConeIdentification
public import CriticalCollapse.Proofs.GarfProv.Bridge
public import CriticalCollapse.Proofs.Ria279.LapseCentreFull
public import CriticalCollapse.Proofs.Prio14.RegionISourceJets

@[expose] public section

namespace CriticalCollapse.Cond

open Set DoubleNull B0 B0x287 Elem NCData GammaCe Ri211 Ria279 Riabc272 Rij276 Rrx294
  RrChainA GarfExact MiscBGB LocRi191
open scoped ContDiff

set_option autoImplicit false
set_option maxRecDepth 1600
set_option pp.maxSteps 220

private theorem widen {a b w x : ℝ} (h : x ≤ a*w) (hab : a ≤ b)
    (hw : 0 ≤ w) : x ≤ b*w :=
  h.trans (mul_le_mul_of_nonneg_right hab hw)

private theorem widenLower {a b w x : ℝ} (h : a⁻¹*w ≤ x) (ha : 0 < a)
    (hab : a ≤ b) (hw : 0 ≤ w) : b⁻¹*w ≤ x :=
  (mul_le_mul_of_nonneg_right (inv_anti₀ ha hab) hw).trans h

private theorem removeCorrection {x h A B : ℝ} (hx : |x-h| ≤ A) (hh : |h| ≤ B) :
    |x| ≤ A+B := by
  have htri := abs_add_le (x-h) h
  rw [sub_add_cancel] at htri
  exact htri.trans (add_le_add hx hh)

private theorem removeActiveCorrection {active : Prop} [Decidable active] {x h A B : ℝ}
    (hx : |x-(if active then h else 0)| ≤ A)
    (hh : |(if active then h else 0)| ≤ B) :
    |x| ≤ A+(if active then B else 0) := by
  apply removeCorrection hx
  by_cases hActive : active
  · simpa only [ite_eq_left hActive] using hh
  · simp only [ite_eq_right hActive, abs_zero, le_refl]

private theorem inactiveCorrectionBound {active : Prop} [Decidable active] {h w : ℝ}
    (hinactive : ¬ active) (hw : 0 ≤ w) : |(if active then h else 0)| ≤ w := by
  simpa only [ite_eq_right hinactive, abs_zero] using hw

private theorem enlargeSecondCorrection {h B C ε w addend : ℝ}
    (hb : |h| ≤ B*(ε*w)) (hBC : B ≤ C) (hε : 0 ≤ ε) (hw : 0 ≤ w)
    (hC : 0 ≤ C) (ha : 0 ≤ addend) : |h| ≤ C*(ε*(w+addend)) := by
  exact (widen hb hBC (mul_nonneg hε hw)).trans
    (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right ha) hε) hC)

private theorem ratioPower {x y t : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    (x/y)^t = x^t*y^(-t) := by
  rw [Real.div_rpow hx hy, Real.rpow_neg hy, div_eq_mul_inv]

private theorem divSqrtWeight {B w R : ℝ} (hR : 0 ≤ R) :
    B*w/Real.sqrt R = B*(R^(-(1/2:ℝ))*w) := by
  rw [Real.sqrt_eq_rpow, div_eq_mul_inv, Real.rpow_neg hR]
  ac_rfl

private theorem weightExponents {d : ℝ} (hd : d ≠ 0) :
    let α := d*(d+1)
    let δ := (1-d)*(3+2*d)/2
    1+α/(2*d)-α = δ ∧ 2-α+α*((1-d)/d) = 2*δ ∧ (3/2:ℝ)+α/(2*d)-α = δ+1/2 := by
  dsimp only
  refine ⟨?_, ?_, ?_⟩ <;> field_simp [hd] <;> ring

private theorem coefficientBounds {CS CL CG CB CH CT CI CA : ℝ}
    (hCS : 0 < CS) (hCL : 0 < CL) (hCG : 0 < CG) (hCB : 0 < CB)
    (hCH : 0 < CH) (hCT : 0 < CT) (hCI : 0 < CI) (hCA : 0 < CA) :
    ∃ C > 0, 1 ≤ C ∧ 4 ≤ C ∧ CS ≤ C ∧ CL ≤ C ∧ CG ≤ C ∧ CB ≤ C ∧
      CH ≤ C ∧ CT ≤ C ∧ CI ≤ C ∧ 2*CB ≤ C ∧ 4*CB ≤ C ∧ 8*CB ≤ C ∧
      16*CB ≤ C ∧ 64*CB ≤ C ∧ 32*CA ≤ C ∧ CL*CH ≤ C ∧ CG*CH ≤ C := by
  have hCLCH := mul_nonneg hCL.le hCH.le
  have hCGCH := mul_nonneg hCG.le hCH.le
  let C := 33+CS+CL+CG+64*CB+CH+CT+CI+32*CA+8*CH+CL*CH+CG*CH
  refine ⟨C, by dsimp only [C]; positivity, ?_⟩
  dsimp only [C]
  repeat' apply And.intro
  all_goals linarith only [hCS,hCL,hCG,hCB,hCH,hCT,hCI,hCA,hCLCH,hCGCH]

private theorem firstBoundaryCorrectionBound {ε slope jet K ρ R w : ℝ}
    (hε : 0 < ε) (hε₁ : ε ≤ 1/16) (hslope : 1/4 ≤ slope)
    (hK : 0 ≤ K) (hρ : 0 ≤ ρ) (hρR : ρ ≤ 3*R) (hw : 0 ≤ w)
    (hjet : |jet| ≤ K*ρ*w) :
    |ε*(2-ε)*(jet/slope)| ≤ (32*K)*(ε*R*w) := by
  have hslope_pos : 0 < slope := by linarith only [hslope]
  have haux : |jet|/slope ≤ 4*(K*ρ*w) := by
    apply (div_le_iff₀ hslope_pos).2
    have hscale : 1 ≤ 4*slope := by linarith only [hslope]
    calc
      |jet| ≤ K*ρ*w := hjet
      _ = (K*ρ*w)*1 := by ring
      _ ≤ _ := by
        simpa only [mul_assoc,mul_left_comm,mul_comm] using
          mul_le_mul_of_nonneg_left hscale (mul_nonneg (mul_nonneg hK hρ) hw)
  have heCoeff : 0 ≤ ε*(2-ε) := mul_nonneg hε.le (by linarith only [hε₁])
  have hR : 0 ≤ R := by linarith only [hρ,hρR]
  rw [abs_mul,abs_of_nonneg heCoeff,abs_div,abs_of_pos hslope_pos]
  calc
    _ ≤ ε*2*(4*(K*ρ*w)) :=
      mul_le_mul (mul_le_mul_of_nonneg_left (by linarith only [hε]) hε.le)
        haux (div_nonneg (abs_nonneg _) hslope_pos.le) (by positivity)
    _ ≤ ε*2*(4*(K*(3*R)*w)) := by gcongr
    _ ≤ _ := by
      have hnn : 0 ≤ K*(ε*R*w) := by positivity
      linarith only [hnn]

private theorem gammaBounds {γε γG C B q w : ℝ} (hγpos : 0 < γε) (hGpos : 0 < γG)
    (hC : 0 < C) (hB : 0 < B) (hw : w ≤ 1)
    (hLog : |Real.log γε-Real.log γG| ≤ w)
    (hGLo : (1/8:ℝ)*q ≤ γG) (hGHi : γG ≤ 2*q)
    (hεLo : B⁻¹*q ≤ γε) (hεHi : γε ≤ B*q)
    (hC2 : 2 ≤ C) (hC2B : 2*B ≤ C) (hC8B : 8*B ≤ C) :
    |γε-γG| ≤ C*(w*|γG|) ∧ C⁻¹*|γG| ≤ |γε| ∧ |γε| ≤ C*|γG| := by
  refine ⟨?_, ?_, ?_⟩
  · have hExp := (Real.abs_exp_sub_one_le (hLog.trans hw)).trans
      (mul_le_mul_of_nonneg_left hLog (by norm_num : (0:ℝ) ≤ 2))
    rw [Real.exp_sub,Real.exp_log hγpos,Real.exp_log hGpos] at hExp
    have hForm : γε-γG = (γε/γG-1)*γG := by field_simp
    rw [hForm,abs_mul]
    have hErr := mul_le_mul_of_nonneg_right hExp (abs_nonneg γG)
    rw [mul_assoc] at hErr
    exact widen hErr hC2 (mul_nonneg ((abs_nonneg _).trans hLog) (abs_nonneg _))
  · rw [abs_of_pos hGpos,abs_of_pos hγpos]
    apply (inv_mul_le_iff₀ hC).2
    have hQ : q ≤ B*γε := (inv_mul_le_iff₀ hB).1 hεLo
    calc
      γG ≤ 2*q := hGHi
      _ ≤ 2*(B*γε) := mul_le_mul_of_nonneg_left hQ (by norm_num)
      _ = (2*B)*γε := by rw [mul_assoc]
      _ ≤ C*γε := mul_le_mul_of_nonneg_right hC2B hγpos.le
  · rw [abs_of_pos hGpos,abs_of_pos hγpos]
    have hQ : q ≤ 8*γG := by linarith only [hGLo]
    calc
      γε ≤ B*q := hεHi
      _ ≤ B*(8*γG) := mul_le_mul_of_nonneg_left hQ hB.le
      _ = (8*B)*γG := by ring
      _ ≤ C*γG := mul_le_mul_of_nonneg_right hC8B hGpos.le

private theorem radiusWeightBounds {R gap B q x err₀ errU errV : ℝ}
    (hR : 0 ≤ R) (hgap : 0 ≤ gap) (hGapR : gap ≤ 4*R)
    (hB : 0 ≤ B) (hq : 0 ≤ q) (hx : 0 ≤ x)
    (h₀ : err₀ ≤ B*min (gap^3*q) (gap^2*x))
    (hU : errU ≤ B*min (gap^2*q) (gap*x)) (hV : errV ≤ B*(gap^2*q)) :
    err₀ ≤ (64*B)*min (R^3*q) (R^2*x) ∧
      errU ≤ (16*B)*min (R^2*q) (R*x) ∧ errV ≤ (16*B)*(R^2*q) := by
  have h0' : err₀ ≤ (64*B)*min (R^3*q) (R^2*x) := by
    refine h₀.trans ?_
    rw [mul_min_of_nonneg _ _ hB, mul_min_of_nonneg _ _ (by positivity)]
    apply min_le_min
    · calc
        _ ≤ B*((4*R)^3*q) := by gcongr
        _ = _ := by ring
    · calc
        _ ≤ B*((4*R)^2*x) := by gcongr
        _ ≤ _ := by nlinarith only [show 0 ≤ B*(R^2*x) by positivity]
  have hV' : errV ≤ (16*B)*(R^2*q) := by
    refine hV.trans ?_
    calc
      _ ≤ B*((4*R)^2*q) := by gcongr
      _ = _ := by ring
  refine ⟨h0', ?_, hV'⟩
  refine hU.trans ?_
  rw [mul_min_of_nonneg _ _ hB, mul_min_of_nonneg _ _ (by positivity)]
  apply min_le_min
  · calc
      _ ≤ B*((4*R)^2*q) := by gcongr
      _ = _ := by ring
  · calc
      _ ≤ B*((4*R)*x) := by gcongr
      _ ≤ _ := by nlinarith only [show 0 ≤ B*(R*x) by positivity]

private theorem lapseValueBound {active : Prop} [Decidable active]
    {err A B C w lapse q H integral u : ℝ}
    (h : err ≤ A*w + A*lapse*(if active then integral else 0))
    (hIntegral : (if active then integral else 0) = |(if active then H else 0)|)
    (hBoundary : |(if active then H else 0)| ≤ B*u)
    (hA : 0 ≤ A) (hw : 0 ≤ w) (hq : 0 ≤ q) (hu : 0 ≤ u)
    (hL : lapse ≤ q) (hC : A ≤ C) (hAB : A*B ≤ C) :
    err ≤ C*w+(if active then C*(u*q) else 0) := by
  rw [hIntegral] at h
  refine h.trans (add_le_add (mul_le_mul_of_nonneg_right hC hw) ?_)
  by_cases ha : active
  · simp only [ite_eq_left ha] at hBoundary ⊢
    calc
      _ ≤ A*q*(B*u) := mul_le_mul (mul_le_mul_of_nonneg_left hL hA) hBoundary
        (abs_nonneg _) (mul_nonneg hA hq)
      _ = (A*B)*(u*q) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hAB (mul_nonneg hu hq)
  · simp only [ite_eq_right ha, abs_zero, mul_zero, le_refl]

private theorem lapseSecondDifferenceBound {active : Prop} [Decidable active]
    {err A B C w q y h₀ h₁ h₂ integral u₀ u₁ u₂ u₂' : ℝ}
    (h : err ≤ A*w + A*q*(if active then |h₂|+|h₁|/y+integral/y^2 else 0))
    (hIntegral : (if active then integral else 0) = |(if active then h₀ else 0)|)
    (hb₀ : |(if active then h₀ else 0)| ≤ B*u₀)
    (hb₁ : |(if active then h₁ else 0)| ≤ B*u₁)
    (hb₂ : |(if active then h₂ else 0)| ≤ B*u₂)
    (hy : 0 < y) (hw : 0 ≤ w) (hq : 0 ≤ q) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hu₀ : 0 ≤ u₀) (hu₁ : 0 ≤ u₁) (hu₂ : 0 ≤ u₂) (h₂' : u₂ ≤ u₂')
    (hC : A ≤ C) (hAB : A*B ≤ C) :
    err ≤ C*w+(if active then C*q*(u₂'+y^(-1:ℝ)*u₁+y^(-2:ℝ)*u₀) else 0) := by
  refine h.trans (add_le_add (mul_le_mul_of_nonneg_right hC hw) ?_)
  by_cases ha : active
  · simp only [ite_eq_left ha] at hIntegral hb₀ hb₁ hb₂ ⊢
    rw [hIntegral]
    calc
      _ ≤ A*q*(B*u₂+B*u₁/y+B*u₀/y^2) := by gcongr
      _ = (A*B)*q*(u₂+y^(-1:ℝ)*u₁+y^(-2:ℝ)*u₀) := by
        rw [Real.rpow_neg_one, Real.rpow_neg hy.le (2:ℝ), Real.rpow_two]
        ring
      _ ≤ _ := by
        have hC₀ : 0 ≤ C := (mul_nonneg hA hB).trans hAB
        gcongr
  · simp only [ite_eq_right ha, mul_zero, le_refl]

theorem P_region_i_epsilon_proposition_existence_and_weighted_c3_of_skel
    (h_RR_F1_RI : Skel.RR_F1_RI) :
    Skel.P_region_i_epsilon_proposition_existence_and_weighted_c3 := by
  intro n hn Λ hΛ
  obtain ⟨CS,hCS,CL,hCL,CG,hCG,CB,hCB,CR,hCR,UB,hUB,eB,heB,hcap,HB⟩ :=
    rr63b_source hn hΛ (show (0 : ℝ) < 1 by norm_num)
  obtain ⟨CH,hCH,UH,hUH,_,HH⟩ := rrF1H_upperBounds hn hΛ
  obtain ⟨_,_,CA,hCA,UA,hUA,_,HA⟩ := rr63aU hn hΛ
  obtain ⟨eA,heA,UF,hUF,CT,hCT,HT⟩ := RiEps.rieA3_registered_onRegionIEps n hn Λ hΛ
  have hnR : (4:ℝ) ≤ n := by exact_mod_cast hn
  let η : ℝ := (6*(n:ℝ)-1)/(160*(n:ℝ)^2)
  have hη : η ∈ Ioc (0:ℝ) ((6*(n:ℝ)-1)/(160*(n:ℝ)^2)) :=
    ⟨div_pos (by linarith only [hnR]) (by positivity), le_rfl⟩
  obtain ⟨CI,hCI,_,_,HI,_⟩ := h_RR_F1_RI n Λ hn hΛ η hη
  let L1 := rrF1L1_source hn hΛ
  let params := rrP_source hn hΛ hη.1
  let cut := params.choose_spec.2.2.choose_spec.2.choose_spec.2.choose_spec.2
  let strip := RrChainB.rr64B1_constructedSourceContract hn hΛ 0 le_rfl
  let sides := (FrontierSIDES.rr64b2Sides_source hn hΛ).choose_spec.2 η hη
  let UI := min (min params.choose L1.choose_spec.2.choose) (min strip.choose sides.choose)
  let eI := min (min cut.choose L1.choose_spec.2.choose_spec.2.choose)
    (min (min strip.choose_spec.2.choose sides.choose_spec.2.choose) (1/3184:ℝ))
  have hUI : 0 < UI := lt_min (lt_min params.choose_spec.1 L1.choose_spec.2.choose_spec.1)
    (lt_min strip.choose_spec.1 sides.choose_spec.1)
  have heI : 0 < eI := lt_min (lt_min cut.choose_spec.1 L1.choose_spec.2.choose_spec.2.choose_spec.1)
    (lt_min (lt_min strip.choose_spec.2.choose_spec.1 sides.choose_spec.2.choose_spec.1)
      (by norm_num))
  obtain ⟨UO,hUO,HO⟩ := RiEps.epsilonRegion_uniform_order hn hΛ
  let U := min UB (min (bgSourceCutoff hn hΛ) (min UH (min UA (min UI UO))))
  let eF := 1/(1+Real.logb 2 (1/UF))
  have heF : 0 < eF := by
    have hlog := Real.logb_nonneg (by norm_num : (1:ℝ) < 2)
      ((one_le_div hUF.1).2 hUF.2.le)
    dsimp [eF]
    positivity
  let e := min eB (min eI (min eA eF))
  obtain ⟨C,hC,hC1,hC4,hCSS,hCLL,hCGG,hCBB,hCHH,hCTT,hCII,hC2B,hC4B,hC8B,hC16B,
    hC64B,hC32A,hCSpan,hCMix⟩ := coefficientBounds hCS hCL hCG hCB hCH hCT hCI hCA
  refine ⟨U, lt_min hUB (lt_min (bgSourceCutoff_pos hn hΛ)
    (lt_min hUH (lt_min hUA (lt_min hUI hUO.1)))),
    e, lt_min heB (lt_min heI (lt_min heA heF)), (min_le_left _ _).trans hcap, C, hC, ?_⟩
  intro uIn hu V0 hV0 Ωb rb φb hsB hdB ε hε c a ce α αe e₁ G
  have hePos : 0 < ε := hε.1
  have huAbs : |uIn| ≤ U := by rw [abs_of_neg hu.2]; linarith only [hu.1]
  have hCuts : |uIn| ≤ UB ∧ |uIn| ≤ bgSourceCutoff hn hΛ ∧ |uIn| ≤ UH ∧
      |uIn| ≤ UA ∧ |uIn| ≤ UI ∧ |uIn| ≤ UO := by
    simpa only [U,le_min_iff] using huAbs
  obtain ⟨huB,huBg,huH,huA,huI,huO⟩ := hCuts
  have huHalf := huO.trans hUO.2
  have heCuts : ε < eB ∧ ε < eI ∧ ε < eA ∧ ε < eF := by
    simpa only [e,lt_min_iff] using hε.2.trans_le (min_le_left _ _)
  obtain ⟨heB',heI',heA',heF'⟩ := heCuts
  have hCap16 : (1:ℝ)/(200*(n:ℝ)^2) ≤ 1/16 :=
    (div_le_iff₀ (by positivity : 0 < 200*(n:ℝ)^2)).2
      (by nlinarith only [hnR,sq_nonneg ((n:ℝ)-4)])
  have he16Strict : ε < 1/16 := heB'.trans_le (hcap.trans hCap16)
  have he16 := he16Strict.le
  have huSmall : -1 < uIn := by rw [abs_of_neg hu.2] at huHalf; linarith only [huHalf]
  have huSeam : uIn < a := ((bn01_between_iff hu.2 huSmall hε.1).2
    (hε.2.trans_le (min_le_right _ _))).1
  have ha : a < 0 := uEps_neg hε.1
  have hc := b0c_sq_eq n hn
  obtain ⟨hc0,hc1⟩ := rrP_sourceParameterBounds hn hc
  have hceBounds := (rrP_parameterShifts hc0 hc1 hε.1.le he16).2.2.2
  have hce0 : 0 < ce^2 := (by norm_num : (0:ℝ) < 3/4).trans hceBounds.1
  have hce1 : ce^2 < 1 := hceBounds.2.1.trans_lt hc1
  have hce : ce ≠ 0 := sq_pos_iff.mp hce0
  have hcPos : 0 < c^2 := by linarith only [hc0]
  have hcNe : c ≠ 0 := sq_pos_iff.mp hcPos
  let z := epsilonSeam c Λ ε
  have hz : z < 0 := vCurveEps_neg c Λ ε a hΛ hce ha
  obtain ⟨D,hD,hG,hdD,hdG,hTrace,hIntegral,hScalar,hSigned,hGeometry,hBoot,hRadius⟩ :=
    HB c hc uIn hu.2 (le_min huB huBg) ε hε.1
      (lt_min heB' (hε.2.trans_le (min_le_right _ _)))
  change D.domainEps = G at hG
  have hRegion : D.domain = regionI c Λ uIn := by
    rw [hD, regionI_eq_regionK hcPos]
    simp [curveCoeffEps,zEps,cEps,zC]
  have hB0 : D.domain = B0.regionI n Λ uIn := by
    exact hRegion.trans (B0in286.b0RegionI_eq_regionI hn Λ uIn).symm
  have hsG : IsDoubleNullSolution 3 Λ G D.OmegaEpsSq D.radiusEps D.phiEps :=
    hG ▸ D.solutionEps
  have hG0 : G ⊆ D0 := (r63b3srcClipped_epsRegion8 hce ha).trans
    (regionK_subset_D0 (rrP_curveCoefficient_pos hΛ))
  have hD0 : D.domain ⊆ D0 := hD ▸ regionK_subset_D0 (rrP_curveCoefficient_pos hΛ)
  have hparam : (c^2,curveCoeffEps c Λ 0) ∈ campaignParameters n Λ := by
    simpa only [cEps,sub_zero,one_mul] using
      r63b3srcClipped_epsParameters8 hn hΛ hc (by norm_num : (0:ℝ) ≤ 0)
        (by norm_num : (0:ℝ) ≤ 1/16)
  have huBgIco : uIn ∈ Ico (-bgSourceCutoff hn hΛ) 0 := by
    rw [abs_of_neg hu.2] at huBg
    exact ⟨by linarith only [huBg],hu.2⟩
  have huIIco : uIn ∈ Ico (-UI) 0 := by
    rw [abs_of_neg hu.2] at huI
    exact ⟨by linarith only [huI],hu.2⟩
  have heSeam : ε < eps1 uIn := hε.2.trans_le (min_le_right _ _)
  have heIIoo : ε ∈ Ioo (0 : ℝ) (min eI (eps1 uIn)) := ⟨hePos,lt_min heI' heSeam⟩
  obtain ⟨hConsumer,_,_,_,_,_⟩ := HI c hc uIn huIIco ε heIIoo D hD hG hdD hdG
  obtain ⟨Ω,r,φ,hRef,hRefData,_,_,_,hUnique,hRefRows⟩ :=
    HA c (curveCoeffEps c Λ 0) uIn hparam hu.2 huA
  have hCanonical := (bgSource_spec hn hΛ uIn huBgIco).1
  have hId := hUnique D.OmegaSq D.radius D.phi
    (hD ▸ gtContU_solution_two D.solution) (hD ▸ hdD)
  have hBg := hUnique (bgSourceLapse hn hΛ uIn) (bgSourceRadius hn hΛ uIn)
    (bgSourceScalar hn hΛ uIn) (hD ▸ (hB0.symm ▸ hCanonical.1 2 le_rfl))
    (hD ▸ (hB0.symm ▸ hCanonical.2.2.2.2.1))
  have hStanding := Prio12.rr64A_standingBackgroundNegative hn hΛ huBgIco hV0 hsB hdB
  have hCone (v : ℝ) (hv : (a,v) ∈ G) : v ∈ Icc a z := ⟨hv.2.2.1,hv.2.2.2⟩
  have hClosed := (HO c hc uIn ⟨by rw [abs_of_neg hu.2] at huO; linarith only [huO],hu.2⟩ ε
    ⟨hε.1,lt_min he16Strict (hε.2.trans_le (min_le_right _ _))⟩).2.2
  have hUpper := HH c uIn hc hu.2 huH D.OmegaSq D.radius D.phi
    (hD ▸ gtContU_solution_two D.solution) (hD ▸ hdD)
    ε ⟨hε.1.le,he16.trans (by norm_num)⟩
  refine ⟨D,hD,hG,hdD,hdG,?_,?_,?_,?_⟩
  · intro v hv
    have hp := D.cone v (hCone v hv)
    have hpk : (a,v) ∈ regionK (c^2) (curveCoeffEps c Λ 0) uIn := hD ▸ hp
    have hp0 := hD0 hp
    obtain ⟨hO,hr,hφ⟩ := hStanding (a,v) ⟨hpk.1,hp0.1,hp0.2⟩
    exact ⟨(hId.1 hpk).symm.trans ((hBg.1 hpk).trans hO.symm),
      (hId.2.1 hpk).symm.trans ((hBg.2.1 hpk).trans hr.symm),
      (hId.2.2 hpk).symm.trans ((hBg.2.2 hpk).trans hφ.symm)⟩
  · intro p hp
    have hh := hRadius p hp
    exact ⟨hh.1,hh.2.2.1⟩
  · intro v hv
    simpa only [Model2.renormLapse,hG,G,a,ce,cEps] using
      (r63b1_boundaryValues D hz c v (hCone v hv)).2.2.1
  · intro p hp f γε γG ℓ ℓG L active slope H H₁ H₂ H₃ h₀ h₁ h₂ h₃
    clear HB HA HI HH HO hCanonical hTrace hRef hRefData hUnique hBg hStanding hCone
    let R := D.radiusEps p
    let x := |p.1|
    let y := |p.2|
    let X := x/y
    let d := ce^2
    let gap := p.2-p.1
    have hp0 := hG0 hp
    have huNeg := hp0.1.trans_lt hp0.2
    have hx : 0 < x := abs_pos.mpr huNeg.ne
    have hy : 0 < y := abs_pos.mpr hp0.2.ne
    have hX : 0 < X := div_pos hx hy
    have hxa : x ≤ 1 := by dsimp [x]; rw [abs_of_neg huNeg]; linarith only [hp.1,huSmall]
    have hgap : 0 ≤ gap := sub_nonneg.mpr hp0.1
    have hAbsRatio : |p.1/p.2| = X := abs_div _ _
    have hGapAbs : |p.1|-|p.2| = gap := by
      rw [abs_of_neg huNeg,abs_of_neg hp0.2]
      dsimp [gap]
      ring
    have hceAbs : |ce| ≤ 1 := by
      rw [← sq_le_sq₀ (abs_nonneg ce) zero_le_one,sq_abs,one_pow]
      exact hce1.le
    have hExponents := weightExponents (d := d) hce0.ne'
    change e₁ = (1-d)*(3+2*d)/2 ∧
      2-αe+αe*((1-d)/d) = 2*((1-d)*(3+2*d)/2) ∧
      (3/2:ℝ)+αe/(2*d)-αe = (1-d)*(3+2*d)/2+1/2 at hExponents
    obtain ⟨hδ,hEnergyExp,hCrudeExp⟩ := hExponents
    have hF : EqOn f (fun q => D.phiEps q-phi ce q) G := by
      intro q hq
      dsimp [f]
      rw [GarfProv.phi_eq ce (hG0 hq)]
    have hFF : EqOn (fun q => Real.sqrt (D.radiusEps q)*f q)
        (weightedScalar D.radiusEps D.phiEps ce) G := by
      intro q hq
      change Real.sqrt (D.radiusEps q)*f q =
        Real.sqrt (D.radiusEps q)*(D.phiEps q-phi ce q)
      rw [hF hq]
    have hGar : EqOn (garfinkleOmega2 ce) (lapse ce) G :=
      fun _ hq => GarfProv.lapse_eq ce (hG0 hq)
    have hLogG : EqOn ℓG (fun q => Real.log (lapse ce q)) G :=
      fun q hq => congrArg Real.log (hGar hq)
    have hGlog : ContDiffOn ℝ 3 ℓG G := by
      have hg := garfExact_solution ce 3 (by norm_num)
      exact (((hg.2.2.1.log (fun q hq => (hg.2.2.2.2.2.1 q hq).ne')).mono hG0).congr hLogG)
    have hLog : ContDiffOn ℝ 3 ℓ G :=
      hsG.2.2.1.log (fun q hq => (hsG.2.2.2.2.2.1 q hq).ne')
    have hLogError : EqOn L (fun q => ℓ q-ℓG q) G := by
      intro q hq
      change Real.log (D.OmegaEpsSq q)-Real.log (lapse ce q) =
        Real.log (D.OmegaEpsSq q)-ℓG q
      rw [hLogG hq]
    have hLogU := partialU_sub (hsG.2.1 p hp)
      (hLog.differentiableOn (by norm_num) p hp) (hGlog.differentiableOn (by norm_num) p hp)
    have hLogV := partialV_sub (hsG.2.1 p hp)
      (hLog.differentiableOn (by norm_num) p hp) (hGlog.differentiableOn (by norm_num) p hp)
    have hLogVV := ribLapse2_second_sub hsG.2.1
      (hLog.of_le (by norm_num)) (hGlog.of_le (by norm_num)) hp
    have hLogUVV := ribLapse2_third_sub hsG.2.1 hLog hGlog hp
    have hLogVVV : partialV G (partialV G (partialV G (fun q => ℓ q-ℓG q))) p =
        partialV G (partialV G (partialV G ℓ)) p-partialV G (partialV G (partialV G ℓG)) p :=
      Prio14.pureV_third_sub hsG.2.1 hLog hGlog hp
    rw [← partialU_congr hLogError hp] at hLogU
    rw [← partialV_congr hLogError hp] at hLogV
    rw [← partialV_congr (GarfProv.eqOn_partialV hLogError) hp] at hLogVV
    rw [← partialU_congr (GarfProv.eqOn_partialV (GarfProv.eqOn_partialV hLogError)) hp] at hLogUVV
    rw [← partialV_congr (GarfProv.eqOn_partialV (GarfProv.eqOn_partialV hLogError)) hp] at hLogVVV
    have hRpos : 0 ≤ R := (hdG.1 p hp).1
    have hxPow (t : ℝ) : 0 ≤ x^t := Real.rpow_nonneg hx.le t
    have hyPow (t : ℝ) : 0 ≤ y^t := Real.rpow_nonneg hy.le t
    have hXPow (t : ℝ) : 0 ≤ X^t := Real.rpow_nonneg hX.le t
    have haPow (t : ℝ) : 0 ≤ |a|^t := Real.rpow_nonneg (abs_nonneg a) t
    have hRatioPow (t : ℝ) : 0 ≤ |a/p.2|^t := Real.rpow_nonneg (abs_nonneg _) t
    have hSqrtXNonneg := Real.sqrt_nonneg X
    obtain ⟨_,_,_,hgapLo,hgapHi,_,_,_,_⟩ := hRadius p hp
    have hGapR : gap ≤ 4*R := by dsimp [gap,R]; linarith only [hgapLo]
    obtain ⟨_,hWeakγ,_,hslopeLo,hslopeHi,_,_,hWeakR,_,_,_,_,_,hRV,hRV',hRU,hR0,hEnergy,
      hStrongγ,hΩLo,hΩHi,hγLo,hγHi⟩ := hBoot p hp
    obtain ⟨s0,_,_,_,_,sU,sV,_,_,si0,siU,siV,siUV,_,_,_,sVV,sUVV,_,sUVVV,sVVV⟩ :=
      hScalar p hp
    obtain ⟨gU,_,_,_,gV,_,gUUV,_,gUU,gUVV,_,_,gVV,gVVV,gUVVV⟩ := hGeometry p hp
    obtain ⟨i1,i1',i2,i3,i0,_,_,_,_,_,_,iUVV,iVV,iVVV⟩ := hConsumer p hp
    have l0 := (hSigned p hp).2.2.2.2.2.2.2.2.2
    clear hScalar hSigned hGeometry hBoot hConsumer
    have inactive (F : ℝ → ℝ) (hs : ¬ a < p.2) : active F p.2 = 0 :=
      ite_eq_right hs
    have hb₀_nonneg := mul_nonneg hePos.le (haPow (2-α))
    have hb₁_nonneg := mul_nonneg hePos.le (mul_nonneg (haPow (c^2+2)) (hyPow (-c^2-1)))
    have hb₂_nonneg := mul_nonneg (haPow (c^2+2)) (hyPow (-c^2-2))
    have hb₃_nonneg := mul_nonneg hePos.le (mul_nonneg (haPow (c^2+2)) (hyPow (-c^2-3)))
    have hImprovedNonneg := mul_nonneg (mul_nonneg hePos.le hRpos) (hRatioPow (c^2+1))
    have hActiveBounds :
        |h₀| ≤ CH*(ε*|a|^(2-α)) ∧
        |h₁| ≤ CH*(ε*(|a|^(c^2+2)*y^(-c^2-1))) ∧
        |h₂| ≤ CH*(ε*(|a|^(c^2+2)*y^(-c^2-2))) ∧
        |h₃| ≤ CT*(ε*(|a|^(c^2+2)*y^(-c^2-3))) ∧
        |h₁| ≤ (32*CA)*(ε*R*|a/p.2|^(c^2+1)) := by
      by_cases hs : a < p.2
      · have hv := (rrP_outgoingTransportSegment hΛ hce ha hp hs.le).1
        have hDpt := D.cone p.2 hv
        have hKpt : (a,p.2) ∈ regionK (c^2) (curveCoeffEps c Λ 0) uIn := hD ▸ hDpt
        have hUp := hUpper (a,p.2) hKpt
        rw [← hD] at hUp
        obtain ⟨_,_,_,_,_,_,_,_,_,_,_,hCApt',_⟩ := hRefRows.2.1 (a,p.2) hKpt
        have hREq : EqOn r D.radius D.domain := hD.symm ▸ hId.2.1
        rw [← hD] at hCApt'
        change |partialV D.domain (partialV D.domain r) (a,p.2)| ≤
          CA*r (a,p.2)*(|a|/y)^(c^2+1) at hCApt'
        rw [hREq hDpt,
          partialV_congr (GarfProv.eqOn_partialV hREq) hDpt] at hCApt'
        have hBG := (hRefRows.2.2.1.1 (a,p.2) hKpt).1
        have hBGLo : (1/4:ℝ) ≤ partialV D.domain D.radius (a,p.2) := by
          have h := hBG.1
          rw [← hD,partialV_congr hREq hDpt] at h
          exact h
        have hBgRad : D.radius (a,p.2) ≤ 3*R := by
          have h := hBG.2.2.2.2.2.1
          change r (a,p.2) ≤ 3*(p.2-a)/4 at h
          rw [hId.2.1 hKpt] at h
          dsimp [radius,R] at h ⊢
          have haP : p.1 ≤ a := hp.2.1
          linarith only [h,hgapLo,haP]
        have hImproved : |H₁ p.2| ≤ (32*CA)*(ε*R*|a/p.2|^(c^2+1)) := by
          have hRatio : |a|/y = |a/p.2| := (abs_div _ _).symm
          rw [hRatio] at hCApt'
          exact firstBoundaryCorrectionBound hePos he16 hBGLo hCA.le (hdD.1 _ hDpt).1
            hBgRad (Real.rpow_nonneg (abs_nonneg _) _) hCApt'
        have hSh := HT c hc uIn hu.2 D.OmegaSq D.radius D.phi
          (hRegion ▸ gtContU_solution_two D.solution) (hRegion ▸ hdD)
          (hRegion ▸ D.solution.2.2.2.1) ε ⟨hε.1,le_min heA'.le heF'.le⟩ p.2
          ⟨huSeam.le,le_rfl,hv.1,hv.2⟩
        rw [← hRegion] at hSh
        have hThird := RiEps.thirdLapseAnomaly_trace D.solution.2.1 D.solution.2.2.2.1
          D.hab D.cone hv (D.dRadius_pos p.2 hv).ne' (eps := ε)
        have hThirdEq : H₃ p.2 = ε*(2-ε)*partialV D.domain
            (partialV D.domain (partialV D.domain (fun q => Real.log (slope q)))) (a,p.2) :=
          hThird
        have hThirdBound : |H₃ p.2| ≤ CT*(ε*(|a|^(c^2+2)*y^(-c^2-3))) := by
          rw [hThirdEq,abs_mul,abs_of_nonneg (show 0 ≤ ε*(2-ε) by
            exact mul_nonneg hePos.le (by linarith only [he16]))]
          simpa only [mul_assoc] using hSh.1
        have hActive (F : ℝ → ℝ) : active F p.2 = F p.2 := ite_eq_left hs
        change |active H p.2| ≤ _ ∧ |active H₁ p.2| ≤ _ ∧ |active H₂ p.2| ≤ _ ∧
          |active H₃ p.2| ≤ _ ∧ |active H₁ p.2| ≤ _
        rw [hActive H,hActive H₁,hActive H₂,hActive H₃]
        refine ⟨?_,?_,?_,hThirdBound,hImproved⟩
        · have h := hUp.1
          change |H p.2| ≤ CH*ε*|a|^(2-α) at h
          simpa only [mul_assoc] using h
        · have h := hUp.2.1
          change |H₁ p.2| ≤ CH*ε*|a|^(c^2+2)*y^(-c^2-1) at h
          simpa only [mul_assoc] using h
        · have h := hUp.2.2
          change |H₂ p.2| ≤ CH*ε*|a|^(c^2+2)*y^(-c^2-2) at h
          simpa only [mul_assoc] using h
      · exact ⟨inactiveCorrectionBound (h := H p.2) hs (mul_nonneg hCH.le hb₀_nonneg),
          inactiveCorrectionBound (h := H₁ p.2) hs (mul_nonneg hCH.le hb₁_nonneg),
          inactiveCorrectionBound (h := H₂ p.2) hs (mul_nonneg hCH.le (mul_nonneg hePos.le hb₂_nonneg)),
          inactiveCorrectionBound (h := H₃ p.2) hs (mul_nonneg hCT.le hb₃_nonneg),
          inactiveCorrectionBound (h := H₁ p.2) hs
            (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 32) hCA.le) hImprovedNonneg)⟩
    obtain ⟨b₀,b₁,b₂,b₃,bi⟩ := hActiveBounds
    have hAddendNonneg := mul_nonneg (sq_nonneg R) (hRatioPow (2*c^2+2))
    have hβ : 0 ≤ (2-αe)/2 := by
      dsimp [αe,alphaC]
      nlinarith only [mul_nonneg (sub_nonneg.mpr hce1.le)
        (show 0 ≤ ce^2+2 by positivity)]
    have hGγ : γG p = gamma ce p := LocexRi184.garfinkleGamma_eq ce hp0
    have hGpos : 0 < γG p := by
      rw [hGγ]
      exact mul_pos (by norm_num) (garfExact_lapse_pos ce p).1
    have hγpos : 0 < γε p := div_pos (hsG.2.2.2.2.2.1 p hp)
      (lt_of_lt_of_le (by norm_num) hslopeLo)
    have hLogWeak : |Real.log (γε p)-Real.log (γG p)| ≤ x^((2-αe)/2) := by
      simpa only [γε,Model2.renormLapse,hGγ,x,αe,alphaEps,alphaC] using hWeakγ
    have hGammaCompare := GarfEight.garfEight_gammaSize_uniform ce hceAbs hp0
    have hΓlo : (1:ℝ)/8 * X^d ≤ γG p := by
      rw [hGγ]
      exact (le_div_iff₀ (Real.rpow_pos_of_pos hX d)).1 hGammaCompare.1
    have hΓhi : γG p ≤ 2 * X^d := by
      rw [hGγ]
      exact (div_le_iff₀ (Real.rpow_pos_of_pos hX d)).1 hGammaCompare.2
    obtain ⟨hGammaErr,hΓcompL,hΓcompU⟩ := gammaBounds hγpos hGpos hC hCB
      (Real.rpow_le_one hx.le hxa hβ) hLogWeak hΓlo hΓhi hγLo hγHi
      ((by norm_num : (2:ℝ) ≤ 4).trans hC4) hC2B hC8B
    have hRadiusU : partialU G garfinkleR p = -(1/2) := by
      change partialU G radius p = _
      rw [Model2.partialU_subset hG0 hsG.2.1 hp
        (garfExact_radius_jet p).differentiableAt.differentiableWithinAt]
      exact ((garfExact_radius_jet p).partials hp0).1
    have hRadiusV : partialV G garfinkleR p = 1/2 := by
      change partialV G radius p = _
      rw [Model2.partialV_subset hG0 hsG.2.1 hp
        (garfExact_radius_jet p).differentiableAt.differentiableWithinAt]
      exact ((garfExact_radius_jet p).partials hp0).2
    obtain ⟨hR0Strong,hRUStrong,hRVStrong⟩ := radiusWeightBounds hRpos hgap hGapR
      hCB.le (Real.rpow_nonneg hX.le d) hx.le hR0 hRU hRV
    have hEnergyF :
        (∫ v' in p.1..p.2, partialV G f (p.1,v')^2) +
        (∫ u' in p.1..min p.2 a, partialU G f (u',p.2)^2) ≤
          (4*CB)*(R*x^(2*((1-d)*(3+2*d)/2))) := by
      have hContain := r63b3srcClipped_epsContainment7 ha hp
      have hVInt : (∫ v' in p.1..p.2, partialV G f (p.1,v')^2) =
          ∫ v' in p.1..p.2, partialV G (fun q => D.phiEps q-phi ce q) (p.1,v')^2 := by
        apply intervalIntegral.integral_congr
        intro t ht
        rw [uIcc_of_le hp.2.2.1] at ht
        exact congrArg (fun z : ℝ => z^2) (partialV_congr hF
          (hContain ⟨le_rfl,le_min ht.1 hp.2.1,ht.2⟩))
      have hUInt : (∫ u' in p.1..min p.2 a, partialU G f (u',p.2)^2) =
          ∫ u' in p.1..min p.2 a, partialU G (fun q => D.phiEps q-phi ce q) (u',p.2)^2 := by
        apply intervalIntegral.integral_congr
        intro t ht
        rw [uIcc_of_le (le_min hp.2.2.1 hp.2.1)] at ht
        exact congrArg (fun z : ℝ => z^2) (partialU_congr hF
          (hContain ⟨ht.1,ht.2,le_rfl⟩))
      rw [hVInt,hUInt]
      exact hEnergy.trans (calc
        _ ≤ CB*((4*R)*x^(2*((1-d)*(3+2*d)/2))) := by gcongr
        _ = _ := by ring)
    have hComm :=
      partialU_partialV_comm (contDiffOn_partialU (n := 2)
        (hsG.2.2.2.1.of_le (by norm_num)) hsG.2.1)
        hsG.2.1 hp (hClosed hp)
    have hEqMixed : partialV G (partialU G (partialU G D.radiusEps)) p =
        partialU G (partialU G (partialV G D.radiusEps)) p := by
      rw [← hComm]
      apply partialU_congr _ hp
      intro q hq
      exact (partialU_partialV_comm (hsG.2.2.2.1.of_le (by norm_num))
        hsG.2.1 hq (hClosed hq)).symm
    let hA0 (v : ℝ) : ℝ := ∫ w in a..v, |H₁ w|
    have hIntegralActive : (if a < p.2 then hA0 p.2 else 0) = |h₀| := by
      by_cases hs : a < p.2
      · have hv := (rrP_outgoingTransportSegment hΛ hce ha hp hs.le).1
        obtain ⟨_,heq,hnonneg,_⟩ := hIntegral p.2 hv
        simp only [hs,ite_true,h₀,active,hA0]
        exact heq.trans (abs_of_nonneg (heq ▸ hnonneg)).symm
      · change (if a < p.2 then hA0 p.2 else 0) = |active H p.2|
        rw [ite_eq_right hs,inactive H hs,abs_zero]
    have hSqrtX : x^((1-d)*(3+2*d)/2)*Real.sqrt X =
        x^((3/2:ℝ)+αe/(2*d)-αe)/y^(1/2:ℝ) := by
      rw [Real.sqrt_eq_rpow,Real.div_rpow hx.le hy.le,hCrudeExp,Real.rpow_add hx]
      ring
    have hPowV (t : ℝ) : X^t/y = x^t*y^(-t-1) := by
      rw [ratioPower hx.le hy.le,show -t-1 = -t+(-1) by ring,Real.rpow_add hy,
        Real.rpow_neg_one,div_eq_mul_inv,mul_assoc]
    have hPowVV (t : ℝ) : X^t/y^2 = x^t*y^(-t-2) := by
      rw [ratioPower hx.le hy.le,show -t-2 = -t+(-(2:ℝ)) by ring,Real.rpow_add hy,
        Real.rpow_neg hy.le (2:ℝ),Real.rpow_two,div_eq_mul_inv,mul_assoc]
    have hPowX : x*X^d = x^(d+1)*y^(-d) := by
      rw [ratioPower hx.le hy.le,Real.rpow_add_one hx.ne']
      ring
    change |partialV G L p-h₁| ≤ CI*(x^((1-d)*(3+2*d)/2)*Real.sqrt X) at i1
    have i1Normalized : |partialV G L p-h₁| ≤ CI*(R*x^(d+1/2)*y^(-d-1/2)) := by
      change |partialV G L p-h₁| ≤ CI*(R*(x^(d+1/2)*y^(-d-1/2))) at i1'
      simpa only [mul_assoc] using i1'
    have i3Normalized : |partialV G (partialV G (partialV G L)) p-h₃| ≤
        CI*(x^(d+1)*y^(-d-2)) := by
      change |partialV G (partialV G (partialV G L)) p-h₃| ≤ CI*x^(d+1)*y^(-d-2) at i3
      simpa only [mul_assoc] using i3
    have i0Normalized : |lapse ce p*(Real.exp (L p-h₀)-1)| ≤
        CI*(R*x^(2*d+1/2)*y^(-2*d+1/2)) := by
      change |lapse ce p*(Real.exp (L p-h₀)-1)| ≤ CI*(R*(x^(2*d+1/2)*y^(-2*d+1/2))) at i0
      simpa only [mul_assoc] using i0
    have hwFirst := mul_nonneg (hxPow ((1-d)*(3+2*d)/2)) hSqrtXNonneg
    have hwFirstImproved := mul_nonneg (mul_nonneg hRpos (hxPow (d+1/2))) (hyPow (-d-1/2))
    have hwThird := mul_nonneg (hxPow (d+1)) (hyPow (-d-2))
    have h2Weight : |h₂| ≤ C*(ε*(|a|^(c^2+2)*y^(-c^2-2)+R^2*|a/p.2|^(2*c^2+2))) :=
      enlargeSecondCorrection b₂ hCHH hePos.le hb₂_nonneg hC.le hAddendNonneg
    have hBetterV : |partialV G L p| ≤
        C*(R*x^(d+1/2)*y^(-d-1/2))+
          (if a<p.2 then C*ε*R*|a/p.2|^(c^2+1) else 0) := by
      have hi : |partialV G L p-h₁| ≤ C*(R*x^(d+1/2)*y^(-d-1/2)) :=
        widen i1Normalized hCII hwFirstImproved
      apply removeActiveCorrection (active := a < p.2) (h := H₁ p.2) hi
      simpa only [mul_assoc] using widen bi hC32A hImprovedNonneg
    have hFirstPhysical : |partialV G L p| ≤
        C*(x^((3/2:ℝ)+αe/(2*d)-αe)/y^(1/2:ℝ))+
          (if a<p.2 then C*ε*|a|^(c^2+2)*y^(-c^2-1) else 0) := by
      rw [← hSqrtX]
      have hi : |partialV G L p-h₁| ≤ C*(x^((1-d)*(3+2*d)/2)*Real.sqrt X) :=
        widen i1 hCII hwFirst
      apply removeActiveCorrection (active := a < p.2) (h := H₁ p.2) hi
      simpa only [mul_assoc] using widen b₁ hCHH hb₁_nonneg
    have hSecondPhysical : |partialV G (partialV G L) p+Λ/2| ≤
        C*X^(d+1)+(if a<p.2 then
          C*ε*(|a|^(c^2+2)*y^(-c^2-2)+R^2*|a/p.2|^(2*c^2+2)) else 0) := by
      have hi : |partialV G (partialV G L) p+Λ/2-h₂| ≤ C*X^(d+1) :=
        widen i2 hCII (hXPow (d+1))
      apply removeActiveCorrection (active := a < p.2) (h := H₂ p.2) hi
      simpa only [mul_assoc] using h2Weight
    have hThirdPhysical : |partialV G (partialV G (partialV G L)) p| ≤
        C*(x^(d+1)*y^(-d-2))+
          (if a<p.2 then C*ε*|a|^(c^2+2)*y^(-c^2-3) else 0) := by
      apply removeActiveCorrection (active := a < p.2) (h := H₃ p.2)
        (widen i3Normalized hCII hwThird)
      simpa only [mul_assoc] using widen b₃ hCTT hb₃_nonneg
    have hZeroPhysical : |D.OmegaEpsSq p-lapse ce p| ≤ C*(R*x^(2*d+1/2)*y^(-2*d+1/2))+
        (if a<p.2 then C*ε*|a|^(2-α)*X^d else 0) := by
      have hl := (GarfEight.garfEight_lapseSize ce hp0).2.2.1
      change lapse ce p ≤ X^d at hl
      change |D.OmegaEpsSq p-lapse ce p| ≤ CL*(R*(x^(2*d+1/2)*y^(-2*d+1/2)))+
        CL*lapse ce p*(if a < p.2 then hA0 p.2 else 0) at l0
      have h := lapseValueBound (active := a < p.2) (H := H p.2) l0 hIntegralActive b₀
        hCL.le (mul_nonneg hRpos (mul_nonneg (hxPow _) (hyPow _))) (hXPow d) hb₀_nonneg hl hCLL hCSpan
      simpa only [mul_assoc] using h
    have hSecondLapse : |partialV G (partialV G D.OmegaEpsSq) p -
        partialV G (partialV G (lapse ce)) p| ≤
        C*X^(2*d+3/2)+(if a < p.2 then C*X^d*
          (ε*(|a|^(c^2+2)*y^(-c^2-2)+R^2*|a/p.2|^(2*c^2+2))+
            y^(-1:ℝ)*(ε*|a|^(c^2+2)*y^(-c^2-1))+
            y^(-2:ℝ)*(ε*|a|^(2-α))) else 0) := by
      change _ ≤ CG*X^(2*d+3/2)+CG*X^d*
        (if a < p.2 then |H₂ p.2|+|H₁ p.2|/y+hA0 p.2/y^2 else 0) at gVV
      have h₂' : ε*(|a|^(c^2+2)*y^(-c^2-2)) ≤
          ε*(|a|^(c^2+2)*y^(-c^2-2)+R^2*|a/p.2|^(2*c^2+2)) :=
        mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hAddendNonneg) hePos.le
      simpa only [mul_assoc] using lapseSecondDifferenceBound (active := a < p.2) (h₀ := H p.2)
        gVV hIntegralActive b₀ b₁ b₂ hy (hXPow _) (hXPow d)
        hCG.le hCH.le hb₀_nonneg hb₁_nonneg (mul_nonneg hePos.le hb₂_nonneg) h₂' hCGG hCMix
    have hThirdScalar (hOff : p.1 < p.2) :
        |partialU G (partialV G (partialV G (partialV G
          (fun q => Real.sqrt (D.radiusEps q)*f q)))) p| ≤
          C*(R^(-(1/2:ℝ))*x^(d+1)*y^(-d-2)) := by
      rw [partialU_congr (GarfProv.eqOn_partialV (GarfProv.eqOn_partialV
        (GarfProv.eqOn_partialV hFF))) hp]
      have hh := sUVVV hOff
      change _ ≤ CS*(x^(d+1)*y^(-d-2))/Real.sqrt R at hh
      rw [divSqrtWeight hRpos] at hh
      simpa only [mul_assoc] using
        widen hh hCSS (mul_nonneg (Real.rpow_nonneg hRpos (-(1/2:ℝ))) hwThird)
    let Z := x^(d-1/2)*y^(-d-1/2)
    have hZNonneg : 0 ≤ Z := mul_nonneg (hxPow (d-1/2)) (hyPow (-d-1/2))
    have hWNonneg := mul_nonneg (hxPow d) (hyPow (-d-1))
    have hScalarBase (r₀ : ℝ) : r₀*Z = r₀*x^(d-1/2)*y^(-d-1/2) := by
      exact (mul_assoc _ _ _).symm
    have hScalarWide (r₀ : ℝ) : r₀*Z*y = r₀*x^(d-1/2)*y^(-d+1/2) := by
      have hyPower : y^(-d-1/2)*y = y^(-d+1/2) := by
        rw [← Real.rpow_add_one hy.ne']
        congr 1
        ring
      calc
        _ = r₀*x^(d-1/2)*(y^(-d-1/2)*y) := by simp only [Z,mul_assoc]
        _ = _ := by rw [hyPower]
    -- Express the source rows in the frozen chart and enlarge their coefficients.
    simp only [hAbsRatio,hGapAbs,hδ,← hLogU,← hLogV,← hLogVV,← hLogUVV,← hLogVVV,
      hRadiusV,hRadiusU,hGar hp,partialV_congr (GarfProv.eqOn_partialV hGar) hp]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hΓcompL, hΓcompU,
      ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
      ?_, ?_, ?_, ?_, hFirstPhysical, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
      ?_, ?_, ?_, hBetterV, ?_, ?_, ?_, ?_, ?_, hSecondLapse, ?_, hThirdScalar,
      ?_, ?_, hThirdPhysical⟩
    · simpa only [mul_assoc] using widen i1 hCII hwFirst
    · simpa only [mul_assoc] using widen i1Normalized hCII hwFirstImproved
    · exact widen i2 hCII (hXPow (d+1))
    · simpa only [mul_assoc] using widen i3Normalized hCII hwThird
    · simpa only [mul_assoc] using widen i0Normalized hCII
        (mul_nonneg (mul_nonneg hRpos (hxPow (2*d+1/2))) (hyPow (-2*d+1/2)))
    · simpa only [mul_assoc] using widen b₀ hCHH hb₀_nonneg
    · simpa only [mul_assoc] using widen b₁ hCHH hb₁_nonneg
    · simpa only [mul_assoc] using h2Weight
    · simpa only [mul_assoc] using widen b₃ hCTT hb₃_nonneg
    · exact hGammaErr
    · have hi : |R-garfinkleR p| ≤ 1*(x^((2-αe)/2)*|gap|) := by
        change |R-gap/2| ≤ _
        rw [one_mul,abs_of_nonneg hgap]
        exact hWeakR
      exact widen hi hC1 (mul_nonneg (hxPow ((2-αe)/2)) (abs_nonneg gap))
    · have hi : (4:ℝ)⁻¹*gap ≤ R := by
        calc
          _ = gap/4 := by rw [div_eq_mul_inv,mul_comm]
          _ ≤ _ := hgapLo
      exact widenLower hi (by norm_num) hC4 hgap
    · exact hgapHi.trans (by
        change 3*gap/4 ≤ C*gap
        calc
          _ = (3/4:ℝ)*gap := by rw [div_eq_mul_inv, div_eq_mul_inv]; ac_rfl
          _ ≤ _ := mul_le_mul_of_nonneg_right ((by norm_num : (3/4:ℝ) ≤ 4).trans hC4) hgap)
    · exact widen hRVStrong hC16B (mul_nonneg (sq_nonneg R) (hXPow d))
    · simpa only [alphaEps,αe,alphaC] using widen hRV' hCBB (hxPow (2-αe))
    · rw [sub_neg_eq_add]
      exact widen hRUStrong hC16B
        (le_min (mul_nonneg (sq_nonneg R) (hXPow d)) (mul_nonneg hRpos hx.le))
    · exact widen hR0Strong hC64B
        (le_min (mul_nonneg (pow_nonneg hRpos 3) (hXPow d)) (mul_nonneg (sq_nonneg R) hx.le))
    · rw [hEnergyExp]
      exact widen hEnergyF hC4B (mul_nonneg hRpos (hxPow _))
    · simpa only [γε,Model2.renormLapse,hGγ,alphaEps,αe,alphaC] using
        widen hStrongγ hCBB (hxPow (2-αe))
    · exact widenLower hΩLo hCB hCBB (hXPow d)
    · exact widen hΩHi hCBB (hXPow d)
    · exact widenLower hγLo hCB hCBB (hXPow d)
    · exact widen hγHi hCBB (hXPow d)
    · rw [hF hp]
      exact widen s0 hCSS (mul_nonneg hRpos (hxPow _))
    · rw [partialU_congr hF hp]
      exact widen sU hCSS (hxPow _)
    · rw [partialV_congr hF hp,← hPowX]
      exact widen sV hCSS (add_nonneg (mul_nonneg hx.le (hXPow d)) (hxPow _))
    · exact widen gU hCGG (hxPow _)
    · rw [← hPowV]
      rw [mul_div_assoc] at gV
      exact widen gV hCGG (div_nonneg (hXPow d) hy.le)
    · exact widen iUVV hCII (hXPow (d+1))
    · rw [← hEqMixed]
      exact widen gUUV hCGG (hXPow d)
    · have hi : |partialV G (partialV G D.radiusEps) p| ≤ CI*(R*X^(d+1)) :=
        by simpa only [mul_assoc] using iVV
      exact widen hi hCII (mul_nonneg hRpos (hXPow (d+1)))
    · exact widen gUU hCGG hx.le
    · rw [hF hp]
      have hi : |D.phiEps p-phi ce p| ≤ C*min (R^3*Z) (R^2*Z*y) :=
        widen si0 hCSS (le_min (mul_nonneg (pow_nonneg hRpos 3) hZNonneg)
          (mul_nonneg (mul_nonneg (sq_nonneg R) hZNonneg) hy.le))
      rw [hScalarBase (R^3),hScalarWide (R^2)] at hi
      exact hi
    · rw [partialU_congr hF hp]
      have hi : |partialU G (fun q => D.phiEps q-phi ce q) p| ≤ C*min (R^2*Z) (R*Z*y) :=
        widen siU hCSS (le_min (mul_nonneg (sq_nonneg R) hZNonneg)
          (mul_nonneg (mul_nonneg hRpos hZNonneg) hy.le))
      rw [hScalarBase (R^2),hScalarWide R] at hi
      exact hi
    · rw [partialV_congr hF hp]
      have hi : |partialV G (fun q => D.phiEps q-phi ce q) p| ≤ CS*(R^2*Z) :=
        by simpa only [mul_assoc] using siV
      exact (widen hi hCSS (mul_nonneg (sq_nonneg R) hZNonneg)).trans_eq (by rw [hScalarBase])
    · rw [partialU_congr (GarfProv.eqOn_partialV hF) hp]
      have hi : |partialU G (partialV G (fun q => D.phiEps q-phi ce q)) p| ≤ CS*(R*Z) :=
        by simpa only [mul_assoc] using siUV
      exact (widen hi hCSS (mul_nonneg hRpos hZNonneg)).trans_eq (by rw [hScalarBase])
    · exact hZeroPhysical
    · rw [partialV_congr (GarfProv.eqOn_partialV hF) hp]
      have hi : |partialV G (partialV G (fun q => D.phiEps q-phi ce q)) p| ≤
          CS*(R*x^d*y^(-d-1)) := by simpa only [mul_assoc] using sVV
      simpa only [mul_assoc] using widen hi hCSS (mul_nonneg (mul_nonneg hRpos (hxPow d)) (hyPow (-d-1)))
    · rw [partialU_congr (GarfProv.eqOn_partialV (GarfProv.eqOn_partialV hF)) hp]
      exact widen sUVV hCSS hWNonneg
    · have hi : |partialU G (partialV G (partialV G L)) p| ≤
          CG*(x^d*y^(-d-1)) := by simpa only [mul_assoc] using gUVV
      simpa only [mul_assoc] using widen hi hCGG hWNonneg
    · exact hSecondPhysical
    · have hi : |partialV G (partialV G (partialV G D.radiusEps)) p| ≤
          CI*(x^(d+2)*y^(-d-2)) := by simpa only [mul_assoc] using iVVV
      simpa only [mul_assoc] using widen hi hCII (mul_nonneg (hxPow (d+2)) (hyPow (-d-2)))
    · rw [← partialU_congr (GarfProv.eqOn_partialV (GarfProv.eqOn_partialV
        (GarfProv.eqOn_partialV hLogError))) hp]
      change _ ≤ C*x^d*y^(-d-2)
      rw [mul_div_assoc] at gUVVV
      calc
        _ ≤ C*(X^d/y^2) := widen gUVVV hCGG (div_nonneg (hXPow d) (sq_nonneg y))
        _ = _ := by rw [hPowVV,mul_assoc]
    · rw [partialV_congr (GarfProv.eqOn_partialV (GarfProv.eqOn_partialV hF)) hp]
      exact widen sVVV hCSS hwThird

end CriticalCollapse.Cond

#print axioms CriticalCollapse.Cond.P_region_i_epsilon_proposition_existence_and_weighted_c3_of_skel
