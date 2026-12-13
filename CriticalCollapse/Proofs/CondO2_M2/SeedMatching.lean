module

public import CriticalCollapse.Proofs.CondO2_M2.Segments
public import CriticalCollapse.Proofs.CondO2_M2.Average
public import CriticalCollapse.Proofs.RrChainB.ConstructedContracts
import CriticalCollapse.Proofs.RrChainB.FirstStripConstructedContract
import CriticalCollapse.Proofs.FrontierGT.BackgroundCurve
import CriticalCollapse.Proofs.MiscBGB.FirstStripBootstrapMatching
import CriticalCollapse.Proofs.MiscBGB.FirstStripRegionIBackground
import CriticalCollapse.Proofs.Prio12.BackgroundConeIdentification
import CriticalCollapse.Proofs.RrChainA.PrescribedRegionIUniqueness
import CriticalCollapse.Proofs.RrChainC.RadiusMonotonicity
import CriticalCollapse.Proofs.GC3.Cls
import CriticalCollapse.Proofs.GarfProv.Bridge

@[expose] public section

namespace CriticalCollapse.Cond.O2M2

open Set B0 B0x287 Elem GammaCe NCData Ri211 RiEps RrChainB Geom O2Chain MiscBGB Gt36

set_option autoImplicit false

/-- Transfer the three matching estimates from the RR-63-C source to a
solution with the prescribed centre and terminal data. The physical outgoing
slope has an order-`ε` logarithmic difference on the whole matching interval. -/
theorem prescribed_matching_logSlope {n : ℕ} (hn : 4 ≤ n) {Λ : ℝ} (hΛ : Λ < 0) :
    ∃ U > 0, ∃ E > 0, ∃ B > 0,
    ∀ uIn ∈ Ico (-U) 0, ∀ V0 > 0, ∀ Ωb rb φb : ℝ × ℝ → ℝ,
      IsDoubleNullSolution 3 Λ (b0P n uIn V0) Ωb rb φb →
      HasCenterData (b0D uIn) (phiCenterLog (b0c n))
        (paperLapse n Ωb) (rb ∘ toUV n) (φb ∘ toUV n) →
    ∀ ε ∈ Ioo 0 (min E (eps1 uIn)),
      let c := b0c n
      let t := uEps ε
      let vc := vCurveEps c Λ ε
      let I := regionIEps uIn t c Λ ε
      let D := b0D uIn
      let r := rb ∘ toUV n
      let γ := Model2.renormLapse D (paperLapse n Ωb) r
      ∀ (De : Set (ℝ × ℝ)) (Ωe re φe : ℝ × ℝ → ℝ),
        I ⊆ De → IsDoubleNullSolution 3 Λ De Ωe re φe →
        HasCenterData I (phiCenterLog (cEps c ε)) Ωe re φe →
        (∀ v ∈ Icc t (vc t), re (t,v) = r (t,v) ∧
          φe (t,v) = (1 - ε) * φb (toUV n (t,v))) →
      ∀ u ∈ Icc uIn t,
        let p := (u, vc u)
        let γe := Model2.renormLapse De Ωe re
        γ p ∈ Icc (B⁻¹ * |u| ^ (-(c ^ 2 * ((cEps c ε) ^ 2 + 1))))
          (B * |u| ^ (-(c ^ 2 * ((cEps c ε) ^ 2 + 1)))) ∧
        partialV D r p ∈ Icc (1 / 4 : ℝ) 1 ∧
        |r p - |u| / 2| ≤ B * (|u| ^ (3 : ℕ) + |u| ^ (c ^ 2 + 2)) ∧
        |re p - r p| ≤ B * ε * |u| ^ (3 : ℕ) ∧
        0 < partialV De re p ∧
        |Real.log (γe p / γ p)| ≤ B * ε * ell |u| ∧
        |Real.log (partialV De re p) - Real.log (partialV D r p)| ≤ B * ε := by
  let c := b0c n
  let θ := 1 / (40 * (n : ℝ))
  have hnR : (4 : ℝ) ≤ n := by exact_mod_cast hn
  have hc := b0Par_c_sq n hn
  have hq := o2J2_positiveGap n hn c hc
  have hc0 : 0 < c ^ 2 := lt_of_lt_of_le (by norm_num) hq.1
  have hθ : 0 < θ := by dsimp [θ]; positivity
  have hθ' : θ ∈ Ioc (0 : ℝ) (1 / (40 * (n : ℝ))) := ⟨hθ, le_rfl⟩
  let a := c ^ 2 + θ
  have ha : 0 ≤ a := by dsimp [a]; positivity
  have ha1 : a ≤ 1 := by
    have hh : θ ≤ 1 / (2 * (n : ℝ)) := by
      dsimp [θ]; gcongr; linarith
    dsimp [a]; linarith only [hc, hh]
  have hExp : 0 ≤ 2 - c ^ 2 * (c ^ 2 + 1) - 4 * θ := by
    have hh : 4 * θ ≤ 2 * (1 / (2 * (n : ℝ))) := by
      dsimp [θ]
      field_simp
      linarith
    have hp := mul_nonneg hc0.le (sub_nonneg.mpr hq.2.1.le)
    nlinarith only [hp, hh, hc]
  obtain ⟨A, hA, UR, hUR, ER, hER, HR⟩ := rr63C_constructedSourceContract hn hΛ hθ'
  obtain ⟨UG, EG, hUG, hUGs, hEG, _, HG⟩ := firstStrip_regionI_background_geometry hn hΛ
  obtain ⟨UM, EM, H, hUM, hUM1, _, hEM, hEM16, hH, HM⟩ :=
    firstStrip_bootstrap_background_matching_gamma hn hΛ
  obtain ⟨EB, hEB, UB, hUB, G, hG, _, HB⟩ := FrontierGT.bgCeps hn hΛ
  obtain ⟨EK, hEK, _, HK⟩ := u9Bg_coefficient_threshold (b0Par_c_pos n hn).ne' hΛ
  let K := ((4 : ℝ) ^ zC c * |Λ| ^ (1 / c ^ 2)) / 4
  have hK : 0 < K := by
    dsimp [K]
    exact div_pos (mul_pos (Real.rpow_pos_of_pos (by norm_num) _)
      (Real.rpow_pos_of_pos (abs_pos.mpr hΛ.ne) _)) (by norm_num)
  have hK0 : curveCoeffEps c Λ 0 / 4 = (4 : ℝ) ^ (zC c - 1) * |Λ| ^ (1 / c ^ 2) := by
    unfold curveCoeffEps zEps
    rw [show cEps c 0 = c by simp [cEps]]
    change (4 : ℝ) ^ zC c * |Λ| ^ (1 / c ^ 2) / 4 = _
    rw [Real.rpow_sub (by norm_num : (0 : ℝ) < 4), Real.rpow_one]
    ring
  let N := A * K⁻¹ ^ a
  have hN : 0 < N := mul_pos hA (Real.rpow_pos_of_pos (inv_pos.mpr hK) _)
  let U := min UR (min UG (min UM UB))
  let E := min ER (min EG (min EM (min (min EB (1 / 20)) (min EK (1 / (8 * N))))))
  let B := G + A + 2 * H + 8 * N
  have hB : 0 < B := by dsimp [B]; positivity
  have hU : 0 < U := lt_min hUR (lt_min hUG (lt_min hUM hUB))
  have hE : 0 < E := lt_min hER (lt_min hEG (lt_min hEM
    (lt_min (lt_min hEB (by norm_num)) (lt_min hEK (by positivity)))))
  refine ⟨U, hU, E, hE, B, hB, ?_⟩
  intro uIn hu V0 hV0 Ωb rb φb hSol hCtr ε he c' t vc I D r γ De Ωe re φe hID hSolE hCtrE hCone
  have hUCuts : U ≤ UR ∧ U ≤ UG ∧ U ≤ UM ∧ U ≤ UB := by simp [U, min_le_iff]
  have hECuts : E ≤ ER ∧ E ≤ EG ∧ E ≤ EM ∧ E ≤ min EB (1 / 20) ∧
      E ≤ EK ∧ E ≤ 1 / (8 * N) := by simp [E, min_le_iff]
  obtain ⟨hUR', hUG', hUM', hUB'⟩ := hUCuts
  obtain ⟨hER', hEG', hEM', hEB', hEK', hEN'⟩ := hECuts
  have cutU {Z : ℝ} (hZ : U ≤ Z) : uIn ∈ Ico (-Z) 0 := ⟨(neg_le_neg hZ).trans hu.1, hu.2⟩
  have cutE {Z : ℝ} (hZ : E ≤ Z) : ε ∈ Ioo 0 (min Z (eps1 uIn)) :=
    ⟨he.1, he.2.trans_le (min_le_min_right _ hZ)⟩
  have he16 : ε ≤ 1 / 16 := (he.2.le.trans (min_le_left _ _)).trans (hEM'.trans hEM16)
  have hcIndex : c ^ 2 = (2 * (n : ℝ) - 1) / (2 * (n : ℝ)) := Elem.b0c_sq_eq n hn
  obtain ⟨src, hSrc, hSrcIRaw, hSO, hSR, hSP, _, hSCtr, hRows⟩ :=
    HR c hcIndex uIn (cutU hUR') ε (cutE hER')
  have hSrcI : src.domainEps = I := hSrcIRaw
  have hEqBg := Prio12.rr64A_standingBackgroundNegative hn hΛ (cutU (hUG'.trans hUGs))
    hV0 hSol hCtr
  have hEqR : EqOn r (bgSourceRadius hn hΛ uIn) D := fun p hp => (hEqBg p hp).2.1
  obtain ⟨hIG, hGD, _, _, _, _⟩ :=
    HG uIn (cutU hUG') ε he.1 ((he.2.le.trans (min_le_left _ _)).trans hEG')
  have hSD : src.domain ⊆ D := by rw [hSrc, hK0]; exact hGD
  have hIS : I ⊆ src.domain := by rw [hSrc, hK0]; exact hIG
  have hSrcR : EqOn src.radius r src.domain := fun p hp => (hSR hp).trans (hEqR (hSD hp)).symm
  have hSrcO : EqOn src.OmegaSq (paperLapse n Ωb) src.domain :=
    fun p hp => (hSO hp).trans (hEqBg p (hSD hp)).1.symm
  have ht : t < 0 := uEps_neg he.1
  have htIn : uIn ≤ t := by
    have hp := src.coneEps t ⟨le_rfl, src.hab.le⟩
    rw [hSrcI] at hp
    exact hp.1
  have hSrcPhi : EqOn src.phi (φb ∘ toUV n) src.domain := by
    intro p hp
    have h := hSP hp
    simp only [show c / b0c n = 1 by exact div_self (b0Par_c_pos n hn).ne', one_mul] at h
    exact h.trans (hEqBg p (hSD hp)).2.2.symm
  have hSolI := Model2.isDoubleNullSolution_mono hSolE hID
    (show UniqueDiffOn ℝ I from hSrcI ▸ src.solutionEps.2.1)
  have hPositive (v : ℝ) (hv : v ∈ Icc t (vc t)) : 0 < partialV I src.radiusEps (t,v) := by
    rw [← hSrcI, src.dRadius_eq hv]
    exact src.dRadius_pos v hv
  have hShared := RrChainA.r63b4_prescribedRegionI_eq hΛ ht htIn src.hab
    hSolI (by simpa only [hSrcIRaw] using src.solutionEps) hCtrE
    (by simpa only [hSrcIRaw, t, cEps] using hSCtr)
    (fun v hv => by rw [(hCone v hv).1, src.radius_data v hv, hSrcR (src.cone v hv)])
    (fun v hv => by rw [(hCone v hv).2, src.scalar_data v hv, hSrcPhi (src.cone v hv)]; rfl)
    hPositive
  have hSharedR : EqOn re src.radiusEps I := fun p hp => (hShared p hp).2.1
  have hPaper := (B0ChainB.paperChart_solutionAndPartialV hn hu.2 hV0 hSol).1
  intro u huCurve p γe
  obtain ⟨hpI, hpD, hr0, hrU, hrv, hg0', hgLog'⟩ :=
    HM ε uIn he.1 ((he.2.le.trans (min_le_left _ _)).trans hEM') (cutU hUM') u huCurve
  have hu0 := huCurve.2.trans_lt ht
  have huAbs := abs_pos.mpr hu0.ne
  have hu1 : |u| ≤ 1 := by
    rw [abs_of_neg hu0]
    linarith only [huCurve.1, (cutU hUM').1, hUM1]
  have hcv : cEps c ε ≠ 0 :=
    mul_ne_zero (by linarith only [he16]) (b0Par_c_pos n hn).ne'
  have hv : vc u < 0 := vCurveEps_neg c Λ ε u hΛ hcv hu0
  have hpS : p ∈ src.domain := hIS hpI
  have hpSI : p ∈ src.domainEps := hSrcI.symm ▸ hpI
  have hslope : partialV src.domain src.radius p = partialV D r p := by
    rw [GarfProv.eqOn_partialV hSrcR hpS]
    exact Model2.partialV_subset hSD src.solution.2.1 hpS
      (hPaper.2.2.2.1.differentiableOn (by norm_num) p hpD)
  have heslope : partialV src.domainEps src.radiusEps p = partialV De re p := by
    rw [hSrcI, ← GarfProv.eqOn_partialV hSharedR hpI]
    exact Model2.partialV_subset hID hSolI.2.1 hpI
      (hSolE.2.2.2.1.differentiableOn (by norm_num) p (hID hpI))
  have hraw : partialV src.domainEps (radiusDifference src.radius src.radiusEps) p =
      partialV De re p - partialV D r p := by
    change partialV src.domainEps (fun q => src.radiusEps q - src.radius q) p = _
    rw [DoubleNull.partialV_sub (src.solutionEps.2.1 p hpSI)
      (src.solutionEps.2.2.2.1.differentiableOn (by norm_num) p hpSI)]
    · rw [heslope, Model2.partialV_subset (hSrcI ▸ hIS) src.solutionEps.2.1 hpSI
        (src.solution.2.2.2.1.differentiableOn (by norm_num) p hpS), hslope]
    · exact src.solution.2.2.2.1.differentiableOn (by norm_num) p hpS |>.mono (hSrcI ▸ hIS)
  have hγ : src.OmegaSq p / partialV src.domain src.radius p = γ p := by
    rw [hSrcO hpS, hslope]; rfl
  have hγe : src.OmegaEpsSq p / partialV src.domainEps src.radiusEps p = γe p := by
    rw [← (hShared p hpI).1, heslope]; rfl
  have hgEq : γ p = bondiGamma D (bgSourceLapse hn hΛ uIn) (bgSourceRadius hn hΛ uIn) p := by
    change paperLapse n Ωb p / partialV D r p =
      bgSourceLapse hn hΛ uIn p / partialV D (bgSourceRadius hn hΛ uIn) p
    rw [(hEqBg p hpD).1, GarfProv.eqOn_partialV hEqR hpD]
  have hcvSq : (cEps c ε)^2 ≤ 1 := by
    rw [cEps, mul_pow]
    have hP := mul_nonneg he.1.le (show 0 ≤ 2 - ε by linarith only [he16])
    have hh : (1 - ε)^2 ≤ 1 := by nlinarith only [hP]
    exact (mul_le_of_le_one_left (sq_nonneg c) hh).trans hq.2.1.le
  have hvLower : K * |u| ^ (3 : ℝ) ≤ |vc u| := by
    rw [abs_of_neg hv]
    change _ ≤ -vCurveEps c Λ ε u
    rw [epsilon_curve_monomial hcv, neg_neg]
    have hKle := HK ε he.1.le ((he.2.le.trans (min_le_left _ _)).trans hEK')
    exact mul_le_mul hKle
      (Real.rpow_le_rpow_of_exponent_ge huAbs hu1 (by linarith only [hcvSq]))
      (by positivity) (hK.le.trans hKle)
  -- A lower bound by the cubic power gives a bounded (I-e) weight.
  have hQuot : |u| / |vc u| ≤ K⁻¹ * |u| ^ (-2 : ℝ) := by
    apply (div_le_iff₀ (abs_pos.mpr hv.ne)).mpr
    calc
      _ = (K⁻¹ * |u| ^ (-2 : ℝ)) * (K * |u| ^ (3 : ℝ)) := by
        rw [mul_mul_mul_comm, inv_mul_cancel₀ hK.ne', one_mul, ← Real.rpow_add huAbs]
        norm_num
      _ ≤ _ := mul_le_mul_of_nonneg_left hvLower (by positivity)
  have hRadialWeight : (r p)^2 * (|u| / |vc u|)^a ≤ K⁻¹ ^ a := by
    have hRval : r p = bgSourceRadius hn hΛ uIn p := hEqR hpD
    calc
      _ ≤ |u| ^ (2 : ℕ) * (K⁻¹ * |u| ^ (-2 : ℝ)) ^ a := by
        rw [hRval]
        exact mul_le_mul (pow_le_pow_left₀ hr0 hrU _)
          (Real.rpow_le_rpow (by positivity) hQuot ha) (by positivity) (by positivity)
      _ = K⁻¹ ^ a * |u| ^ (2 - 2 * a) := by
        rw [Real.mul_rpow (by positivity : 0 ≤ K⁻¹) (by positivity), ← Real.rpow_mul huAbs.le,
          ← Real.rpow_two, ← mul_assoc, mul_comm (|u| ^ (2 : ℝ)) (K⁻¹ ^ a),
          mul_assoc, ← Real.rpow_add huAbs]
        congr 2
        ring
      _ ≤ _ := mul_le_of_le_one_right (by positivity)
        (Real.rpow_le_one huAbs.le hu1 (by linarith only [ha1]))
  obtain ⟨_, hId, hIe, _, hRadius⟩ := hRows p hpSI
  rw [hraw, hSrcR hpS, abs_div] at hIe
  have hDiff : |partialV De re p - partialV D r p| ≤ N * ε :=
    hIe.trans (calc
      _ = (A * ε) * ((r p)^2 * (|u| / |vc u|)^a) := by ring
      _ ≤ (A * ε) * (K⁻¹ ^ a) :=
        mul_le_mul_of_nonneg_left hRadialWeight (mul_nonneg hA.le he.1.le)
      _ = N * ε := by dsimp [N]; ring)
  have hvLow : 1 / 4 ≤ partialV D r p := by rwa [GarfProv.eqOn_partialV hEqR hpD]
  have hSmall : N * ε ≤ 1 / 8 := by
    have h := (he.2.le.trans (min_le_left _ _)).trans hEN'
    have hh := (le_div_iff₀ (by positivity : 0 < 8 * N)).mp h
    nlinarith only [hh]
  have hveLow : 1 / 8 ≤ partialV De re p := by
    have h := (abs_le.mp (hDiff.trans hSmall)).1
    linarith only [h, hvLow]
  have hvePos : 0 < partialV De re p := (by norm_num : (0 : ℝ) < 1 / 8).trans_le hveLow
  have hgePos : 0 < γe p := div_pos (hSolE.2.2.2.2.2.1 p (hID hpI)) hvePos
  have hgPos : 0 < γ p := hgEq.symm ▸ hg0'
  change |Real.log (src.OmegaEpsSq p / partialV src.domainEps src.radiusEps p) -
    (ε * (2 - ε) * Real.log 2 + (1 - ε)^2 *
      Real.log (src.OmegaSq p / partialV src.domain src.radius p))| ≤ _ at hId
  have hLogNorm : Real.log ((2 : ℝ) ^ (ε * (2 - ε)) * (γ p) ^ ((1 - ε)^2)) =
      ε * (2 - ε) * Real.log 2 + (1 - ε)^2 * Real.log (γ p) := by
    rw [Real.log_mul (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) _).ne'
      (Real.rpow_pos_of_pos hgPos _).ne', Real.log_rpow (by norm_num : (0 : ℝ) < 2),
      Real.log_rpow hgPos]
  rw [hγ, hγe, ← hLogNorm] at hId
  have hGammaDiff := firstStrip_bootstrap_matching_gamma he.1 (he16.trans (by norm_num))
    huAbs hu1 hA.le hExp (hgEq.symm ▸ hg0') hgePos hId (by rwa [hgEq])
  obtain ⟨_, hgLo, hgHi, _, _, hSlope, hNear, _⟩ :=
    HB uIn (cutU hUB') V0 hV0 Ωb rb φb hSol hCtr ε
      ⟨he.1, (he.2.le.trans (min_le_left _ _)).trans hEB'⟩ u huCurve
  have hGB : G ≤ B := by dsimp [B]; linarith only [hA, hH, hN]
  let w := |u| ^ (-(c ^ 2 * ((cEps c ε) ^ 2 + 1)))
  have hw : 0 ≤ w := Real.rpow_nonneg (abs_nonneg _) _
  have hgLo' : G⁻¹ * w ≤ γ p := by simpa only [w, c, p, vc, c', γ, D, r, Function.comp_def, neg_mul] using hgLo
  have hgHi' : γ p ≤ G * w := by simpa only [w, c, p, vc, c', γ, D, r, Function.comp_def, neg_mul] using hgHi
  have hell : 0 ≤ ell |u| := le_trans zero_le_one (one_le_ell huAbs hu1)
  refine ⟨⟨?_, ?_⟩, ⟨hSlope.1, hSlope.2.trans (by norm_num)⟩, ?_, ?_, hvePos, ?_, ?_⟩
  · exact (mul_le_mul_of_nonneg_right (inv_anti₀ hG hGB) hw).trans hgLo'
  · exact hgHi'.trans (mul_le_mul_of_nonneg_right hGB hw)
  · exact hNear.trans (mul_le_mul_of_nonneg_right hGB (by positivity))
  · rw [radiusDifference, ← hSharedR hpI, hSrcR hpS] at hRadius
    calc
      _ ≤ A * ε * (r p)^2 * |u| := hRadius
      _ ≤ B * ε * |u| ^ (3 : ℕ) := by
        have hh : A ≤ B := by dsimp [B]; linarith only [hG, hH, hN]
        rw [show |u| ^ (3 : ℕ) = |u| ^ (2 : ℕ) * |u| by ring, hEqR hpD]
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul (mul_le_mul_of_nonneg_right hh he.1.le)
            (pow_le_pow_left₀ hr0 hrU 2) (sq_nonneg _) (mul_nonneg hB.le he.1.le)) (abs_nonneg u)
  · exact hGammaDiff.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by dsimp [B]; linarith only [hG, hN]) he.1.le)
      hell)
  · calc
      _ ≤ |partialV De re p - partialV D r p| / (1 / 8) := by
        simpa only [div_eq_mul_inv, mul_comm] using GC3.abs_log_sub_log_le
          (by norm_num) hveLow ((by norm_num : (1 / 8 : ℝ) ≤ 1 / 4).trans hvLow)
      _ ≤ N * ε / (1 / 8) := div_le_div_of_nonneg_right hDiff (by norm_num)
      _ ≤ B * ε := by
        rw [show N * ε / (1 / 8) = (8 * N) * ε by ring]
        exact mul_le_mul_of_nonneg_right (by dsimp [B]; linarith only [hG, hA, hH]) he.1.le

/-- RR-64-B1 provides a first-strip development with the prescribed data
needed to transfer RR-63-C. The matching bounds and positivity then hold
on this same development with uniform constants and cutoffs. -/
theorem constructed_firstStrip_matching_and_models {n : ℕ} (hn : 4 ≤ n) {Λ : ℝ} (hΛ : Λ < 0) :
    ∃ U > 0, ∃ E > 0, ∃ B > 0, ∃ Cγ > 0, ∃ Cv > 0, ∃ Cr > 0,
    ∀ uIn ∈ Ico (-U) 0, ∀ V0 > 0, ∀ Ωb rb φb : ℝ × ℝ → ℝ,
      IsDoubleNullSolution 3 Λ (b0P n uIn V0) Ωb rb φb →
      HasCenterData (b0D uIn) (phiCenterLog (b0c n))
        (paperLapse n Ωb) (rb ∘ toUV n) (φb ∘ toUV n) →
    ∀ ε ∈ Ioo 0 (min E (eps1 uIn)),
      let c := b0c n
      let t := uEps ε
      let d := cEps c ε
      let S := RrChainC.firstStrip c Λ uIn ε
      let I := regionIEps uIn t c Λ ε
      let D := b0D uIn
      let r := rb ∘ toUV n
      let γ := Model2.renormLapse D (paperLapse n Ωb) r
      ∃ (De : Set (ℝ × ℝ)) (Ωe re φe : ℝ × ℝ → ℝ),
        S ⊆ De ∧ I ⊆ De ∧ IsDoubleNullSolution 3 Λ De Ωe re φe ∧
        HasCenterData I (phiCenterLog d) Ωe re φe ∧
        (∀ v ∈ Icc t (vCurve d Λ t), re (t,v) = r (t,v) ∧
          φe (t,v) = (1 - ε) * φb (toUV n (t,v))) ∧
        (∀ p ∈ S, 0 < re p ∧ 0 < partialV De re p) ∧
        (∀ p ∈ S,
          |Model2.renormLapse De Ωe re p / gammaA d Λ p - 1| ≤
            Cγ * |p.1| ^ (2 - alphaC d) ∧
          (∃ e, |e| ≤ Cv * |p.1| ^ (2 - alphaC d) ∧
            partialV De re p = dvRA d Λ p * (1 + e)) ∧
          |re p - |p.1| / 2| ≤ Cr * |p.1| ^ (d ^ 2 + 2)) ∧
        ∀ u ∈ Icc uIn t,
          let p := (u, vCurve d Λ u)
          let γe := Model2.renormLapse De Ωe re
          γ p ∈ Icc (B⁻¹ * |u| ^ (-(c ^ 2 * (d ^ 2 + 1))))
            (B * |u| ^ (-(c ^ 2 * (d ^ 2 + 1)))) ∧
          partialV D r p ∈ Icc (1 / 4 : ℝ) 1 ∧
          |r p - |u| / 2| ≤ B * (|u| ^ (3 : ℕ) + |u| ^ (c ^ 2 + 2)) ∧
          |re p - r p| ≤ B * ε * |u| ^ (3 : ℕ) ∧
          |Real.log (γe p / γ p)| ≤ B * ε * ell |u| ∧
          |Real.log (partialV De re p) - Real.log (partialV D r p)| ≤ B * ε := by
  obtain ⟨UM, hUM, EM, hEM, B, hB, HM⟩ := prescribed_matching_logSlope hn hΛ
  obtain ⟨UB, hUB, EB, hEB, hEB16, Cγ, hCγ, Cv, hCv, Cr, hCr, _, _, _, _, _, _, _, _, _, _, _, _, HB⟩ :=
    rr64B1_constructedSourceContract hn hΛ 0 le_rfl
  obtain ⟨UG, hUG, _, HG⟩ := epsilon_curve_sixth hn (b0Par_c_sq n hn) hΛ
  let U := min UM (min UB UG)
  let E := min EM EB
  refine ⟨U, lt_min hUM (lt_min hUB hUG), E, lt_min hEM hEB, B, hB, Cγ, hCγ, Cv, hCv, Cr, hCr, ?_⟩
  intro uIn hu V0 hV0 Ωb rb φb hSol hCtr ε he c t d S I D r γ
  have cutU {Z : ℝ} (hZ : U ≤ Z) : uIn ∈ Ico (-Z) 0 := ⟨(neg_le_neg hZ).trans hu.1, hu.2⟩
  have cutE {Z : ℝ} (hZ : E ≤ Z) : ε ∈ Ioo 0 (min Z (eps1 uIn)) :=
    ⟨he.1, he.2.trans_le (min_le_min_right _ hZ)⟩
  have heB := cutE (min_le_right EM EB)
  obtain ⟨_, _, _, _, _, _, dev, _, _, hID, hCI, hData, _, hSD, _, _, hRows, _⟩ :=
    HB uIn (cutU ((min_le_right UM _).trans (min_le_left UB UG))) V0 hV0 Ωb rb φb hSol hCtr ε heB
  have hData' (v : ℝ) (hv : v ∈ Icc t (vCurveEps c Λ ε t)) : (t,v) ∈ I := by
    have htIn : uIn ≤ t := by
      have hp : (t,t) ∈ dataM uIn t (vCurveEps c Λ ε t) :=
        Or.inr ⟨by simp, le_rfl, hv.1.trans hv.2⟩
      exact (dev.sub (dev.contains hp)).1
    exact ⟨htIn, le_rfl, hv.1, hv.2⟩
  have hCone : ∀ v ∈ Icc t (vCurveEps c Λ ε t), dev.radius (t,v) = r (t,v) ∧
      dev.scalar (t,v) = (1 - ε) * φb (toUV n (t,v)) :=
    fun v hv => hData v (hData' v hv)
  have hMatching := HM uIn (cutU (min_le_left _ _)) V0 hV0 Ωb rb φb hSol hCtr ε
    (cutE (min_le_left _ _)) dev.domain dev.lapse dev.radius dev.scalar hID dev.solution hCI hCone
  have hvc (x : ℝ) : vCurveEps c Λ ε x = vCurve d Λ x :=
    congrFun (Eps290.vCurveEps_eq_vCurve c Λ ε) x
  have he16 := heB.2.le.trans ((min_le_left _ _).trans hEB16)
  have ht := uEps_neg he.1
  have hd : 0 < d ^ 2 := by
    change 0 < ((1 - ε) * c) ^ 2
    exact sq_pos_of_ne_zero (mul_ne_zero (by linarith only [he16]) (b0Par_c_pos n hn).ne')
  have huG : |uIn| ≤ UG := by
    rw [abs_of_neg hu.2]
    exact neg_le.mp (cutU ((min_le_right UM _).trans (min_le_right UB UG))).1
  have hOff (p : ℝ × ℝ) (hp : p ∈ S) : p.1 < p.2 := by
    have huNeg := hp.1.2.1.trans_lt ht
    have hpCurve : vCurveEps c Λ ε p.1 ≤ p.2 := hp.1.2.2.1
    have hSize := HG ε uIn p.1 he.1 he16 huG ⟨hp.1.1, hp.1.2.1⟩
    exact lt_of_lt_of_le (calc
      p.1 < -(|p.1| / 6) := by rw [abs_of_neg huNeg]; linarith
      _ ≤ vCurveEps c Λ ε p.1 := (neg_le_neg hSize).trans (neg_abs_le _)) hpCurve
  have hPos (p : ℝ × ℝ) (hp : p ∈ S) : 0 < dev.radius p :=
    dev.positive p (hSD hp) (hOff p hp).ne
  refine ⟨dev.domain, dev.lapse, dev.radius, dev.scalar, hSD, hID, dev.solution,
    hCI, ?_, ?_, fun p hp => ⟨(hRows p hp).2.2.1, (hRows p hp).2.2.2.1,
      (hRows p hp).2.2.2.2.1⟩, ?_⟩
  · intro v hv
    exact hCone v ⟨hv.1, (hvc t).symm ▸ hv.2⟩
  · intro p hp
    let b := uCurve d Λ p.2
    have hPast : IsBPast S S := ⟨subset_rfl, fun _ _ _ hq _ => hq⟩
    have hSub := segmentInPast (d := d) rfl hd hΛ he.1 hPast hp
    have hv := (sourceStrip he.1 hp).2.1
    have hvNeg : p.2 < 0 := by
      have hh : p.2 ≤ vCurveEps c Λ ε t := hp.2
      exact hh.trans_lt (vCurveEps_neg c Λ ε t hΛ (sq_pos_iff.mp hd) ht)
    have hstart : vCurve d Λ p.1 ≤ p.2 := by rw [← hvc p.1]; exact hp.1.2.2.1
    have hab : p.1 ≤ b := (o2Mj_curveOrder hd hΛ hv hvNeg).mp hstart
    have hbCurve : vCurve d Λ b = p.2 := Riid288.vCurve_uCurve hd hΛ hvNeg
    have hbNeg : b < 0 := Riixi300.xi_uCurve_neg_of_neg (sq_pos_iff.mp hd) hΛ hvNeg
    have hLine (s : ℝ) (hs : s ∈ Icc p.1 b) : (s,p.2) ∈ S :=
      hSub ⟨hs.1, hs.2, (o2Mj_curveOrder hd hΛ (hs.2.trans_lt hbNeg) hvNeg).mpr hs.2, le_rfl⟩
    have hb := hLine b ⟨hab, le_rfl⟩
    have hIn : b ∈ Icc uIn t := ⟨hb.1.1, hb.1.2.1⟩
    have hEnd := (hMatching b hIn).2.2.2.2.1
    have hEndPos : 0 < partialV dev.domain dev.radius (b, p.2) :=
      ((hvc b).trans hbCurve) ▸ hEnd
    have hAnti := RrChainC.rr64bW_radiusDerivativeAntitone dev.solution hΛ
      (fun s hs => hSD (hLine s hs)) (fun s hs => (hPos _ (hLine s hs)).le)
    exact ⟨hPos p hp, hEndPos.trans_le (hAnti ⟨le_rfl,hab⟩ ⟨hab,le_rfl⟩ hab)⟩
  · intro u huu
    obtain ⟨h₁, h₂, h₃, h₄, _, h₅, h₆⟩ := hMatching u huu
    rw [← hvc u]
    exact ⟨h₁, h₂, h₃, h₄, h₅, h₆⟩

/- The matching rows alone, for callers that do not need the bulk model errors. -/
theorem constructed_firstStrip_matching {n : ℕ} (hn : 4 ≤ n) {Λ : ℝ} (hΛ : Λ < 0) :
    ∃ U > 0, ∃ E > 0, ∃ B > 0,
    ∀ uIn ∈ Ico (-U) 0, ∀ V0 > 0, ∀ Ωb rb φb : ℝ × ℝ → ℝ,
      IsDoubleNullSolution 3 Λ (b0P n uIn V0) Ωb rb φb →
      HasCenterData (b0D uIn) (phiCenterLog (b0c n))
        (paperLapse n Ωb) (rb ∘ toUV n) (φb ∘ toUV n) →
    ∀ ε ∈ Ioo 0 (min E (eps1 uIn)),
      let c := b0c n
      let t := uEps ε
      let d := cEps c ε
      let S := RrChainC.firstStrip c Λ uIn ε
      let I := regionIEps uIn t c Λ ε
      let D := b0D uIn
      let r := rb ∘ toUV n
      let γ := Model2.renormLapse D (paperLapse n Ωb) r
      ∃ (De : Set (ℝ × ℝ)) (Ωe re φe : ℝ × ℝ → ℝ),
        S ⊆ De ∧ I ⊆ De ∧ IsDoubleNullSolution 3 Λ De Ωe re φe ∧
        HasCenterData I (phiCenterLog d) Ωe re φe ∧
        (∀ v ∈ Icc t (vCurve d Λ t), re (t,v) = r (t,v) ∧
          φe (t,v) = (1 - ε) * φb (toUV n (t,v))) ∧
        (∀ p ∈ S, 0 < re p ∧ 0 < partialV De re p) ∧
        ∀ u ∈ Icc uIn t,
          let p := (u, vCurve d Λ u)
          let γe := Model2.renormLapse De Ωe re
          γ p ∈ Icc (B⁻¹ * |u| ^ (-(c ^ 2 * (d ^ 2 + 1))))
            (B * |u| ^ (-(c ^ 2 * (d ^ 2 + 1)))) ∧
          partialV D r p ∈ Icc (1 / 4 : ℝ) 1 ∧
          |r p - |u| / 2| ≤ B * (|u| ^ (3 : ℕ) + |u| ^ (c ^ 2 + 2)) ∧
          |re p - r p| ≤ B * ε * |u| ^ (3 : ℕ) ∧
          |Real.log (γe p / γ p)| ≤ B * ε * ell |u| ∧
          |Real.log (partialV De re p) - Real.log (partialV D r p)| ≤ B * ε := by
  obtain ⟨U, hU, E, hE, B, hB, _, _, _, _, _, _, H⟩ :=
    constructed_firstStrip_matching_and_models hn hΛ
  refine ⟨U, hU, E, hE, B, hB, ?_⟩
  intro uIn hu V0 hV0 Ωb rb φb hSol hCtr ε he c t d S I D r γ
  obtain ⟨De, Ωe, re, φe, hS, hI, hSolE, hCI, hEnd, hPos, _, hMatching⟩ :=
    H uIn hu V0 hV0 Ωb rb φb hSol hCtr ε he
  exact ⟨De, Ωe, re, φe, hS, hI, hSolE, hCI, hEnd, hPos, hMatching⟩

end CriticalCollapse.Cond.O2M2
