module

public import CriticalCollapse.Proofs.BnChainB.RegionIIncomingBondi
public import CriticalCollapse.Proofs.BnChainB.RegionalBondiSlices
public import CriticalCollapse.Proofs.EpsChainB.RegionIIncomingOnPrescribedRegion
import CriticalCollapse.Proofs.RrChainC.WeightGeometry

@[expose] public section

namespace CriticalCollapse.Cond

open Set Function B0 BnChainA BnChainB DoubleNull Elem GammaCe Geom MiscBGB NCData
  Ri211 RiEps RrChainA RrChainB Rrx294

/-- The RIE-BC3 bound on the prescribed physical cone. Region I uniqueness
identifies the reference scalar and radius at every incoming label, so the
within-interval derivatives use the retained inverse even at the two ends. -/
theorem COV_NEGFAM_regionI_size {n : ℕ} {Λ : ℝ} (hn : 4 ≤ n) (hΛ : Λ < 0) :
    ∃ U > 0, ∃ cap > 0, ∀ u ∈ Ico (-U) (0 : ℝ), ∃ C > 0,
    ∀ Ωb rb φb : ℝ × ℝ → ℝ,
    IsDoubleNullSolution 3 Λ (b0D u) Ωb rb φb →
    HasCenterData (b0D u) (phiCenterLog (b0c n)) Ωb rb φb →
    ∀ ε ∈ Ioo 0 (min cap (eps1 u)),
    let c := b0c n
    let t := uEps ε
    let z := vCurveEps c Λ ε u
    let P := kM u t (epsilonSeam c Λ ε)
    ∀ (Ω r φ : ℝ × ℝ → ℝ) (X : ℝ), u < z → z ≤ X →
    IsDoubleNullSolution 3 Λ P Ω r φ →
    HasCenterData P (phiCenterLog (cEps c ε)) Ω r φ →
    (∀ v ∈ Icc t (epsilonSeam c Λ ε), r (t,v) = rb (t,v) ∧ φ (t,v) = (1-ε)*φb (t,v)) →
    StrictMonoOn (fun v => r (u,v)) (Icc u X) →
    ContDiffOn ℝ 3 (coneDatum u u X r φ) (Icc 0 (r (u,X))) →
    let I := Icc 0 (r (u,z))
    ∀ j ≤ 3, ∀ ρ ∈ I, |iteratedDerivWithin j (coneDatum u u X r φ) I ρ| ≤ C := by
  obtain ⟨US,hUS,Hs⟩ := bn05d_regionI_incoming_bondi hn hΛ
  obtain ⟨_,_,UF,hUF,eF,heF,HF⟩ :=
    rr63F_constructedSourceContract hn hΛ (eta := 1) ⟨one_pos,le_rfl⟩
  let U := min US (min UF (bgSourceCutoff hn hΛ))
  refine ⟨U,lt_min hUS.1 (lt_min hUF (bgSourceCutoff_pos hn hΛ)),
    min eF (1/16),lt_min heF (by norm_num),?_⟩
  intro u hu
  have hu' {v : ℝ} (h : U ≤ v) : u ∈ Ico (-v) 0 := ⟨(neg_le_neg h).trans hu.1,hu.2⟩
  obtain ⟨C,hC,bounds⟩ := Hs u (hu' (min_le_left _ _))
  obtain ⟨_,_,source⟩ := HF u (hu' ((min_le_right _ _).trans (min_le_left _ _)))
  refine ⟨C,hC,?_⟩
  intro Ωb rb φb hBg hAxis ε he c t z P Ω r φ X huz hzX hsP hcP hTop hm hReg I
  have heF' := he.2.trans_le (min_le_min_right (eps1 u) (min_le_left eF (1/16)))
  have he16 := he.2.trans_le (min_le_min_right (eps1 u) (min_le_right eF (1/16)))
  obtain ⟨S,hD,hG,_,hr,hφ,hCb,hCe,_⟩ := source c (b0c_sq_eq n hn) ε ⟨he.1,heF'⟩
  have hBound := (bounds c (b0c_sq_eq n hn) ε ⟨he.1,he16⟩ S hD hG hCb hCe).2.2.2
  have hRef := bnasm_regionI_background_agreement hn hΛ
    (hu' ((min_le_right _ _).trans (min_le_right _ _))) hBg hAxis
  have hSub : S.domain ⊆ b0D u := by
    rw [hD]
    intro p hp
    exact ⟨hp.1,hp.2.2.1,hp.2.2.2.trans_lt (neg_lt_zero.mpr
      (mul_pos (div_pos (rrP_curveCoefficient_pos (c := c) (eps := 0) hΛ) (by norm_num))
        (Real.rpow_pos_of_pos (abs_pos.mpr hp.2.1.ne) _)))⟩
  let G := regionIEps u t c Λ ε
  change S.domainEps = G at hG
  have hce : cEps c ε ≠ 0 := mul_ne_zero
    (by have heSmall := he16.trans_le (min_le_left _ _); linarith)
    (b0Par_c_pos n hn).ne'
  have hGP : G ⊆ P := fun p hp => ⟨hp.1,hp.2.1,hp.2.2.1,hp.2.2.2.trans
    ((RrChainC.rr64bW_curveStrictMono hΛ hce).monotoneOn
      (hp.2.1.trans (uEps_neg he.1).le) (uEps_neg he.1).le hp.2.1)⟩
  have hUD : UniqueDiffOn ℝ G := hG ▸ S.solutionEps.2.1
  have hs := Model2.isDoubleNullSolution_mono hsP hGP hUD
  have hc := LocRi191.hasCenterData_restrict (LocRi191.gtContU_solution_two hsP) hcP hGP hUD
  have hPair (v : ℝ) (hv : v ∈ Icc t (epsilonSeam c Λ ε)) :
      r (t,v) = S.radiusEps (t,v) ∧ φ (t,v) = S.phiEps (t,v) := by
    have hp := S.cone v hv
    have h := hRef (t,v) (hSub hp)
    have hpφ : S.phi (t,v) = bgSourceScalar hn hΛ u (t,v) := by
      simpa only [show c / b0c n = 1 from div_self (b0Par_c_pos n hn).ne',one_mul] using hφ hp
    rw [S.radius_data v hv,S.scalar_data v hv,hr hp,hpφ,← h.2.1,← h.2.2]
    exact hTop v hv
  have hAxisPoint := hG ▸ S.coneEps t ⟨le_rfl,S.hab.le⟩
  have hSame := r63b4_prescribedRegionI_eq hΛ (uEps_neg he.1) hAxisPoint.1 S.hab
    hs (show IsDoubleNullSolution 3 Λ G _ _ _ from hG ▸ S.solutionEps) hc
    (show HasCenterData G (phiCenterLog (cEps c ε)) _ _ _ from hG ▸ hCe)
    (fun v hv => (hPair v hv).1) (fun v hv => (hPair v hv).2)
    (fun v hv => by change 0 < partialV G _ (t,v); rw [← hG,S.dRadius_eq hv]; exact S.dRadius_pos v hv)
  have hLine (v : ℝ) (hv : v ∈ Icc u z) : (u,v) ∈ G := ⟨le_rfl,hAxisPoint.1,hv⟩
  have hFields (v : ℝ) (hv : v ∈ Icc u z) :=
    (hSame (u,v) (hLine v hv)).2
  have hSlice : BondiConv2.fixedUSlice S.domainEps u = Icc u z := by
    rw [hG]
    exact Set.ext fun v => ⟨fun hp => ⟨hp.2.2.1,hp.2.2.2⟩,hLine v⟩
  have hmL := hm.mono (Icc_subset_Icc_right hzX)
  have hmono : StrictMonoOn (fun v => S.radiusEps (u,v)) (Icc u z) :=
    fun v hv w hw hvw => by simpa only [(hFields v hv).1,(hFields w hw).1] using hmL hv hw hvw
  have hCont : ContinuousOn (fun v => S.radiusEps (u,v)) (Icc u z) := S.solutionEps.2.2.2.1.continuousOn.comp
    (continuousOn_const.prodMk continuousOn_id) (fun v hv => hG.symm ▸ hLine v hv)
  have hZero := (hc.1 (u,u) (hLine u ⟨le_rfl,huz.le⟩)).2.mpr rfl
  have hJ := bn05_regional_bondi_jets (chart := id) (u := u) (r := r) (φ := φ)
    (huz.trans_le hzX) huz hSlice hmono hCont hm (Icc_subset_Icc_right hzX)
    (fun v hv => ⟨(hFields v hv).1.symm,(hFields v hv).2.symm⟩)
    (show ContDiffOn ℝ 3 _ (Icc (r (u,u)) (r (u,X))) from hZero.symm ▸ hReg)
  obtain ⟨hImage,_,hJets⟩ := hJ
  rw [← (hFields u ⟨le_rfl,huz.le⟩).1,← (hFields z ⟨huz.le,le_rfl⟩).1,hZero] at hImage
  rw [hImage,hZero] at hJets
  rw [hImage] at hBound
  have hRz : 0 < r (u,z) := hZero ▸ hmL ⟨le_rfl,huz.le⟩ ⟨huz.le,le_rfl⟩ huz
  have hEnd := hm.monotoneOn ⟨huz.le,hzX⟩ ⟨(huz.trans_le hzX).le,le_rfl⟩ hzX
  intro j hj ρ hρ
  have h := hBound j hj ρ hρ
  rw [hJets j hj ρ hρ] at h
  change |iteratedDerivWithin j _ (Icc 0 (r (u,z))) ρ| ≤ C
  simp only [iteratedDerivWithin_eq_iteratedFDerivWithin] at h ⊢
  rw [iteratedFDerivWithin_subset (Icc_subset_Icc_right hEnd) (uniqueDiffOn_Icc hRz)
    (uniqueDiffOn_Icc (hRz.trans_le hEnd)) (hReg.of_le (by exact_mod_cast hj)) hρ]
  exact h

end CriticalCollapse.Cond
