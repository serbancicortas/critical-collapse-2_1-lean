module

public import CriticalCollapse.Proofs.Prio12.FirstStripStandingCurve
public import CriticalCollapse.Proofs.RiEps.BondiFieldBridge

@[expose] public section

namespace CriticalCollapse.RrChainC

open Set B0 B0x287 Elem NCData Rrx294

/-- RR-64-B1 continuation. The compact prescribed Region I has the
physical lower radius bound and a finite lapse majorant. The lower
bound transfers from the clipped bootstrap through the source
characteristic uniqueness theorem. -/
theorem rr64b1_prescribedRegionIBounds {n : ℕ} {Λ : ℝ} (hn : 4 ≤ n) (hΛ : Λ < 0) :
    ∃ U > 0, ∃ e > 0,
    ∀ uIn ∈ Ico (-U) 0, ∀ V0 > 0,
    ∀ Ωb rb φb : ℝ × ℝ → ℝ,
      IsDoubleNullSolution 3 Λ (b0P n uIn V0) Ωb rb φb →
      HasCenterData (b0D uIn) (phiCenterLog (b0c n))
        (paperLapse n Ωb) (fun p => rb (toUV n p)) (fun p => φb (toUV n p)) →
    ∀ eps ∈ Ioo (0 : ℝ) (min e (eps1 uIn)),
      let t := uEps eps
      let c := b0c n
      let d := cEps c eps
      let I := regionIEps uIn t c Λ eps
      ∀ Ω r φ : ℝ × ℝ → ℝ,
        IsDoubleNullSolution 3 Λ I Ω r φ → HasCenterData I (phiCenterLog d) Ω r φ →
        (∀ v, (t,v) ∈ I →
          r (t,v) = rb (toUV n (t,v)) ∧ φ (t,v) = (1-eps)*φb (toUV n (t,v))) →
        ∃ M, ∀ p ∈ I, (p.2-p.1)/4 ≤ r p ∧ Ω p ≤ M := by
  obtain ⟨_,_,UB,hUB,eB,heB,_,HB⟩ := RrChainA.r63b3_source hn hΛ
  obtain ⟨UO,hUO,HO⟩ := RiEps.epsilonRegion_uniform_order hn hΛ
  let U := min UB (min UO (MiscBGB.bgSourceCutoff hn hΛ))
  let e := min eB (1/16)
  refine ⟨U,lt_min hUB (lt_min hUO.1 (MiscBGB.bgSourceCutoff_pos hn hΛ)),
    e,lt_min heB (by norm_num),?_⟩
  intro uIn hu V0 hV0 Ωb rb φb hSb hCb eps he t c d I Ω r φ hS hC hTrace
  have hc := b0c_sq_eq n hn
  have hc0 := (b0Par_c_pos n hn).ne'
  have heO : eps ∈ Ioo (0:ℝ) (min (1/16) (eps1 uIn)) :=
    ⟨he.1,he.2.trans_le (min_le_min (min_le_right _ _) le_rfl)⟩
  have he16 := heO.2.le.trans (min_le_left _ _)
  have huO : uIn ∈ Ico (-UO) 0 :=
    ⟨(neg_le_neg ((min_le_right _ _).trans (min_le_left _ _))).trans hu.1,hu.2⟩
  have huB : |uIn| ≤ UB := by
    rw [abs_of_neg hu.2]
    exact (neg_le.mp hu.1).trans (min_le_left _ _)
  have huBg : uIn ∈ Ico (-(MiscBGB.bgSourceCutoff hn hΛ)) 0 :=
    ⟨(neg_le_neg ((min_le_right _ _).trans (min_le_right _ _))).trans hu.1,hu.2⟩
  obtain ⟨hIn,hWidth,_⟩ := HO c hc uIn huO eps heO
  have ht := uEps_neg he.1
  have hd : d ≠ 0 := mul_ne_zero (by linarith only [he16]) hc0
  let top := vCurveEps c Λ eps t
  have htop : top < 0 := vCurveEps_neg c Λ eps t hΛ hd ht
  have hWide : t < top := hWidth t ⟨hIn.le,le_rfl⟩
  obtain ⟨Ω₀,r₀,φ₀,hS₀,hC₀,hTrace₀,hEst₀⟩ :=
    HB c hc uIn hu.2 huB eps he.1 (he.2.trans_le ((min_le_left _ _).trans (min_le_left _ _))) hIn
  have hBg := Prio12.rr64A_standingBackgroundNegative hn hΛ huBg hV0 hSb hCb
  have hCone (v : ℝ) (hv : v ∈ Icc t top) : (t,v) ∈ I := ⟨hIn.le,le_rfl,hv.1,hv.2⟩
  have hEq := Prio12.rr64A_regionIPrescribedUniqueness hΛ ht hIn.le hWide hS hS₀ hC hC₀
    (fun v hv => (hTrace v (hCone v hv)).1.trans
      ((hBg (t,v) ⟨hIn.le,hv.1,hv.2.trans_lt htop⟩).2.1.trans
        (hTrace₀ v (hCone v hv)).1.symm))
    (fun v hv => by
      rw [(hTrace v (hCone v hv)).2,
        (hBg (t,v) ⟨hIn.le,hv.1,hv.2.trans_lt htop⟩).2.2,
        (hTrace₀ v (hCone v hv)).2]
      simp only [show c = b0c n from rfl,div_self hc0,one_mul]
      rfl)
    (fun v hv => lt_of_lt_of_le (by norm_num) (hEst₀ (t,v) (hCone v hv)).2.2.2.1)
  have hI : IsCompact I := (RiEps.epsilonRegion_compact_slices uIn t c Λ eps).1
  obtain ⟨pmax,_,hMax⟩ :=
    hI.exists_isMaxOn ⟨(t,t),hCone t ⟨le_rfl,hWide.le⟩⟩ hS.2.2.1.continuousOn
  exact ⟨Ω pmax, fun p hp =>
    ⟨(hEq p hp).2.1.symm ▸ (hEst₀ p hp).2.2.2.2.2.1,hMax hp⟩⟩

end CriticalCollapse.RrChainC
