module

public import CriticalCollapse.Proofs.RrChainB.I2FullCoverage
public import CriticalCollapse.Proofs.RrChainA.ClippedMixedData

@[expose] public section
namespace CriticalCollapse.RrChainB
open Set DoubleNull NCData GammaCe Ri211 RiEps Elem

/-- RR-63-C and RR-63-DC2-I2, background chart identity
(P63-65-RERUNS §2.4 and U9-BG): the source z-minus-one coefficient
is exactly the coefficient divided by four used by the verified estimates. -/
theorem rr63Dc2I2_enlargedCoefficient (c L : ℝ) :
    (4:ℝ)^(zC c-1)*|L|^(1/c^2) = curveCoeffEps c L 0/4 := by
  unfold curveCoeffEps zEps cEps zC
  simp only [sub_zero,one_mul]
  simp only [Real.rpow_eq_pow]
  rw [Real.rpow_sub (by norm_num : (0:ℝ) < 4),Real.rpow_one]
  ring

/-- RR-63-C and RR-63-DC2-I2, actual source realization
(RR-63B-STEPS L161–165 and RR-63A-CLOSE §3): construct the mixed
data from the selected background, develop them maximally,
prove complete Region I coverage, and restrict to the exact prescribed
domain. No source-family, coverage, lapse or named predecessor premise
is added. Both signs of c use the same source cutoffs. -/
theorem rr63Dc2I2_constructedSourceData {n : ℕ} {L theta : ℝ}
    (hn : 4 ≤ n) (hL : L < 0) (ht : theta ∈ Ioc (0:ℝ) (1/(40*(n:ℝ)))) :
    ∃ U > 0, U ≤ 1/2 ∧ ∃ e > 0, e ≤ 1/16 ∧
      ∀ c : ℝ, c^2 = (2*(n:ℝ)-1)/(2*(n:ℝ)) →
      ∀ uIn ∈ Ico (-U) (0:ℝ),
      ∀ eps ∈ Ioo (0:ℝ) (min e (eps1 uIn)),
      ∃ S : NonCollapsingSolutionData (uEps eps) (vCurveEps c L eps (uEps eps)) eps L,
        S.domain = regionK (c^2) (curveCoeffEps c L 0/4) uIn ∧
        S.domainEps = regionIEps uIn (uEps eps) c L eps ∧
        EqOn S.OmegaSq (MiscBGB.bgSourceLapse hn hL uIn) S.domain ∧
        EqOn S.radius (MiscBGB.bgSourceRadius hn hL uIn) S.domain ∧
        EqOn S.phi (fun p => (c/b0c n)*MiscBGB.bgSourceScalar hn hL uIn p) S.domain ∧
        HasCenterData S.domain (phiCenterLog c) S.OmegaSq S.radius S.phi ∧
        HasCenterData S.domainEps (phiCenterLog ((1-eps)*c)) S.OmegaEpsSq S.radiusEps S.phiEps := by
  obtain ⟨UC,hUC,hUC1,eC,heC,heC16,HC⟩ := rr63Dc2I2_fullCoverageFromSourceData hn hL ht
  obtain ⟨UM,hUM,eM,heM,_,HM⟩ := RrChainA.r63b3_sourceMixedData hn hL
  obtain ⟨_,_,_,_,UR,hUR,_,_,_,_,eR,heR,_,_,HR⟩ :=
    RrChainA.rr63a_source (eta := 1) hn hL one_pos
  let U := min UC (min UM UR)
  let e := min eC (min eM eR)
  refine ⟨U,lt_min hUC (lt_min hUM hUR),(min_le_left _ _).trans hUC1,
    e,lt_min heC (lt_min heM heR),(min_le_left _ _).trans heC16,?_⟩
  intro c hc uIn hu eps heps
  have huC : uIn ∈ Ico (-UC) 0 := ⟨(neg_le_neg (min_le_left _ _)).trans hu.1,hu.2⟩
  have hAbs : |uIn| ≤ U := by rw [abs_of_neg hu.2]; linarith only [hu.1]
  have hAbsM : |uIn| ≤ UM := hAbs.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hAbsR : |uIn| ≤ UR := hAbs.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hU1 : U ≤ 1/2 := (min_le_left _ _).trans hUC1
  have hua : uIn < uEps eps := ((bn01_between_iff hu.2
    (by linarith only [hu.1,hU1]) heps.1).mpr (heps.2.trans_le (min_le_right _ _))).1
  have heC' : eps ∈ Ioo 0 (min eC (eps1 uIn)) :=
    ⟨heps.1,lt_min (heps.2.trans_le ((min_le_left _ _).trans (min_le_left _ _)))
      (heps.2.trans_le (min_le_right _ _))⟩
  have heM' : eps < eM := heps.2.trans_le
    ((min_le_left _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have heR' : eps < eR := heps.2.trans_le
    ((min_le_left _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  let a := uEps eps
  let b := vCurveEps c L eps a
  let E := regionK (c^2) ((4:ℝ)^(zC c-1)*|L|^(1/c^2)) uIn
  let BG := regionK (c^2) (curveCoeffEps c L 0/4) uIn
  obtain ⟨⟨hDE,OB,rB,phiB,hSB,hDB,hOB,hrB,hphiB⟩,_⟩ :=
    HR c hc uIn hu.2 hAbsR eps heps.1 heR' hua
  have hEB : E = BG := by dsimp only [E,BG]; rw [rr63Dc2I2_enlargedCoefficient]
  change (∀ k : ℕ, 2 ≤ k → IsDoubleNullSolution k L E OB rB phiB) at hSB
  change HasCenterData E (phiCenterLog c) OB rB phiB at hDB
  rw [hEB] at hSB hDB
  rw [rr63Dc2I2_enlargedCoefficient c L] at hOB hrB hphiB hDE
  obtain ⟨hP1,O0,r0,phi0,XL,hS0,hD0,htr0,hO0,hr0,hphi0,hXL0,
    eta,heta,Od,rd,fd,hmix⟩ := HM c hc uIn hu.2 hAbsM eps heps.1 heM' hua
  have hB0 : regionK (c^2) (curveCoeffEps c L 0) uIn ⊆ BG := by
    intro p hp
    have hcoef := RrChainA.rrP_curveCoefficient_pos (c := c) (eps := 0) hL
    exact ⟨hp.1,hp.2.1,hp.2.2.1,hp.2.2.2.trans (neg_le_neg
      (mul_le_mul_of_nonneg_right (by linarith only [hcoef] : curveCoeffEps c L 0/4 ≤ curveCoeffEps c L 0)
        (Real.rpow_nonneg (abs_nonneg p.1) _)))⟩
  have htr (v : ℝ) (hv : v ∈ Icc a b) : (a,v) ∈ BG ∧
      (XL v).1 = rB (a,v) ∧ (XL v).2.2 = (1-eps)*phiB (a,v) := by
    have h0 := htr0 v hv
    have hB := hB0 h0.1
    refine ⟨hB,?_,?_⟩
    · exact h0.2.2.1.trans ((hr0 h0.1).trans (hrB hB).symm)
    · rw [h0.2.2.2,(hphi0 h0.1).trans (hphiB hB).symm]
  have hab : a < b := by linarith only [hmix.eta_right,hmix.eta_pos]
  obtain ⟨m,hmax,_⟩ := Rm267.gtContM_of_data hL hmix
  have hcov := HC c hc uIn huC eps heC' OB rB phiB (hSB 3 (by norm_num)) hDB
    b le_rfl hab XL htr hmix m hmax
  have hm := rr63Dc2I2_mixedFullCentre hL (uEps_neg heps.1) hmix m hmax
  have hce : cEps c eps ≠ 0 := by
    have he16 : eps ≤ 1/16 := heC'.2.le.trans ((min_le_left _ _).trans heC16)
    obtain ⟨hc0,hc1⟩ := RrChainA.rrP_sourceParameterBounds hn hc
    exact sq_pos_iff.mp (by
      linarith only [(Rrx294.rrP_parameterShifts hc0 hc1 heps.1.le he16).2.2.2.1])
  have hcone (v : ℝ) (hv : v ∈ Icc a b) : (a,v) ∈ BG ∧ 0 < partialV BG rB (a,v) :=
    ⟨(htr v hv).1,by
      have H := Prio7.rr63B_backgroundOutgoingLower
        (div_pos (RrChainA.rrP_curveCoefficient_pos hL) (by norm_num)) hL.le
        (hSB 3 (by norm_num)) hDB (a,v) (htr v hv).1
      linarith only [H]⟩
  obtain ⟨S,hS,hSE,hO,hr,hphi,_,_,_,hcB,hcE⟩ :=
    rr63Dc2I2_restrictMixedSlice hua (uEps_neg heps.1) hL hce rfl hab le_rfl
      (hSB 3 (by norm_num)) hDB hcone (fun v hv => (htr v hv).2) m hm hcov
  refine ⟨S,hS,hSE,?_,?_,?_,hcB,hcE⟩
  · simpa only [hS,hO] using hOB
  · simpa only [hS,hr] using hrB
  · simpa only [hS,hphi] using hphiB

end CriticalCollapse.RrChainB
