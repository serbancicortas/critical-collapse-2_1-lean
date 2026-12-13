module

public import CriticalCollapse.Proofs.RrChainB.I2ConstructedData
public import CriticalCollapse.Proofs.Prio12.BackgroundConeIdentification

@[expose] public section
namespace CriticalCollapse.RrChainB
open Set DoubleNull NCData Elem B0 B0x287 Gcc258 LocRi191 Geom Ri211 RiEps GammaCe

/-- Graph node RR-64-B1 (RR-64-B §3.2, GT-CONT §2.9): the maximal
development of the actual prescribed mixed datum already covers the
clipped Region I, with its centre and original background cone traces. -/
theorem rr64B1_prescribedSeed {n : ℕ} {Λ : ℝ} (hn : 4 ≤ n) (hΛ : Λ < 0) :
    ∃ U > 0, ∃ e > 0,
      ∀ uIn ∈ Ico (-U) 0, ∀ V0 > 0,
      ∀ Ωb rb φb : ℝ × ℝ → ℝ,
        IsDoubleNullSolution 3 Λ (b0P n uIn V0) Ωb rb φb →
        HasCenterData (b0D uIn) (phiCenterLog (b0c n)) (paperLapse n Ωb)
          (fun p => rb (toUV n p)) (fun p => φb (toUV n p)) →
      ∀ eps ∈ Ioo (0:ℝ) (min e (eps1 uIn)),
      let c := b0c n
      let t := uEps eps
      let X := vCurveEps c Λ eps t
      let I := regionIEps uIn t c Λ eps
      let a₀ := phiCenterLog (cEps c eps)
      uIn < t ∧
      ∃ (η : ℝ) (XL : ℝ → ℝ × ℝ × ℝ) (Ωm rm φm : ℝ × ℝ → ℝ),
        MixedData 3 Λ uIn t X η a₀ XL Ωm rm φm ∧
        ∃ dev : BackwardDevelopment 3 Λ (kM uIn t X) (dataM uIn t X)
          centerLine a₀ (fun p => Real.exp (mixedDatum t a₀ XL p).2.1)
          (fun p => (mixedDatum t a₀ XL p).1) (fun p => (mixedDatum t a₀ XL p).2.2),
          IsMaximalBackwardDevelopment dev ∧
          UniqueDiffOn ℝ I ∧ I ⊆ dev.domain ∧
          HasCenterData I a₀ dev.lapse dev.radius dev.scalar ∧
          (∀ v, (t,v) ∈ I →
            dev.radius (t,v) = rb (toUV n (t,v)) ∧
            dev.scalar (t,v) = (1-eps)*φb (toUV n (t,v))) := by
  have hnR : 4 ≤ (n:ℝ) := by exact_mod_cast hn
  have hθ : 1/(40*(n:ℝ)) ∈ Ioc (0:ℝ) (1/(40*(n:ℝ))) :=
    ⟨by positivity,le_rfl⟩
  obtain ⟨UC,hUC,hUC1,eC,heC,heC16,HC⟩ := rr63Dc2I2_fullCoverageFromSourceData hn hΛ hθ
  obtain ⟨UM,hUM,eM,heM,_,HM⟩ := RrChainA.r63b3_sourceMixedData hn hΛ
  obtain ⟨_,_,_,_,UR,hUR,_,_,_,_,eR,heR,_,_,HR⟩ :=
    RrChainA.rr63a_source (eta := 1) hn hΛ one_pos
  let U := min UC (min UM (min UR (MiscBGB.bgSourceCutoff hn hΛ)))
  let e := min eC (min eM eR)
  refine ⟨U,lt_min hUC (lt_min hUM (lt_min hUR (MiscBGB.bgSourceCutoff_pos hn hΛ))),
    e,lt_min heC (lt_min heM heR),?_⟩
  intro uIn hu V0 hV0 Ωb rb φb hSb hCb eps he c t X I a₀
  have hc : c^2 = (2*(n:ℝ)-1)/(2*(n:ℝ)) := b0c_sq_eq n hn
  have hc0 : c ≠ 0 := (b0Par_c_pos n hn).ne'
  have hUC' : U ≤ UC := min_le_left _ _
  have hUM' : U ≤ UM := (min_le_right _ _).trans (min_le_left _ _)
  have hUR' : U ≤ UR := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hUB' : U ≤ MiscBGB.bgSourceCutoff hn hΛ :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  have hu' (W : ℝ) (hW : U ≤ W) : uIn ∈ Ico (-W) 0 :=
    ⟨(neg_le_neg hW).trans hu.1,hu.2⟩
  have hU1 := hUC'.trans hUC1
  have hAbs : |uIn| ≤ U := by rw [abs_of_neg hu.2]; exact neg_le.mp hu.1
  have hIn : uIn < t := ((bn01_between_iff hu.2
    (by linarith only [hu.1,hU1]) he.1).mpr (he.2.trans_le (min_le_right _ _))).1
  have heC' : eps ∈ Ioo 0 (min eC (eps1 uIn)) :=
    ⟨he.1,he.2.trans_le (min_le_min (min_le_left _ _) le_rfl)⟩
  have heM' : eps < eM := he.2.trans_le
    ((min_le_left _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have heR' : eps < eR := he.2.trans_le
    ((min_le_left _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  have he16 : eps ≤ 1/16 := heC'.2.le.trans ((min_le_left _ _).trans heC16)
  have ht : t < 0 := uEps_neg he.1
  have hd : cEps c eps ≠ 0 := mul_ne_zero (by linarith only [he16]) hc0
  have hXneg : X < 0 := vCurveEps_neg c Λ eps t hΛ hd ht
  let BG := regionK (c^2) (curveCoeffEps c Λ 0/4) uIn
  obtain ⟨⟨_,OB,rB,φB,hSB,hCB,hOB,hrB,hφB⟩,_⟩ :=
    HR c hc uIn hu.2 (hAbs.trans hUR') eps he.1 heR' hIn
  let E := regionK (c^2) ((4:ℝ)^(zC c-1)*|Λ|^(1/c^2)) uIn
  have hEB : E = BG := by dsimp only [E,BG]; rw [rr63Dc2I2_enlargedCoefficient]
  change (∀ k : ℕ, 2 ≤ k → IsDoubleNullSolution k Λ E OB rB φB) at hSB
  change HasCenterData E (phiCenterLog c) OB rB φB at hCB
  rw [hEB] at hSB hCB
  rw [rr63Dc2I2_enlargedCoefficient c Λ] at hrB hφB
  obtain ⟨_,_,r₀,φ₀,XL,_,_,htr₀,_,hr₀,hφ₀,_,η,_,Ωm,rm,φm,hMix⟩ :=
    HM c hc uIn hu.2 (hAbs.trans hUM') eps he.1 heM' hIn
  have hBG : regionK (c^2) (curveCoeffEps c Λ 0) uIn ⊆ BG := by
    intro p hp
    have hcoef := RrChainA.rrP_curveCoefficient_pos (c := c) (eps := 0) hΛ
    exact ⟨hp.1,hp.2.1,hp.2.2.1,hp.2.2.2.trans (neg_le_neg
      (mul_le_mul_of_nonneg_right (by linarith only [hcoef] :
        curveCoeffEps c Λ 0/4 ≤ curveCoeffEps c Λ 0)
        (Real.rpow_nonneg (abs_nonneg p.1) _)))⟩
  have htr (v : ℝ) (hv : v ∈ Icc t X) :
      (t,v) ∈ BG ∧ (XL v).1 = rB (t,v) ∧ (XL v).2.2 = (1-eps)*φB (t,v) := by
    have h₀ := htr₀ v hv
    have hB := hBG h₀.1
    exact ⟨hB,h₀.2.2.1.trans ((hr₀ h₀.1).trans (hrB hB).symm),
      h₀.2.2.2.trans (congrArg ((1-eps)*·) ((hφ₀ h₀.1).trans (hφB hB).symm))⟩
  have htX : t < X := by linarith only [hMix.eta_right,hMix.eta_pos]
  obtain ⟨dev,hMax,_⟩ := Rm267.gtContM_of_data hΛ hMix
  have hCov := HC c hc uIn (hu' UC hUC') eps heC' OB rB φB
    (hSB 3 (by norm_num)) hCB X le_rfl htX XL htr hMix dev hMax
  have hI : UniqueDiffOn ℝ I := rr63Dc2I2_regionUniqueDiff hIn ht hΛ hd htX
  have hCenter := rr63Dc2I2_mixedFullCentre hΛ ht hMix dev hMax
  have hCenterI := LocRi191.hasCenterData_restrict (gtContU_solution_two
    dev.solution) hCenter hCov hI
  have hStand := Prio12.rr64A_standingBackgroundNegative hn hΛ
    (hu' _ hUB') hV0 hSb hCb
  refine ⟨hIn,η,XL,Ωm,rm,φm,hMix,dev,hMax,hI,hCov,hCenterI,?_⟩
  intro v hv
  have hvI : v ∈ Icc t X := ⟨hv.2.2.1,hv.2.2.2⟩
  have hpt : (t,v) ∈ dataM uIn t X := Or.inr ⟨rfl,hvI.1,hvI.2⟩
  have hb := hStand (t,v) ⟨hIn.le,hvI.1,hvI.2.trans_lt hXneg⟩
  obtain ⟨hB,hR,hP⟩ := htr v hvI
  have hr : dev.radius (t,v) = (XL v).1 := by
    simpa only [mixedDatum,Prod.fst,show t = uEps eps from rfl,ite_true] using dev.data.2.1 hpt
  have hp : dev.scalar (t,v) = (XL v).2.2 := by
    simpa only [mixedDatum,Prod.snd,show t = uEps eps from rfl,ite_true] using dev.data.2.2 hpt
  refine ⟨hr.trans (hR.trans ((hrB hB).trans hb.2.1.symm)),?_⟩
  rw [hp,hP,hφB hB]
  change (1-eps)*((c/c)*MiscBGB.bgSourceScalar hn hΛ uIn (t,v)) = _
  rw [div_self hc0,one_mul,← hb.2.2]

end CriticalCollapse.RrChainB
