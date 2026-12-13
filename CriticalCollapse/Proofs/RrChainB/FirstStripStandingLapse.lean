module

public import CriticalCollapse.Proofs.RrChainB.CurveLapseFirstSource
public import CriticalCollapse.Proofs.Prio12.FirstStripStandingCurve

@[expose] public section

namespace CriticalCollapse.RrChainB

open Set DoubleNull NCData Elem B0 B0x287 RrChainA RiEps MiscBGB GammaCe Prio12 Rij276 Ri211 Rrx294

/-- RR-64-B1 (B1-ΩV), RR64B-CLOSE §4.4. The clean physical
lapse error on the matching curve holds on the prescribed Region I
solution. The background radius of the retained witness is the one
used to form the chart anomaly. -/
theorem rr64B1_cleanCurveOfStandingBackground {n : ℕ} {Λ : ℝ} (hn : 4 ≤ n) (hΛ : Λ < 0) :
    ∃ U > 0, ∃ e > 0, ∃ C > 0,
    ∀ uIn ∈ Ico (-U) 0, ∀ V0 > 0,
    ∀ Ωb rb φb : ℝ × ℝ → ℝ,
      IsDoubleNullSolution 3 Λ (b0P n uIn V0) Ωb rb φb →
      HasCenterData (b0D uIn) (phiCenterLog (b0c n))
        (paperLapse n Ωb) (fun p => rb (toUV n p)) (fun p => φb (toUV n p)) →
    ∀ eps ∈ Ioo (0:ℝ) (min e (eps1 uIn)),
      let t := uEps eps
      let c := b0c n
      let d := cEps c eps
      let I := regionIEps uIn t c Λ eps
      ∀ Ω r φ : ℝ × ℝ → ℝ,
        IsDoubleNullSolution 3 Λ I Ω r φ → HasCenterData I (phiCenterLog d) Ω r φ →
        (∀ v, (t,v) ∈ I →
          r (t,v) = rb (toUV n (t,v)) ∧ φ (t,v) = (1-eps)*φb (toUV n (t,v))) →
        ∃ R : NonCollapsingSolutionData t (epsilonSeam c Λ eps) eps Λ,
          R.domain = regionK (c^2) (curveCoeffEps c Λ 0) uIn ∧ R.domainEps = I ∧
          HasCenterData R.domain (phiCenterLog c) R.OmegaSq R.radius R.phi ∧
          EqOn Ω R.OmegaEpsSq I ∧ EqOn r R.radiusEps I ∧ EqOn φ R.phiEps I ∧
          let h₁ := fun v => eps*(2-eps)*
            (partialV R.domain (partialV R.domain R.radius) (t,v)/partialV R.domain R.radius (t,v))
          ∀ u ∈ Icc uIn t,
            let p := (u,vCurveEps c Λ eps u)
            p ∈ I ∧ |partialV I (logLapseError Ω d) p-(if t < p.2 then h₁ p.2 else 0)| ≤
              C*(|u|^(3/2+(d^2+1)/2-d^2*(d^2+1))*|p.2|^(-1/2:ℝ)) := by
  let x := (2*(n:ℝ)-1)/(2*(n:ℝ))
  let uA := ((2:ℝ)^(33/20:ℝ)*curveCoeffEps (Real.sqrt x) Λ 0)^(-4/7:ℝ)
  have hx : 0 ≤ x := by
    dsimp only [x]
    rw [← b0c_sq_eq n hn]
    exact sq_nonneg (b0c n)
  have huA : 0 < uA := by
    have hK : 0 < curveCoeffEps (Real.sqrt x) Λ 0 := by
      unfold curveCoeffEps
      exact mul_pos (Real.rpow_pos_of_pos (by norm_num) _) (Real.rpow_pos_of_pos (abs_pos.mpr hΛ.ne) _)
    exact Real.rpow_pos_of_pos (mul_pos (Real.rpow_pos_of_pos (by norm_num) _) hK) _
  obtain ⟨C,hC,UC,hUC,eC,heC,HC⟩ := rr64A_sourceCurveFirstLapse hn hΛ
  obtain ⟨UO,hUO,HO⟩ := epsilonRegion_uniform_order hn hΛ
  let U := min (min UC uA) (min UO (bgSourceCutoff hn hΛ))
  let e := min eC (1/16)
  refine ⟨U,lt_min (lt_min hUC huA) (lt_min hUO.1 (bgSourceCutoff_pos hn hΛ)),
    e,lt_min heC (by norm_num),C,hC,?_⟩
  intro uIn hu V0 hV0 Ωb rb φb hSb hCb eps he t c d I Ω r φ hSI hCI hTrace
  have hCut (K : ℝ) (hK : U ≤ K) : uIn ∈ Ico (-K) 0 :=
    ⟨(neg_le_neg hK).trans hu.1,hu.2⟩
  have hE (K : ℝ) (hK : e ≤ K) : eps ∈ Ioo (0:ℝ) (min K (eps1 uIn)) :=
    ⟨he.1,he.2.trans_le (min_le_min hK le_rfl)⟩
  have hc0 : 0 < c := b0Par_c_pos n hn
  have hc : c^2 = x := b0c_sq_eq n hn
  have he16 := (hE (1/16) (min_le_right _ _)).2.le.trans (min_le_left _ _)
  have hd : d ≠ 0 := mul_ne_zero (by linarith only [he16]) hc0.ne'
  have ht := uEps_neg he.1
  have hTop := vCurveEps_neg c Λ eps t hΛ hd ht
  obtain ⟨hIn,hWidth,_⟩ := HO c hc uIn (hCut UO ((min_le_right _ _).trans (min_le_left _ _)))
    eps (hE (1/16) (min_le_right _ _))
  have hBg := rr64A_standingBackgroundNegative hn hΛ
    (hCut _ ((min_le_right _ _).trans (min_le_right _ _))) hV0 hSb hCb
  obtain ⟨R,hRD,hRI,hRB,hRC,hRT,hRows⟩ :=
    HC c hc uIn (hCut _ (min_le_left _ _)) eps (hE eC (min_le_left _ _))
  have hRS : IsDoubleNullSolution 3 Λ I R.OmegaEpsSq R.radiusEps R.phiEps := by
    change IsDoubleNullSolution 3 Λ (regionIEps uIn (uEps eps) c Λ eps) R.OmegaEpsSq R.radiusEps R.phiEps
    rw [← hRI]
    exact R.solutionEps
  have onCone (v : ℝ) (hv : v ∈ Icc t (vCurveEps c Λ eps t)) : (t,v) ∈ I :=
    ⟨hIn.le,le_rfl,hv.1,hv.2⟩
  have hPos (v : ℝ) (hv : v ∈ Icc t (vCurveEps c Λ eps t)) :
      0 < partialV I R.radiusEps (t,v) := by
    change 0 < partialV (regionIEps uIn t c Λ eps) R.radiusEps (t,v)
    rw [← hRI,R.dRadius_eq hv]
    exact R.dRadius_pos v hv
  have hSame (v : ℝ) (hv : v ∈ Icc t (vCurveEps c Λ eps t)) :
      r (t,v) = R.radiusEps (t,v) ∧ φ (t,v) = R.phiEps (t,v) := by
    have hvI := onCone v hv
    obtain ⟨_,hRb,hφb⟩ := hBg (t,v) ⟨hIn.le,hv.1,hv.2.trans_lt hTop⟩
    obtain ⟨hR,hφ⟩ := hTrace v hvI
    obtain ⟨hR',hφ'⟩ := hRT v hvI
    exact ⟨hR.trans (hRb.trans hR'.symm),by rw [hφ,hφ',hφb,div_self hc0.ne',one_mul]⟩
  have hAgree := rr64A_regionIPrescribedUniqueness hΛ ht hIn.le (hWidth t ⟨hIn.le,le_rfl⟩)
    hSI hRS hCI hRC (fun v hv => (hSame v hv).1) (fun v hv => (hSame v hv).2) hPos
  refine ⟨R,hRD,hRI,hRB,fun p hp => (hAgree p hp).1,
    fun p hp => (hAgree p hp).2.1,fun p hp => (hAgree p hp).2.2,?_⟩
  intro h₁ u hu' p
  obtain ⟨hp,hL,_,_⟩ := hRows u hu'
  have hLog : EqOn (logLapseError Ω d) (logLapseError R.OmegaEpsSq d) I := by
    intro q hq
    unfold logLapseError
    rw [(hAgree q hq).1]
  refine ⟨hp,?_⟩
  rw [partialV_congr hLog hp]
  exact hL.trans (mul_le_mul_of_nonneg_left (min_le_right _ _) hC.le)

end CriticalCollapse.RrChainB
