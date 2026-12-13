module

public import CriticalCollapse.Proofs.RrChainC.WeightGeometry
public import CriticalCollapse.Proofs.RrChainB.CurvePhysicalChartJets
public import CriticalCollapse.Proofs.Rij276.LapseIdentity

@[expose] public section

namespace CriticalCollapse.RrChainC
open Set NCData Elem Rrx294 RrChainB Rij276 GammaCe

/-- Graph node RR-F1-T2 (RR-F1-DOWNSTREAM §3.4, T2).
For the actual Region I matching point, take the closed outgoing fibre
from the center on the left or from the anomaly seam on the right.
Both fibres belong to the perturbed Region I carrier. The radius and
scalar derivatives there agree with the derivatives on the full fibre.
The logarithmic physical lapse error is classical on the Region I carrier. -/
theorem rrF1T2_matchingCurveSideFibre {n : ℕ} {Λ c eps uIn u : ℝ}
    (hn : 4 ≤ n) (hΛ : Λ < 0)
    (hc : c^2 = (2*(n:ℝ)-1)/(2*(n:ℝ)))
    (huIn : uIn ∈ Ico (-(min 1
      (((2:ℝ)^(33/20:ℝ)*curveCoeffEps
        (Real.sqrt ((2*(n:ℝ)-1)/(2*(n:ℝ)))) Λ 0)^(-4/7:ℝ)))) 0)
    (he : eps ∈ Ioc (0:ℝ)
      (min (1/16) (1/(16*(1+|Real.log |Λ|/Real.log 4|)))))
    (hu : u ∈ Icc uIn (uEps eps))
    (D : NonCollapsingSolutionData (uEps eps) (epsilonSeam c Λ eps) eps Λ)
    (hD : D.domainEps = regionIEps uIn (uEps eps) c Λ eps) :
    let a := uEps eps
    let ce := cEps c eps
    let m := 1/(2*(1-ce^2))
    let b := vCurveEps c Λ eps u
    let l := if a < b then a else u
    let G := regionIEps uIn a c Λ eps
    let P := fun v : ℝ => -|v|^(1/(2*m))
    let J := Icc (P l) (P b)
    let J₀ := Icc (P u) (P b)
    let r := fun V => D.radiusEps (u,outgoingPowerInverse m V)
    let φ := fun V => D.phiEps (u,outgoingPowerInverse m V)
    u ≤ l ∧ l < b ∧ b < 0 ∧ b ≤ epsilonSeam c Λ eps ∧ P l < P b ∧
    (∀ v ∈ Icc l b, (u,v) ∈ G) ∧
    G ⊆ GarfExact.D0 ∧ ContDiffOn ℝ 3 (logLapseError D.OmegaEpsSq ce) G ∧
    ContDiffOn ℝ 3 r J ∧ ContDiffOn ℝ 3 φ J ∧
    ∀ j : ℕ, j ≤ 3 →
      iteratedDerivWithin j r J (P b) = iteratedDerivWithin j r J₀ (P b) ∧
      iteratedDerivWithin j φ J (P b) = iteratedDerivWithin j φ J₀ (P b) := by
  intro a ce m b l G P J J₀ r φ
  have ha := uEps_neg he.1
  have hu0 := hu.2.trans_lt ha
  obtain ⟨hc0,hc1⟩ := RrChainA.rrP_sourceParameterBounds hn hc
  have hPar := Rrx294.rrP_parameterShifts hc0 hc1 he.1.le (he.2.trans (min_le_left _ _))
  have hcE : ce ≠ 0 := sq_pos_iff.mp (by linarith only [hPar.2.2.2.1])
  have hm : 0 < m := div_pos one_pos (by linarith only [hPar.2.2.2.2.1,hc1])
  have hb := vCurveEps_neg c Λ eps u hΛ hcE hu0
  obtain ⟨_,hSize⟩ := (rr64A_sourceCurveCutoff hn hΛ).2 c hc uIn huIn eps he u hu
  have hub : u < b := by
    rw [abs_of_neg hu0,abs_of_neg hb] at hSize
    linarith only [hSize,hu0]
  have hbTop : b ≤ epsilonSeam c Λ eps :=
    (rr64bW_curveStrictMono hΛ hcE).monotoneOn hu0.le ha.le hu.2
  have hl : u ≤ l ∧ l < b := by
    dsimp only [l]
    split
    · exact ⟨hu.2,by assumption⟩
    · exact ⟨le_rfl,hub⟩
  have hFull v (hv : v ∈ Icc u b) : (u,v) ∈ G := ⟨hu.1,hu.2,hv.1,hv.2⟩
  have hFibre v (hv : v ∈ Icc l b) : (u,v) ∈ G :=
    hFull v ⟨hl.1.trans hv.1,hv.2⟩
  have hG0 : G ⊆ GarfExact.D0 := by
    intro p hp
    exact ⟨hp.2.2.1,hp.2.2.2.trans_lt
      (vCurveEps_neg c Λ eps p.1 hΛ hcE (hp.2.1.trans_lt ha))⟩
  have hs : IsDoubleNullSolution 3 Λ G D.OmegaEpsSq D.radiusEps D.phiEps := by
    change D.domainEps = G at hD
    rw [← hD]
    exact D.solutionEps
  have hGar := GarfExact.garfExact_solution ce 3 (by norm_num)
  have heSmooth : ContDiffOn ℝ 3 (logLapseError D.OmegaEpsSq ce) G := by
    exact (hs.2.2.1.log (fun p hp => (hs.2.2.2.2.2.1 p hp).ne')).sub
      ((hGar.2.2.1.mono hG0).log (fun p hp => (hGar.2.2.2.2.2.1 p (hG0 hp)).ne'))
  have hr3 := hs.2.2.2.1.of_le (by norm_num : (3 : WithTop ℕ∞) ≤ 4)
  obtain ⟨hJ₀,hr,_⟩ := rr64A_physicalChartJets hub hb hm hs.2.1 hr3 hFull
  obtain ⟨_,hφ,_⟩ := rr64A_physicalChartJets hub hb hm hs.2.1 hs.2.2.2.2.1 hFull
  obtain ⟨hJ,_,_⟩ := rr64A_physicalChartJets hl.2 hb hm hs.2.1 hr3 hFibre
  have hLeft : P u ≤ P l := by
    apply neg_le_neg
    rw [abs_of_neg (hl.2.trans hb),abs_of_neg hu0]
    exact Real.rpow_le_rpow (neg_nonneg.mpr (hl.2.trans hb).le) (neg_le_neg hl.1) (by positivity)
  have hSub : J ⊆ J₀ := Icc_subset_Icc_left hLeft
  have hSame {f : ℝ → ℝ} (hf : ContDiffOn ℝ 3 f J₀) {j : ℕ} (hj : j ≤ 3) :
      iteratedDerivWithin j f J (P b) = iteratedDerivWithin j f J₀ (P b) := by
    simp only [iteratedDerivWithin_eq_iteratedFDerivWithin]
    rw [iteratedFDerivWithin_subset hSub (uniqueDiffOn_Icc hJ) (uniqueDiffOn_Icc hJ₀)
      (hf.of_le (by exact_mod_cast hj)) (show P b ∈ J from ⟨hJ.le,le_rfl⟩)]
  exact ⟨hl.1,hl.2,hb,hbTop,hJ,hFibre,hG0,heSmooth,hr.mono hSub,hφ.mono hSub,
    fun _ hj => ⟨hSame hr hj,hSame hφ hj⟩⟩

end CriticalCollapse.RrChainC
