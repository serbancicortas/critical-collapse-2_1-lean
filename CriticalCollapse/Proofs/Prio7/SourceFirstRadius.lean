module

public import CriticalCollapse.Proofs.RrChainA.FirstRadiusBoundary
public import CriticalCollapse.Proofs.RrChainA.FirstRadiusRegion
public import CriticalCollapse.Proofs.Prio7.IncomingPhysicalLapse
public import CriticalCollapse.Proofs.RiEps.EpsilonOrder

@[expose] public section
namespace CriticalCollapse.Prio7
open Set DoubleNull GarfExact NCData Elem Ri211 RiEps Rrx294 GammaCe Ria279 Rij276 RrChainA

/-- R63B-4 K3a–K3c (RR-63B-STEPS §5.2).
Given the lower-order rows on a single prescribed development, the
physical radius has both commuted and both second-derivative bounds.
The unchanged cone jet and the incoming physical lapse bound are
derived within this application. -/
theorem r63b4_firstRadiusFromLapse {n : ℕ} {Λ A B : ℝ}
    (hn : 4 ≤ n) (hΛ : Λ < 0) (hA : 0 ≤ A) (hB : 0 ≤ B) :
    ∃ C > 0, ∃ U > 0, ∃ e > 0, e ≤ 1/16 ∧
    ∀ c : ℝ, c^2 = (2*(n : ℝ)-1)/(2*(n : ℝ)) →
    ∀ uIn ∈ Ico (-U) (0:ℝ), ∀ eps ∈ Ioo (0:ℝ) (min e (eps1 uIn)),
    let a := uEps eps
    let G := regionIEps uIn a c Λ eps
    let ce := cEps c eps
    let δ := (1-ce^2)*(3+2*ce^2)/2
    ∀ D : NonCollapsingSolutionData a (epsilonSeam c Λ eps) eps Λ,
      D.domain = regionK (c^2) (curveCoeffEps c Λ 0) uIn →
      D.domainEps = G →
      HasCenterData D.domain (phiCenterLog c) D.OmegaSq D.radius D.phi →
      HasCenterData G (phiCenterLog ce) D.OmegaEpsSq D.radiusEps D.phiEps →
      (∀ p ∈ G,
        |p.1| ≤ 1 ∧
        (p.2-p.1)/4 ≤ D.radiusEps p ∧ D.radiusEps p ≤ p.2-p.1 ∧
        |partialV G D.radiusEps p| ≤ 1 ∧ |partialU G D.radiusEps p| ≤ 1 ∧
        D.OmegaEpsSq p ≤ A*(|p.1|/|p.2|)^(ce^2) ∧
        |partialV G D.OmegaEpsSq p| ≤ B*(|p.1|/|p.2|)^(ce^2)/|p.2| ∧
        |partialU G (logLapseError D.OmegaEpsSq ce) p| ≤ B*|p.1|^δ) →
      ∀ p ∈ G,
        let r := D.radiusEps
        let X := |p.1|/|p.2|
        |partialU G (partialV G (partialV G r)) p| ≤ C*X^(ce^2+1) ∧
        |partialV G (partialU G (partialU G r)) p| ≤ C*X^(ce^2) ∧
        |partialV G (partialV G r) p| ≤ C*r p*X^(ce^2+1) ∧
        |partialU G (partialU G r) p| ≤ C*|p.1| := by
  obtain ⟨E,hE,UE,hUE,e,he,he16,HE⟩ := r63b4_outgoingRadiusSecondBoundary hn hΛ
  obtain ⟨UG,hUG,HG⟩ := epsilonRegion_uniform_order hn hΛ
  let I := A*(1+B)
  let P := (|Λ|/2)*(B+A)
  let Q := (|Λ|/2)*(I+A)
  let C := 1+P+Q+4*(E+P)+Q*(2*(n:ℝ))
  have hI : 0 ≤ I := by dsimp [I]; positivity
  have hP : 0 ≤ P := by dsimp [P]; positivity
  have hQ : 0 ≤ Q := by dsimp [Q]; positivity
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨C,hC,min UE UG,lt_min hUE hUG.1,e,he,he16,?_⟩
  intro c hc uIn hu eps heps a G ce δ D hDB hDE hdB hdE hRows p hp r X
  have heE := heps.2.trans_le (min_le_left e (eps1 uIn))
  have he1 := heps.2.trans_le (min_le_right e (eps1 uIn))
  have heps16 := heE.trans_le he16
  have huE : |uIn| ≤ UE := by
    have hmin := (neg_le_neg (min_le_left UE UG)).trans hu.1
    rw [abs_of_neg hu.2]
    linarith only [hmin]
  have huG : uIn ∈ Ico (-UG) (0:ℝ) :=
    ⟨(neg_le_neg (min_le_right UE UG)).trans hu.1,hu.2⟩
  have hClosure := (HG c hc uIn huG eps ⟨heps.1,lt_min heps16 he1⟩).2.2
  obtain ⟨hc0,hc1⟩ := rrP_sourceParameterBounds hn hc
  have hShift := rrP_parameterShifts hc0 hc1 heps.1.le heps16.le
  have hce0 : 1/2 ≤ ce^2 := by linarith only [hShift.2.2.2.1]
  have hce1 : ce^2 < 1 := hShift.2.2.2.2.1.trans_lt hc1
  have hce : ce ≠ 0 := sq_pos_iff.mp (by linarith only [hce0])
  have hδ : 0 ≤ δ := by
    dsimp [δ]
    exact div_nonneg (mul_nonneg (sub_nonneg.mpr hce1.le) (by positivity)) (by norm_num)
  have hD0 : G ⊆ D0 :=
    (r63b3srcClipped_epsRegion8 (uIn := uIn) (Λ := Λ) hce (uEps_neg heps.1)).trans
      (regionK_subset_D0 (rrP_curveCoefficient_pos hΛ))
  have hs : IsDoubleNullSolution 2 Λ G D.OmegaEpsSq r D.phiEps := by
    rw [← hDE]
    exact LocRi191.gtContU_solution_two D.solutionEps
  have hSup (q : ℝ × ℝ) (hq : q ∈ G) :
      (q.2-q.1)/4 ≤ r q ∧ r q ≤ q.2-q.1 ∧
      |partialV G r q| ≤ 1 ∧ |partialU G r q| ≤ 1 ∧
      D.OmegaEpsSq q ≤ A*(|q.1|/|q.2|)^(ce^2) ∧
      |partialV G D.OmegaEpsSq q| ≤ B*(|q.1|/|q.2|)^(ce^2)/|q.2| ∧
      |partialU G D.OmegaEpsSq q| ≤ I*(|q.1|/|q.2|)^(ce^2)/|q.1| := by
    obtain ⟨hUnit,hRlo,hRhi,hV,hU,hΩ,hΩV,hLog⟩ := hRows q hq
    have hΩU := (r63b4_incomingPhysicalLapse hs hD0 hce1.le hB hδ hq hUnit hΩ hLog).2
    exact ⟨hRlo,hRhi,hV,hU,hΩ,hΩV,hΩU⟩
  have hCone := HE c eps uIn hc heps.1 heE.le hu.2 huE D hDB hDE hdB
  obtain ⟨hmV,hmU,hVV,hUU⟩ := r63b4_radiusFirstOnRegion hΛ (uEps_neg heps.1)
    hce hce1 hA hB hI hE.le hs hdE hClosure hSup hCone p hp
  have hN : 0 < 2*(n:ℝ) := by positivity
  have hAbsorb : (1-ce^2)⁻¹ ≤ 2*(n:ℝ) := by
    have hBase : 2*(n:ℝ)*(1-c^2) = 1 := by rw [hc]; field_simp; ring
    apply (inv_le_iff_one_le_mul₀ (sub_pos.mpr hce1)).2
    calc
      1 = 2*(n:ℝ)*(1-c^2) := hBase.symm
      _ ≤ _ := mul_le_mul_of_nonneg_left (sub_le_sub_left hShift.2.2.2.2.1 1) hN.le
  have hQN : 0 ≤ Q*(2*(n:ℝ)) := mul_nonneg hQ hN.le
  have hPC : P ≤ C := by dsimp only [C]; linarith only [hP,hQ,hE,hQN]
  have hQC : Q ≤ C := by dsimp only [C]; linarith only [hP,hE,hQN]
  have hEC : 4*(E+P) ≤ C := by dsimp only [C]; linarith only [hP,hQ,hQN]
  have hUC : Q/(1-ce^2) ≤ C := by
    rw [div_eq_mul_inv]
    exact (mul_le_mul_of_nonneg_left hAbsorb hQ).trans
      (by dsimp only [C]; linarith only [hP,hQ,hE])
  have hr : 0 ≤ r p :=
    (div_nonneg (sub_nonneg.mpr hp.2.2.1) (by norm_num)).trans (hSup p hp).1
  exact ⟨hmV.trans (by gcongr),hmU.trans (by gcongr),
    hVV.trans (by gcongr),hUU.trans (by gcongr)⟩

end CriticalCollapse.Prio7
