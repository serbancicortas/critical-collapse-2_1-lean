module

public import CriticalCollapse.Proofs.RrChainB.CurveCutoff
public import CriticalCollapse.Proofs.Prio7.JointRegionIRows
public import CriticalCollapse.Proofs.Prio7.IncomingPhysicalLapse

@[expose] public section
namespace CriticalCollapse.RrChainB
open Set DoubleNull NCData Elem Rrx294 MiscBGB RrChainA Ri211 RiEps GammaCe

/-- Graph node RR-64-B1 (B1-Ωu, B1-uu), RR64B-CLOSE §§4.3, 4.5.
The prescribed matching curve supplies the initial incoming logarithmic
lapse derivative and the twice-incoming radius derivative. -/
theorem rr64B1_sourceIncomingCurveRows {n : ℕ} {L : ℝ} (hn : 4 ≤ n) (hL : L < 0) :
    let d := (2*(n:ℝ)-1)/(2*(n:ℝ))
    let uA := ((2:ℝ)^(33/20:ℝ)*curveCoeffEps (Real.sqrt d) L 0)^(-4/7:ℝ)
    ∃ C > 0, ∃ U > 0, ∃ e > 0,
    ∀ c : ℝ, c^2 = d →
    ∀ uIn ∈ Ico (-(min U uA)) (0:ℝ),
    ∀ eps ∈ Ioo (0:ℝ) (min e (eps1 uIn)),
      let a := uEps eps
      let G := regionIEps uIn a c L eps
      let ce := cEps c eps
      ∃ D : NonCollapsingSolutionData a (epsilonSeam c L eps) eps L,
        D.domain = regionK (c^2) (curveCoeffEps c L 0) uIn ∧ D.domainEps = G ∧
        HasCenterData D.domain (phiCenterLog c) D.OmegaSq D.radius D.phi ∧
        HasCenterData G (phiCenterLog ce) D.OmegaEpsSq D.radiusEps D.phiEps ∧
        (∀ v, (a,v) ∈ G →
          D.radiusEps (a,v) = bgSourceRadius hn hL uIn (a,v) ∧
          D.phiEps (a,v) = (1-eps)*((c/b0c n)*bgSourceScalar hn hL uIn (a,v))) ∧
        ∀ u ∈ Icc uIn a,
          let p := (u,vCurveEps c L eps u)
          p ∈ G ∧
          |partialU G (fun q => Real.log (D.OmegaEpsSq q)) p| ≤ C*|u|^(-1:ℝ) ∧
          |partialU G (partialU G D.radiusEps) p| ≤ C*|u| := by
  intro d uA
  obtain ⟨_,_,_,_,B,hB,M,hM,Q,hQ,_,_,U₀,hU₀,e₀,he₀,_,H⟩ :=
    Prio7.r63b4_constructedFirstAndImprovedRows hn hL
  let C := max (1+B) M
  let U := min U₀ 1
  let eP := min (1/16:ℝ) (1/(16*(1+|Real.log |L|/Real.log 4|)))
  let e := min e₀ eP
  refine ⟨C,hM.trans_le (le_max_right _ _),U,lt_min hU₀ zero_lt_one,e,
    lt_min he₀ (by dsimp [eP]; positivity),?_⟩
  intro c hc uIn hu eps he a G ce
  have hu₀ : uIn ∈ Ico (-U₀) 0 :=
    ⟨(neg_le_neg ((min_le_left U uA).trans (min_le_left _ _))).trans hu.1,hu.2⟩
  have he₀' : eps ∈ Ioo 0 (min e₀ (eps1 uIn)) :=
    ⟨he.1,he.2.trans_le (min_le_min_right _ (min_le_left _ _))⟩
  have heP : eps ∈ Ioc 0 eP :=
    ⟨he.1,he.2.le.trans ((min_le_left _ _).trans (min_le_right _ _))⟩
  have huP : uIn ∈ Ico (-(min 1 uA)) 0 :=
    ⟨(neg_le_neg (min_le_min_right _ (min_le_right _ _))).trans hu.1,hu.2⟩
  obtain ⟨D,hDB,hDG,hDC,hData,hTrace,_,hRows,⟨hGeom,_⟩⟩ := H c hc uIn hu₀ eps he₀'
  obtain ⟨hc0,hc1⟩ := rrP_sourceParameterBounds hn hc
  have hPar := rrP_parameterShifts hc0 hc1 he.1.le (heP.2.trans (min_le_left _ _))
  have hx1 : ce^2 < 1 := hPar.2.2.2.2.1.trans_lt hc1
  have hce : ce ≠ 0 := sq_pos_iff.mp (by linarith only [hPar.2.2.2.1])
  have ha := uEps_neg he.1
  have hSol : IsDoubleNullSolution 3 L G D.OmegaEpsSq D.radiusEps D.phiEps := by
    change IsDoubleNullSolution 3 L (regionIEps uIn a c L eps) D.OmegaEpsSq D.radiusEps D.phiEps
    rw [← hDG]
    exact D.solutionEps
  have hSol₂ := LocRi191.gtContU_solution_two hSol
  have hG : G ⊆ GarfExact.D0 := by
    intro q hq
    exact ⟨hq.2.2.1,hq.2.2.2.trans_lt (vCurveEps_neg c L eps _ hL hce (hq.2.1.trans_lt ha))⟩
  refine ⟨D,hDB,hDG,hDC,hData,hTrace,?_⟩
  intro u huC p
  have hp := ((rr64A_sourceCurveCutoff hn hL).2 c hc uIn huP eps heP u huC).1
  have hU : |u| ≤ 1 := by
    rw [abs_of_neg (huC.2.trans_lt ha)]
    linarith only [huC.1,huP.1,min_le_left 1 uA]
  have hδ : 0 ≤ (1-ce^2)*(3+2*ce^2)/2 :=
    div_nonneg (mul_nonneg (sub_nonneg.mpr hx1.le) (by positivity)) (by norm_num)
  have hΩ := (hGeom.1 p hp).2.2.2.2.2.2
  have hErr := (hRows p hp).1
  have H := Prio7.r63b4_incomingPhysicalLapse hSol₂ hG hx1.le hB.le hδ hp hU hΩ hErr
  refine ⟨hp,?_,?_⟩
  · rw [Real.rpow_neg_one]
    exact H.1.trans (by rw [div_eq_mul_inv]; exact mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
  · exact (hRows p hp).2.2.2.2.2.2.2.2.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (abs_nonneg _))

end CriticalCollapse.RrChainB
