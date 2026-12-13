module

public import CriticalCollapse.Proofs.RrChainA.PrescribedRegionIUniqueness

public import CriticalCollapse.Proofs.RrChainA.ThirdScalarForcingSource
public import CriticalCollapse.Proofs.RrChainA.WeightedThirdConeSource
public import CriticalCollapse.Proofs.RrChainA.WeightedThirdTransport

@[expose] public section
namespace CriticalCollapse.RrChainA
open Set MeasureTheory DoubleNull GarfExact NCData Elem Ri211 Ria279 Rij276 MiscBGB Rrx294 GammaCe RiEps

/-- R63B-4 K6b, the third weighted outgoing scalar estimate on the
whole closed strip above the seam. The clipped incoming integral
and the actual T2-8 cone jet are evaluated on the same development. -/
theorem r63b4_weightedThirdAboveSeam_source {n : ℕ} {Λ : ℝ} (hn : 4 ≤ n) (hΛ : Λ < 0) :
    ∃ B > 0, ∃ U > 0, ∃ e > 0, e ≤ 1/(200*(n : ℝ)^2) ∧
    ∀ c : ℝ, c^2 = (2*(n : ℝ)-1)/(2*(n : ℝ)) →
    ∀ uIn < 0, |uIn| ≤ U →
    ∀ eps : ℝ, 0 < eps → eps < e → uIn < uEps eps →
    let a := uEps eps
    let G := regionIEps uIn a c Λ eps
    let ce := cEps c eps
    ∃ D : NonCollapsingSolutionData a (epsilonSeam c Λ eps) eps Λ,
      D.domain = regionK (c^2) (curveCoeffEps c Λ 0) uIn ∧ D.domainEps = G ∧
      HasCenterData D.domain (phiCenterLog c) D.OmegaSq D.radius D.phi ∧
      HasCenterData G (phiCenterLog ce) D.OmegaEpsSq D.radiusEps D.phiEps ∧
      (∀ v, (a,v) ∈ G →
        D.radiusEps (a,v) = bgSourceRadius hn hΛ uIn (a,v) ∧
        D.phiEps (a,v) = (1-eps)*((c/b0c n)*bgSourceScalar hn hΛ uIn (a,v))) ∧
      ∀ p ∈ G, a < p.2 →
        |partialV G (partialV G (partialV G (weightedScalar D.radiusEps D.phiEps ce))) p| ≤
          B*Real.sqrt (D.radiusEps p)*(|p.1|^(ce^2+1)* |p.2|^(-ce^2-2)) := by
  obtain ⟨A,hA,UA,hUA,eA,heA,hecap,HA⟩ := r63b4_thirdScalarForcing_source hn hΛ
  obtain ⟨B,hB,UB,hUB,eB,heB,he16,HB⟩ := r63b4_thirdWeightedConeBound hn hΛ
  obtain ⟨_,_,UR,hUR,eR,heR,_,HR⟩ := r63b3_source hn hΛ
  obtain ⟨UG,hUG,HG⟩ := epsilonRegion_uniform_order hn hΛ
  let U := min UA (min UB (min UR UG))
  let e := min eA (min eB eR)
  refine ⟨B+8*A,by positivity,U,by dsimp [U]; have := hUG.1; positivity,
    e,by dsimp [e]; positivity,(min_le_left _ _).trans hecap,?_⟩
  intro c hc uIn hu hU eps he he' hi a G ce
  simp only [U,le_min_iff] at hU
  obtain ⟨hUA',hUB',hUR',hUG'⟩ := hU
  have he' : eps < eA ∧ eps < eB ∧ eps < eR := by
    simpa only [e,lt_min_iff] using he'
  obtain ⟨heA',heB',heR'⟩ := he'
  have he16' := heB'.trans_le he16
  have ha := uEps_neg he
  have hu1 : -1 < uIn := by rw [abs_of_neg hu] at hUG'; linarith only [hUG',hUG.2]
  have hGeom := HG c hc uIn ⟨by rw [abs_of_neg hu] at hUG'; linarith only [hUG'],hu⟩ eps
    ⟨he,lt_min he16' ((bn01_between_iff hu hu1 he).1 ⟨hi,ha⟩)⟩
  have hTop := hGeom.2.1 a ⟨hi.le,le_rfl⟩
  obtain ⟨hc0,hc1⟩ := rrP_sourceParameterBounds hn hc
  have hShift := rrP_parameterShifts hc0 hc1 he.le he16'.le
  have hce : ce ≠ 0 := sq_pos_iff.mp (by linarith only [hShift.2.2.2.1])
  have hG0 : G ⊆ D0 := (r63b3srcClipped_epsRegion8 hce ha).trans
    (regionK_subset_D0 (rrP_curveCoefficient_pos hΛ))
  obtain ⟨D,hDB,hDG,hDBc,hdD,hConeD,hForce⟩ := HA c hc uIn hu hUA' eps he heA' hi
  obtain ⟨Ω,r,φ,hs,hd,hCone,hRows⟩ := HR c hc uIn hu hUR' eps he heR' hi
  change D.domainEps = G at hDG
  have hsD : IsDoubleNullSolution 3 Λ G D.OmegaEpsSq D.radiusEps D.phiEps := by
    rw [← hDG]
    exact D.solutionEps
  have hEdge (v : ℝ) (hv : v ∈ Icc a (epsilonSeam c Λ eps)) : (a,v) ∈ G :=
    ⟨hi.le,le_rfl,hv.1,hv.2⟩
  have hEq := r63b4_prescribedRegionI_eq hΛ ha hi.le hTop hsD hs hdD hd
    (fun v hv => (hConeD v (hEdge v hv)).1.trans (hCone v (hEdge v hv)).1.symm)
    (fun v hv => (hConeD v (hEdge v hv)).2.trans (hCone v (hEdge v hv)).2.symm)
    (fun v hv => (by norm_num : (0:ℝ) < 1/4).trans_le ((hRows _ (hEdge v hv)).2.2.2.1))
  have hLo (q : ℝ × ℝ) (hq : q ∈ G) : (q.2-q.1)/4 ≤ D.radiusEps q := by
    rw [(hEq q hq).2.1]
    exact (hRows q hq).2.2.2.2.2.1
  refine ⟨D,hDB,hDG,hDBc,hdD,hConeD,?_⟩
  intro p hp hAbove
  let w := weightedScalar D.radiusEps D.phiEps ce
  let J := partialV G (partialV G (partialV G w))
  let Q := partialV G (partialV G (partialU G (partialV G w)))
  let T := |p.1|^(ce^2+1)* |p.2|^(-ce^2-2)
  have hp0 := hG0 hp
  have hR := (hdD.1 p hp).1
  have hT : 0 ≤ T := by dsimp [T]; positivity
  obtain ⟨hMem,hSeg⟩ := rrP_outgoingTransportSegment hΛ hce ha hp hAbove.le
  have hConeWeight := HB c eps uIn (epsilonSeam c Λ eps) hc he heB'.le hu hUB' D
    hDB hDBc (by rw [hDG]; exact hG0) p hp hAbove hMem.2 (D.radiusEps p) (hLo p hp)
  have hConeWeight' : |J (a,p.2)| ≤ B*Real.sqrt (D.radiusEps p)*T := by
    simpa only [hDG,J,w,T] using hConeWeight
  have hWeight (s : ℝ) (hs : s < 0) :
      (|s|/|p.2|)^(ce^2)* |s|/|p.2|^2 = |s|^(ce^2+1)* |p.2|^(-ce^2-2) :=
    ribF2_finalWeight (d := ce^2) (abs_pos.mpr hs.ne) (abs_pos.mpr hp0.2.ne)
  have hBound (s : ℝ) (hs : s ∈ Ioo p.1 a) :
      |Q (s,p.2)| ≤ A*T/Real.sqrt (D.radiusEps (s,p.2)) := by
    have hsG := hSeg s (Ioo_subset_Icc_self hs)
    have hs0 := hs.2.trans ha
    have hsOff := hs.2.trans hAbove
    have hmono : |s| ≤ |p.1| := by
      rw [abs_of_neg hs0,abs_of_neg (hp0.1.trans_lt hp0.2)]
      exact neg_le_neg hs.1.le
    calc
      _ ≤ A*(|s|/|p.2|)^(ce^2)* |s|/(Real.sqrt (D.radiusEps (s,p.2))* |p.2|^2) :=
        (hForce (s,p.2) hsG hsOff).2
      _ = A*(|s|^(ce^2+1)* |p.2|^(-ce^2-2))/Real.sqrt (D.radiusEps (s,p.2)) := by
        rw [← hWeight s hs0]
        ring
      _ ≤ _ := by dsimp only [T]; gcongr
  obtain ⟨hCont,hIdentity⟩ := r63b4_weightedThirdTransport hΛ he hce hsD hdD hGeom.2.2 p hp hAbove
  have hBulk := r63b4_weightedThirdIncomingBound hp.2.1 hAbove hR hA.le hT hCont
    (by linarith only [hLo p hp]) (fun s hs => hLo _ (hSeg s (Ioo_subset_Icc_self hs))) hBound
  have hId : J p = J (a,p.2)-(∫ s in p.1..a, Q (s,p.2)) := by
    change J (a,p.2)-J p = _ at hIdentity
    linarith only [hIdentity]
  rw [show partialV G (partialV G (partialV G (weightedScalar D.radiusEps D.phiEps ce))) p = J p from rfl,hId]
  exact ((abs_sub _ _).trans (add_le_add hConeWeight' hBulk)).trans_eq (by ring)

end CriticalCollapse.RrChainA
