module

public import CriticalCollapse.Proofs.RrChainA.ScalarSecondSource
public import CriticalCollapse.Proofs.RrChainA.WeightedSecondConeSource
public import CriticalCollapse.Proofs.RrChainA.WeightedSecondIncoming
public import CriticalCollapse.Proofs.RrChainA.ClippedScalarCarrier

@[expose] public section
namespace CriticalCollapse.RrChainA
open Set DoubleNull GarfExact NCData Elem Ria279 Ri211 Rrx294 GammaCe Riabc272 MiscBGB Rij276

/-- The K5b weighted second scalar estimate above the seam, on the
prescribed development. The boundary term is the actual T2-7 cone
weight and the integral uses the K5a mixed derivative of the same field. -/
theorem r63b4_weightedSecondAboveSeam_source {n : ℕ} {Λ : ℝ} (hn : 4 ≤ n) (hΛ : Λ < 0) :
    ∃ B > 0, ∃ U > 0, ∃ e > 0, e ≤ 1/(200*(n : ℝ)^2) ∧
    ∀ c : ℝ, c^2 = (2*(n : ℝ)-1)/(2*(n : ℝ)) →
    ∀ uIn < 0, |uIn| ≤ U →
    ∀ eps : ℝ, 0 < eps → eps < e → uIn < uEps eps →
    let a := uEps eps
    let G := regionIEps uIn a c Λ eps
    let ce := cEps c eps
    ∃ Ω r φ : ℝ × ℝ → ℝ,
      IsDoubleNullSolution 3 Λ G Ω r φ ∧ HasCenterData G (phiCenterLog ce) Ω r φ ∧
      (∀ v, (a,v) ∈ G →
        r (a,v) = bgSourceRadius hn hΛ uIn (a,v) ∧
        φ (a,v) = (1-eps)*((c/b0c n)*bgSourceScalar hn hΛ uIn (a,v))) ∧
      ∀ p ∈ G, a < p.2 →
        |partialV G (partialV G (weightedScalar r φ ce)) p| ≤
          B*r p*Real.sqrt (r p)*(|p.1|^(ce^2)*|p.2|^(-ce^2-1)) ∧
        (let f := fun q => φ q-phi ce q
         |partialV G (partialV G f) p| ≤ B*r p*|p.1|^(ce^2)*|p.2|^(-ce^2-1) ∧
         |partialU G (partialV G (partialV G f)) p| ≤ B*|p.1|^(ce^2)*|p.2|^(-ce^2-1)) := by
  obtain ⟨F,hF,UF,hUF,eF,heF,hecap,HF⟩ := r63b4_scalarSecondTransport_source hn hΛ
  obtain ⟨B₀,hB₀,UB,hUB,eB,heB,he16,HB⟩ := r63b4_secondWeightedConeBound hn hΛ
  obtain ⟨UC,hUC,eC,heC,_,HC⟩ := r63b4_sourceConeCarrier hn hΛ
  obtain ⟨_,_,UR,hUR,eR,heR,_,HR⟩ := r63b3_source hn hΛ
  let W := B₀+8*F
  let B := W+F
  have hWB : W ≤ B := le_add_of_nonneg_right hF.le
  let U := min UF (min UB (min UC UR))
  let e := min eF (min eB (min eC eR))
  refine ⟨B,by dsimp [B,W]; positivity,U,by dsimp [U]; positivity,
    e,by dsimp [e]; positivity,(min_le_left _ _).trans hecap,?_⟩
  intro c hc uIn hu hU eps he he' hi a G ce
  simp only [U,le_min_iff] at hU
  obtain ⟨hUF',hUB',hUC',hUR'⟩ := hU
  have he' : eps < eF ∧ eps < eB ∧ eps < eC ∧ eps < eR := by
    simpa only [e,lt_min_iff] using he'
  obtain ⟨heF',heB',heC',heR'⟩ := he'
  obtain ⟨Ω,r,φ,hs,hd,hcone,hFrows⟩ := HF c hc uIn hu hUF' eps he heF' hi
  obtain ⟨Ω',r',φ',hs',hd',hcone',hRrows⟩ := HR c hc uIn hu hUR' eps he heR' hi
  obtain ⟨D,hDB,hDE,hDΩ,hDr,hDφ,hdB⟩ :=
    HC c hc uIn hu hUC' eps he heC' hi Ω r φ hs hd hcone
  have ha := uEps_neg he
  obtain ⟨hc0,hc1⟩ := rrP_sourceParameterBounds hn hc
  have hShift := rrP_parameterShifts hc0 hc1 he.le (heB'.le.trans he16)
  have hce : ce ≠ 0 := sq_pos_iff.mp (by linarith only [hShift.2.2.2.1])
  have hG0 : G ⊆ D0 := (r63b3srcClipped_epsRegion8 hce ha).trans
    (regionK_subset_D0 (rrP_curveCoefficient_pos hΛ))
  have hDE0 : D.domainEps ⊆ D0 := by simpa only [hDE] using hG0
  have hEdge (v : ℝ) (hv : v ∈ Icc a (epsilonSeam c Λ eps)) : (a,v) ∈ G :=
    ⟨hi.le,le_rfl,hv.1,hv.2⟩
  have hEq := r63b4_prescribedRegionI_eq hΛ ha hi.le D.hab hs hs' hd hd'
    (fun v hv => (hcone v (hEdge v hv)).1.trans (hcone' v (hEdge v hv)).1.symm)
    (fun v hv => (hcone v (hEdge v hv)).2.trans (hcone' v (hEdge v hv)).2.symm)
    (fun v hv => (by norm_num : (0:ℝ) < 1/4).trans_le ((hRrows _ (hEdge v hv)).2.2.2.1))
  have hR (q : ℝ × ℝ) (hq : q ∈ G) : (q.2-q.1)/4 ≤ r q ∧ r q ≤ 3*(q.2-q.1)/4 := by
    obtain ⟨_,_,_,_,_,hLo,hHi,_⟩ := hRrows q hq
    rw [(hEq q hq).2.1]
    exact ⟨hLo,hHi⟩
  let f := fun q => φ q-phi ce q
  have hf : ContDiffOn ℝ 3 f G := hs.2.2.2.2.1.sub (((garfExact_smooth ce).2.of_le
    (by norm_num) : ContDiffOn ℝ 3 (phi ce) D0).mono hG0)
  have hr : ContDiffOn ℝ 3 r G := hs.2.2.2.1.of_le (by norm_num)
  refine ⟨Ω,r,φ,hs,hd,hcone,?_⟩
  intro p hp hav
  have hR0 := (hd.1 p hp).1
  let T := |p.1|^(ce^2)*|p.2|^(-ce^2-1)
  have hT : 0 ≤ T := by dsimp [T]; positivity
  have hv := (hG0 hp).2
  have hvCone := (rrP_outgoingTransportSegment hΛ hce ha hp hav.le).1
  have hseg := (rrP_outgoingTransportSegment hΛ hce ha hp hav.le).2
  have hBound := HB c eps uIn (epsilonSeam c Λ eps) hc he heB'.le hu hUB'
    D hDB hdB hDE0 p hp hav hvCone.2 (r p) (hR p hp).1
  have hBound' : |partialV G (partialV G (weightedScalar r φ ce)) (a,p.2)| ≤
      B₀*r p*Real.sqrt (r p)*T := by
    simpa only [hDE,hDr,hDφ,mul_assoc] using hBound
  have hPos (t : ℝ) (ht : t ∈ Icc p.1 a) : 0 < r (t,p.2) := by
    have hh := (hR _ (hseg t ht)).1
    linarith only [hh,ht.2,hav]
  have hGap : p.2-p.1 ≤ 4*r p := by linarith only [(hR p hp).1]
  have hBulk (t : ℝ) (ht : t ∈ Ioo p.1 a) :
      |partialU G (partialV G (partialV G (fun q => Real.sqrt (r q)*f q))) (t,p.2)| ≤
        (2*F)*Real.sqrt (r p)*T := by
    have ht' : t ∈ Icc p.1 a := Ioo_subset_Icc_self ht
    have hq := hseg t ht'
    have htV := ht.2.trans hav
    have hRcompare : r (t,p.2) ≤ 4*r p := by
      have hh := (hR (t,p.2) hq).2
      linarith only [hh,hGap,ht.1,(hd.1 p hp).1]
    have hS : Real.sqrt (r (t,p.2)) ≤ 2*Real.sqrt (r p) := by
      calc
        _ ≤ Real.sqrt (4*r p) := Real.sqrt_le_sqrt hRcompare
        _ = _ := by rw [Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 4),show Real.sqrt 4 = 2 by norm_num]
    have hPow : |t|^(ce^2) ≤ |p.1|^(ce^2) := by
      apply Real.rpow_le_rpow (abs_nonneg _)
      · rw [abs_of_neg (htV.trans hv),abs_of_neg ((hG0 hp).1.trans_lt hv)]
        exact neg_le_neg ht.1.le
      · positivity
    calc
      _ ≤ F*Real.sqrt (r (t,p.2))*|t|^(ce^2)*|p.2|^(-ce^2-1) :=
        ((hFrows (t,p.2) hq).2 htV).2.1
      _ ≤ F*(2*Real.sqrt (r p))*|p.1|^(ce^2)*|p.2|^(-ce^2-1) := by gcongr
      _ = _ := by dsimp [T]; ring
  have hOut := r63b4_weightedSecondIncomingBound hp.2.1 hav.le hs.2.1 hr hf
    hseg hPos hGap (show 0 ≤ 2*F by positivity) hT hBound' hBulk
  have hWeighted : |partialV G (partialV G (weightedScalar r φ ce)) p| ≤
      W*r p*Real.sqrt (r p)*T := by
    change |partialV G (partialV G (weightedScalar r φ ce)) (p.1,p.2)| ≤ _
    calc
      _ ≤ (B₀+4*(2*F))*r p*Real.sqrt (r p)*T := hOut
      _ = _ := by dsimp only [W]; ring
  exact ⟨hWeighted.trans (by gcongr),
    ((hFrows p hp).2 (hp.2.1.trans_lt hav)).2.2 W hWeighted⟩

end CriticalCollapse.RrChainA
