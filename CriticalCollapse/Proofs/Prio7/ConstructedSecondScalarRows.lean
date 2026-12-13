module

public import CriticalCollapse.Proofs.Prio7.JointRegionIRows
public import CriticalCollapse.Proofs.Prio7.SourceScalarForcingOutgoing
public import CriticalCollapse.Proofs.Prio7.SecondScalarConeTrace
public import CriticalCollapse.Proofs.Prio7.SecondScalarBulk
public import CriticalCollapse.Proofs.Prio7.SecondLapseBulk
public import CriticalCollapse.Proofs.Prio7.SecondLapseTransport
public import CriticalCollapse.Proofs.RrChainA.SecondLapseCrude
public import CriticalCollapse.Proofs.RrChainA.AnomalyAbsoluteIntegral
public import CriticalCollapse.Proofs.Prio7.SecondLapseAnomaly
public import CriticalCollapse.Proofs.Prio7.ClippedSecondScalarTransport

@[expose] public section
namespace CriticalCollapse.Prio7
open Set Filter Topology DoubleNull GarfExact NCData Elem Ri211 Riabc272 Ria279
open Rrx294 GammaCe MiscBGB Rij276 RiEps RrChainA
open scoped Topology

/-- R63B-4 K5e (RR-63B-STEPS §5.2). Convert the improved scalar
weights to the quotient form and use a single coefficient for the
clean physical lapse difference and its three seam contributions. -/
private theorem r63b4_physicalSecondWithSourceWeights {G : Set (ℝ × ℝ)}
    {Λ c Q B S M A0 A1 A2 : ℝ} {Ω r φ : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (hs : IsDoubleNullSolution 2 Λ G Ω r φ) (hG : G ⊆ D0) (hp : p ∈ G)
    (hc : |c| ≤ 1) (hQ : 0 ≤ Q) (hB : 0 ≤ B) (hS : 0 ≤ S) (hM : 0 ≤ M)
    (hr : 0 ≤ r p) (hRU : r p ≤ |p.1|) (hA0 : 0 ≤ A0) (hA1 : 0 ≤ A1) (hA2 : 0 ≤ A2) :
    let X := |p.1|/|p.2|
    let L := logLapseError Ω c
    let R := S+B
    let K := 2*R+Q*(R+(M+1)*R+|Λ|/2)
    let Z := K+Q+Q*(M+1)+2*R
    Ω p ≤ Q*X^(c^2) →
    |partialV G (fun q => Real.log (Ω q)) p| ≤ M/|p.2| →
    |Ω p-lapse c p| ≤ B*(r p*|p.1|^(2*c^2+1/2)*|p.2|^(-2*c^2+1/2)+lapse c p*A0) →
    |partialV G L p| ≤ B*r p*(|p.1|^(c^2+1/2)*|p.2|^(-c^2-1/2))+A1 →
    |partialV G (partialV G L) p+Λ/2| ≤ S*X^(c^2+1)+A2 →
    |partialV G (partialV G Ω) p-partialV G (partialV G (lapse c)) p| ≤
      Z*X^(2*c^2+3/2)+Z*X^(c^2)*(A2+A1/|p.2|+A0/|p.2|^2) := by
  intro X L R K Z hΩ hCrude hPhys hLv hLvv
  have hp₀ := hG hp
  have hV : 0 < |p.2| := abs_pos.mpr hp₀.2.ne
  have hU : 0 < |p.1| := abs_pos.mpr (hp₀.1.trans_lt hp₀.2).ne
  have hX : 0 ≤ X := by dsimp [X]; positivity
  have hPow (d : ℝ) : X^d = |p.1|^d*|p.2|^(-d) := by
    dsimp only [X]
    rw [Real.div_rpow hU.le hV.le,div_eq_mul_inv,← Real.rpow_neg hV.le]
  have hP₁ : X^(c^2+1/2) = |p.1|^(c^2+1/2)*|p.2|^(-c^2-1/2) := by
    rw [hPow,show -(c^2+1/2) = -c^2-1/2 by ring]
  have hP₀ : r p*|p.2| *X^(2*c^2+1/2) =
      r p*|p.1|^(2*c^2+1/2)*|p.2|^(-2*c^2+1/2) := by
    rw [hPow,show -2*c^2+1/2 = 1+(-(2*c^2+1/2)) by ring,
      Real.rpow_add hV,Real.rpow_one]
    ring
  have hGarf := (GarfEight.garfEight_lapseSize c hp₀).2.2.1
  have hGarfPos := (garfExact_solution c 2 le_rfl).2.2.2.2.2.1 p hp₀
  have hR : 0 ≤ R := by dsimp [R]; positivity
  have hRS : S ≤ R := le_add_of_nonneg_right hB
  have hRB : B ≤ R := le_add_of_nonneg_left hS
  have hPhys' : |Ω p-lapse c p| ≤ R*(r p*|p.2| *X^(2*c^2+1/2)+X^(c^2)*A0) := by
    rw [← hP₀] at hPhys
    exact hPhys.trans (mul_le_mul hRB
      (add_le_add le_rfl (mul_le_mul_of_nonneg_right hGarf hA0)) (by positivity) hR)
  have hLv' : |partialV G L p| ≤ R*r p*X^(c^2+1/2)+A1 := by
    rw [← hP₁] at hLv
    exact hLv.trans (add_le_add (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hRB hr) (by positivity)) le_rfl)
  have hLvv' := hLvv.trans (add_le_add (mul_le_mul_of_nonneg_right hRS
    (show 0 ≤ X^(c^2+1) by positivity)) le_rfl)
  have hh := r63b4_secondLapseDifferenceWithAnomalies hs hG hc hQ hR hM
    hp hr hRU hA0 hA1 hA2 hΩ hPhys' hCrude hLv' hLvv'
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hZ₀ : K ≤ Z := by
    dsimp only [Z]; linarith only [show 0 ≤ Q+Q*(M+1)+2*R by positivity]
  have hZ₁ : Q ≤ Z := by
    dsimp only [Z]; linarith only [hK,show 0 ≤ Q*(M+1)+2*R by positivity]
  have hZ₂ : Q*(M+1) ≤ Z := by
    dsimp only [Z]; linarith only [hK,show 0 ≤ Q+2*R by positivity]
  have hZ₃ : 2*R ≤ Z := by
    dsimp only [Z]; linarith only [hK,show 0 ≤ Q+Q*(M+1) by positivity]
  refine hh.trans ?_
  calc
    _ ≤ Z*X^(2*c^2+3/2)+X^(c^2)*(Z*A2+Z*A1/|p.2|+Z*A0/|p.2|^2) := by
      exact add_le_add (mul_le_mul_of_nonneg_right hZ₀ (by positivity))
        (mul_le_mul_of_nonneg_left
          (add_le_add (add_le_add (mul_le_mul_of_nonneg_right hZ₁ hA2)
            (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hZ₂ hA1) hV.le))
            (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hZ₃ hA0) (sq_nonneg _)))
          (by positivity))
    _ = _ := by ring

/-- R63B-4 K5b–K5f (RR-63B-STEPS §5.2). The second scalar and lapse
rows hold on one prescribed development. The signed outgoing lapse jet
retains the cosmological shift and the actual cone anomaly. -/
theorem r63b4_constructedSecondScalarRows {n : ℕ} {Λ : ℝ} (hn : 4 ≤ n) (hΛ : Λ < 0) :
    ∃ C > 0, ∃ E > 0, ∃ S > 0, ∃ J > 0, ∃ P > 0, ∃ Z > 0, ∃ U > 0, ∃ e > 0, e ≤ 1/(200*(n:ℝ)^2) ∧
    ∀ c : ℝ, c^2 = (2*(n : ℝ)-1)/(2*(n : ℝ)) →
    ∀ uIn ∈ Ico (-U) (0:ℝ), ∀ eps ∈ Ioo (0:ℝ) (min e (eps1 uIn)),
    let a := uEps eps
    let G := regionIEps uIn a c Λ eps
    let ce := cEps c eps
    ∃ D : NonCollapsingSolutionData a (epsilonSeam c Λ eps) eps Λ,
      D.domain = regionK (c^2) (curveCoeffEps c Λ 0) uIn ∧
      D.domainEps = G ∧
      HasCenterData D.domain (phiCenterLog c) D.OmegaSq D.radius D.phi ∧
      HasCenterData G (phiCenterLog ce) D.OmegaEpsSq D.radiusEps D.phiEps ∧
      (∀ v, (a,v) ∈ G →
        D.radiusEps (a,v) = bgSourceRadius hn hΛ uIn (a,v) ∧
        D.phiEps (a,v) = (1-eps)*((c/b0c n)*bgSourceScalar hn hΛ uIn (a,v))) ∧
      let r := D.radiusEps
      let f := fun q => D.phiEps q-phi ce q
      let L := logLapseError D.OmegaEpsSq ce
      let h1 := fun v => eps*(2-eps)*
        (partialV D.domain (partialV D.domain D.radius) (a,v)/partialV D.domain D.radius (a,v))
      let h2 := fun v => eps*(2-eps)*
        (partialV D.domain (partialV D.domain (partialV D.domain D.radius)) (a,v)/
          partialV D.domain D.radius (a,v)-
          (partialV D.domain (partialV D.domain D.radius) (a,v)/
            partialV D.domain D.radius (a,v))^2)
      ∀ p ∈ G,
        let T := |p.1|^(ce^2)*|p.2|^(-ce^2-1)
        let X := |p.1|/|p.2|
        let A0 := if a < p.2 then ∫ v in a..p.2, |h1 v| else 0
        let A1 := if a < p.2 then |h1 p.2| else 0
        let A2 := if a < p.2 then |h2 p.2| else 0
        |partialV G (partialV G f) p| ≤ C*r p*T ∧
        |partialU G (partialV G (partialV G f)) p| ≤ C*T ∧
        |partialU G (partialV G (partialV G L)) p| ≤ E*T ∧
        |partialV G (partialV G L) p+Λ/2-(if a < p.2 then h2 p.2 else 0)| ≤
          S*(|p.1|/|p.2|)^(ce^2+1) ∧
        |partialV G (partialV G (fun q => Real.log (D.OmegaEpsSq q))) p| ≤ J/|p.2|^2 ∧
        |partialV G (partialV G D.OmegaEpsSq) p| ≤
          P*X^(ce^2)/|p.2|^2 ∧
        |partialV G (partialV G D.OmegaEpsSq) p-partialV G (partialV G (lapse ce)) p| ≤
          Z*X^(2*ce^2+3/2)+Z*X^(ce^2)*(A2+A1/|p.2|+A0/|p.2|^2) := by
  obtain ⟨_,_,_,_,L₁,hL₁,J,hJ,Q,hQ,L₀,hL₀,UA,hUA,eA,heA,heCap,A⟩ :=
    r63b4_constructedFirstAndImprovedRows hn hΛ
  obtain ⟨F,hF,UF,hUF,eF,heF,_,HF⟩ := r63b4_constructedScalarForcingOutgoing hn hΛ
  obtain ⟨B,hB,UB,hUB,eB,heB,_,HB⟩ := r63b3_rowsOnPrescribedDevelopment hn hΛ
  obtain ⟨K₀,hK₀,UT,hUT,eT,heT,he16,HT⟩ := r63b4_secondScalarErrorConeTrace hn hΛ
  obtain ⟨UJ,hUJ,eJ,heJ,_,HJ⟩ := r63b4_clippedScalarCentreJets hn hΛ
  obtain ⟨UO,hUO,HO⟩ := epsilonRegion_uniform_order hn hΛ
  let M := 1+B
  have hM : 0 < M := by dsimp [M]; positivity
  obtain ⟨_,_,US,hUS,_,HS⟩ := r63b3_clippedUniform hn hΛ hM.le (F := 0) le_rfl
  let N := F+3*Q+((|Λ|/2)*B)*Q+J*Q
  let P := K₀+4*N
  let C := N+P
  let E := Q*(1+Q)+Q+Q*(1+C)+C+(|Λ|/2)*L₁
  have hE : 0 < E := by dsimp [E]; positivity
  obtain ⟨S,hS,UD,hUD,eD,heD,_,HD⟩ := r63b4_secondSignedOnRegion hn hΛ hE.le
  obtain ⟨B₂,hB₂,_,_,UH,hUH,_,HH⟩ := rrF1H_onPrescribedCone hn hΛ
  obtain ⟨K₂,hK₂,HK⟩ := rrF1L1_actualAbsorptionWeight hn hΛ
  obtain ⟨_,_,UZ,hUZ,_,HZ⟩ := r63b4_absoluteSeamIntegral hn hΛ
  let J₂ := S+B₂*K₂+|Λ|/2+1
  let P₂ := Q*(J₂+L₁^2)
  let R := S+L₀
  let Z := 2*R+Q*(R+(L₁+1)*R+|Λ|/2)+Q+Q*(L₁+1)+2*R
  let U := min UA (min UF (min UB (min UT (min UJ (min UO (min US (min UD (min UH UZ))))))))
  let e := min eA (min eF (min eB (min eT (min eJ eD))))
  have hN : 0 < N := by dsimp [N]; positivity
  have hP : 0 < P := by dsimp [P]; positivity
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨C,hC,E,hE,S,hS,J₂,by dsimp [J₂]; positivity,P₂,by dsimp [P₂,J₂]; positivity,Z,by dsimp [Z,R]; positivity,U,lt_min hUA (lt_min hUF (lt_min hUB
    (lt_min hUT (lt_min hUJ (lt_min hUO.1 (lt_min hUS (lt_min hUD (lt_min hUH hUZ)))))))),
    e,lt_min heA (lt_min heF (lt_min heB (lt_min heT (lt_min heJ heD)))),(min_le_left _ _).trans heCap,?_⟩
  intro c hc uIn hu eps he a G ce
  have hU : |uIn| ≤ U := by rw [abs_of_neg hu.2]; linarith only [hu.1]
  simp only [U,le_min_iff] at hU
  obtain ⟨huA,huF,huB,huT,huJ,huO,huS,huD,huH,huZ⟩ := hU
  have hConeRange {S : ℝ} (hS : |uIn| ≤ S) : uIn ∈ Ico (-S) (0:ℝ) := by
    rw [abs_of_neg hu.2] at hS
    exact ⟨by linarith only [hS],hu.2⟩
  have heIn := he.2.trans_le (min_le_right e (eps1 uIn))
  have heMin := he.2.trans_le (min_le_left e (eps1 uIn))
  simp only [e,lt_min_iff] at heMin
  obtain ⟨heA',heF',heB',heT',heJ',heD'⟩ := heMin
  obtain ⟨hIn,hWidths,hCl⟩ := HO c hc uIn (hConeRange huO) eps
    ⟨he.1,lt_min (heT'.trans_le he16) heIn⟩
  have ha := uEps_neg he.1
  obtain ⟨D,hDB,hDG,hdB,hd,hTrace,_,hFirst,⟨hGeo,hImproved⟩,hImprovedLapse⟩ :=
    A c hc uIn (hConeRange huA) eps ⟨he.1,lt_min heA' heIn⟩
  obtain ⟨Df,_,hDGf,_,hdf,hTracef,hForcing⟩ :=
    HF c hc uIn (hConeRange huF) eps ⟨he.1,lt_min heF' heIn⟩
  change D.domainEps = G at hDG
  change Df.domainEps = G at hDGf
  have hs : IsDoubleNullSolution 3 Λ G D.OmegaEpsSq D.radiusEps D.phiEps := hDG ▸ D.solutionEps
  have hSol := LocRi191.gtContU_solution_two hs
  have hsF : IsDoubleNullSolution 3 Λ G Df.OmegaEpsSq Df.radiusEps Df.phiEps := hDGf ▸ Df.solutionEps
  have hSame := r63b4_prescribedRegionI_eq hΛ ha hIn.le D.hab hsF hs hdf hd
    (fun v hv => by
      have hm : (a,v) ∈ G := ⟨hIn.le,le_rfl,hv.1,hv.2⟩
      exact (hTracef v hm).1.trans (hTrace v hm).1.symm)
    (fun v hv => by
      have hm : (a,v) ∈ G := ⟨hIn.le,le_rfl,hv.1,hv.2⟩
      exact (hTracef v hm).2.trans (hTrace v hm).2.symm)
    (fun v hv => by
      change 0 < partialV G D.radiusEps (a,v)
      rw [← hDG,D.dRadius_eq hv]
      exact D.dRadius_pos v hv)
  let r := D.radiusEps
  let f := fun q => D.phiEps q-phi ce q
  let W := fun p : ℝ × ℝ => |p.1|^(ce^2)*|p.2|^(-ce^2-1)
  have hROne : EqOn Df.radiusEps r G := fun p hp => (hSame p hp).2.1
  have hFCongr : EqOn (scalarForcing G Df.radiusEps ce) (scalarForcing G r ce) G := by
    intro p hp
    simp only [scalarForcing,hROne hp,partialV_congr hROne hp,partialU_congr hROne hp]
  have hFBound (p : ℝ × ℝ) (hp : p ∈ G) (hOff : p.1 < p.2) :
      |partialV G (scalarForcing G r ce) p| ≤ F*r p*W p := by
    have h := hForcing p hp hOff
    have haFold : uEps eps = a := rfl
    have hGFold : regionIEps uIn a c Λ eps = G := rfl
    have hcFold : cEps c eps = ce := rfl
    simpa only [haFold,hGFold,hcFold,hROne hp,partialV_congr hFCongr hp,W,mul_assoc] using h
  have hLow := HB c hc uIn hu.2 huB eps he.1 heB' hIn D hDG hd hTrace
  let K := curveCoeffEps c Λ eps
  have hparam : (ce^2,K) ∈ campaignParameters n Λ :=
    r63b3srcClipped_epsParameters8 hn hΛ hc he.1.le (heT'.le.trans he16)
  obtain ⟨hcLo,hcHi,hK⟩ := (riaBc_campaign_compact (by omega : 2 ≤ n) hΛ).2 hparam
  have hcNe : ce ≠ 0 := sq_pos_iff.mp (by linarith only [hcLo])
  have hGk : G ⊆ regionK (ce^2) K uIn := r63b3srcClipped_epsRegion8 hcNe ha
  have hG0 : G ⊆ D0 := hGk.trans (regionK_subset_D0 hK)
  have hr3 : ContDiffOn ℝ 3 r G := hs.2.2.2.1.of_le (by norm_num)
  have hf3 : ContDiffOn ℝ 3 f G := hs.2.2.2.2.1.sub
    (((garfExact_smooth ce).2.of_le (by norm_num)).mono hG0)
  have hJets := HJ c hc uIn hu.2 huJ eps he.1 heJ' hIn _ _ _ hs hd
  have hWave : EqOn (fun p => 2*r p*partialU G (partialV G f) p)
      (fun p => scalarForcing G r ce p-partialU G r p*partialV G f p-
        partialV G r p*partialU G f p) G := by
    intro p hp
    rcases hp.2.2.1.lt_or_eq with hOff | hAxis
    · linarith only [rr63aC1_differenceWave (c := ce) hSol hG0 hp hOff]
    · have hr : r p = 0 := (hd.1 p hp).2.mpr hAxis
      have hZ : scalarForcing G r ce p = 0 := by
        have h := (hImproved p hp).1
        change |scalarForcing G r ce p| ≤ Q*(r p)^2*_ at h
        rw [hr,zero_pow (by decide : (2:ℕ) ≠ 0),mul_zero,zero_mul] at h
        exact abs_nonpos_iff.mp h
      have hId : p = (p.1,p.1) := Prod.ext rfl hAxis.symm
      have h := hJets p.1 (hId ▸ hp)
      rw [← hId] at h
      change 2*r p*partialU G (partialV G f) p =
        scalarForcing G r ce p-partialU G r p*partialV G f p-partialV G r p*partialU G f p
      rw [hr,h.1,h.2.1,hZ]
      ring
  have hSmall (p : ℝ × ℝ) (hp : p ∈ G) :
      M*|p.1|^2*(|p.1|/|p.2|)^(ce^2) ≤ 1/64 := by
    have hNeg := (hGk hp).2.1
    have hx : |p.1| ≤ US := by
      rw [abs_of_neg hNeg]
      rw [abs_of_neg hu.2] at huS
      exact (neg_le_neg hp.1).trans huS
    have h := ((HS _ _ hparam).2.2.2.2.1 _ (abs_pos.mpr hNeg.ne) hx).2.1
    simpa only [mul_assoc] using
      (mul_le_mul_of_nonneg_left (riaEs_region_weight (sq_nonneg ce) hK (hGk hp)) hM.le).trans h
  have hBulk (p : ℝ × ℝ) (hp : p ∈ G) (hOff : p.1 < p.2) :
      |partialU G (fun q => Real.sqrt (r q)*partialV G (partialV G f) q) p| ≤
        (N/2)*Real.sqrt (r p)*W p ∧
      (∀ E ≥ 0, |partialV G (partialV G f) p| ≤ E*r p*W p →
        |partialU G (partialV G (partialV G f)) p| ≤ (N+E)*W p) := by
    have hR : 0 < r p := lt_of_le_of_ne (hd.1 p hp).1
      (fun h => hOff.ne ((hd.1 p hp).2.mp h.symm))
    have hV : 0 < |p.2| := abs_pos.mpr (hG0 hp).2.ne
    have hU : 0 < |p.1| := abs_pos.mpr (hOff.trans (hG0 hp).2).ne
    have hVU : |p.2| ≤ |p.1| := by
      rw [abs_of_neg (hG0 hp).2,abs_of_neg (hOff.trans (hG0 hp).2)]
      exact neg_le_neg hOff.le
    let X := (|p.1|/|p.2|)^(ce^2)
    let Z := |p.1|^(ce^2-1/2)*|p.2|^(-ce^2-1/2)
    have hX : 0 ≤ X := by dsimp [X]; positivity
    have hZ : 0 ≤ Z := by dsimp [Z]; positivity
    have hW : 0 ≤ W p := by dsimp [W]; positivity
    have hX1 : 1 ≤ X := Real.one_le_rpow ((one_le_div hV).2 hVU) (sq_nonneg ce)
    have hT : W p = X/|p.2| := c2phiMain_T_weight hU hV
    have hZT : Z ≤ X/|p.2| := by
      dsimp only [Z]
      rw [c2phiL_scalar_weight hU hV]
      have hh := mul_le_mul_of_nonneg_left
        (c2phiMain_backgroundWeights (d := ce^2) hV hVU (by linarith only [hcLo])).1 hX
      convert hh using 1 <;> ring
    have hRcap := (hGeo p hp).2.2.2.1
    have hU2 : |p.1|^2*X ≤ 1 := by
      have hh := hSmall p hp
      have hm := mul_le_mul_of_nonneg_right (show 1 ≤ M by dsimp [M]; linarith only [hB])
        (show 0 ≤ |p.1|^2*X by positivity)
      nlinarith only [hh,hm]
    have hS1 := (hGeo p hp).2.2.2.2.1
    have hS2 : r p*|p.1| *Z*|p.2| ≤ 1 := by
      have hz := (ribB15_weights (d := ce^2) hV hVU).2.2.1
      have h₁ := mul_le_mul_of_nonneg_left hz (show 0 ≤ r p*|p.1| by positivity)
      have h₂ := mul_le_mul_of_nonneg_right hRcap (show 0 ≤ |p.1| *X by positivity)
      nlinarith only [h₁,h₂,hU2]
    obtain ⟨_,_,_,hVLo,hVHi,_,_,_,_,_,_,_,_,_,_,hRu,_,_,_,_,hΩ,_,_⟩ := hLow p hp
    have hRv : |partialV G r p| ≤ 3/4 := abs_le.mpr ⟨by linarith only [hVLo],hVHi⟩
    have hRu' : |partialU G r p| ≤ 3/4 := by
      have hm := hRu.trans (mul_le_mul_of_nonneg_left (min_le_right _ _) hB.le)
      have hb : p.2-p.1 ≤ |p.1| := by
        rw [abs_of_neg (hOff.trans (hG0 hp).2)]
        linarith only [(hG0 hp).2]
      have hm' := mul_le_mul_of_nonneg_right hb (show 0 ≤ B*|p.1| by positivity)
      have hn' := mul_le_mul_of_nonneg_left hX1 (show 0 ≤ M*|p.1|^2 by positivity)
      have hbM := mul_le_mul_of_nonneg_right (show B ≤ M by dsimp [M]; linarith)
        (sq_nonneg |p.1|)
      have hSm := hSmall p hp
      apply abs_le.mpr
      obtain ⟨hL,hH⟩ := abs_le.mp hm
      constructor <;> nlinarith only [hm',hn',hbM,hSm,hL,hH]
    have hRuv : |partialU G (partialV G r) p| ≤ ((|Λ|/2)*B)*r p*X := by
      have hh : partialU G (partialV G r) p = (Λ/2)*D.OmegaEpsSq p*r p := by
        linear_combination (hSol.2.2.2.2.2.2 p hp).2.1/2
      rw [hh,abs_mul,abs_mul,abs_div,abs_of_pos (by norm_num : (0:ℝ) < 2),
        abs_of_pos (hs.2.2.2.2.2.1 p hp),abs_of_pos hR]
      exact (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hΩ (by positivity : 0 ≤ |Λ|/2)) hR.le).trans_eq (by ring)
    have hRvv := (hFirst p hp).2.2.2.2.2.2.2.1
    have hNext : (|p.1|/|p.2|)^(ce^2+1) = X*|p.1|/|p.2| := by
      dsimp only [X]
      rw [Real.rpow_add_one (div_pos hU hV).ne']
      ring
    have hRvv' : |partialV G (partialV G r) p| ≤ J*r p*X*|p.1|/|p.2| := by
      exact hRvv.trans_eq (by rw [hNext]; ring)
    obtain ⟨_,_,_,hUj,hVj,hUV⟩ := hImproved p hp
    have hUj' : |partialU G f p| ≤ Q*r p*Z*|p.2| :=
      (hUj.trans (mul_le_mul_of_nonneg_left (min_le_right _ _) hQ.le)).trans_eq (by ring)
    have hF' : |partialV G (scalarForcing G r ce) p| ≤ F*r p*X/|p.2| := by
      rw [mul_div_assoc,← hT]
      exact hFBound p hp hOff
    have hNum := c2phiMain_secondNumerator hR.le hU.le hV hX hZ hQ.le hF.le
      (show 0 ≤ (|Λ|/2)*B by positivity) hJ.le hZT hS1 hS2
      hF' hRv hUV hVj hUj' hRuv hRvv' rfl
    have hNum' : _ ≤ N*r p*W p := hNum.trans_eq (by rw [hT]; ring)
    have hh := r63b4_secondScalarBulk hs.2.1 hr3 hf3 hWave hp (hCl hp) hR hN.le hRu' hNum'
    exact ⟨hh.1,fun E hE => hh.2 E hE hW⟩
  have hEst (p : ℝ × ℝ) (hp : p ∈ G) (hOff : p.1 < p.2) :
      |partialV G (partialV G f) p| ≤ P*r p*W p ∧
      |partialU G (partialV G (partialV G f)) p| ≤ C*W p := by
    let b := min p.2 a
    let w := fun q => Real.sqrt (r q)*partialV G (partialV G f) q
    have hR : 0 < r p := lt_of_le_of_ne (hd.1 p hp).1
      (fun h => hOff.ne ((hd.1 p hp).2.mp h.symm))
    have hW : 0 ≤ W p := by dsimp [W]; positivity
    have hb : p.1 ≤ b := le_min hp.2.2.1 hp.2.1
    have hSeg (s : ℝ) (hs : s ∈ Icc p.1 b) : (s,p.2) ∈ G :=
      r63b3srcClipped_epsContainment7 ha hp
        (show (s,p.2) ∈ clippedDelta7 p.1 p.2 a from ⟨hs.1,hs.2,le_rfl⟩)
    have hPos (s : ℝ) (hs : s ∈ Ioo p.1 b) : 0 < r (s,p.2) := by
      have hn := hs.2.trans_le (min_le_left _ _)
      exact (div_pos (sub_pos.mpr hn) (by norm_num : (0:ℝ) < 4)).trans_le
        (hGeo _ (hSeg s ⟨hs.1.le,hs.2.le⟩)).1
    have hTraceW : |w (b,p.2)| ≤ K₀*r p*Real.sqrt (r p)*W p := by
      by_cases hv : a < p.2
      · have hTop := ((r63b3_regionIEps_compactPast (uIn := uIn) (c := c) (Λ := Λ)
          (eps := eps) ha).2.1 hp).2.2.2
        have hDE : D.domainEps ⊆ D0 := hDG.symm ▸ hG0
        have hh := HT c eps uIn _ hc he.1 heT'.le hu.2 huT D hDB hdB hDE p hp hv hTop
          (r p) (hGeo p hp).1
        change |Real.sqrt (r (a,p.2))*partialV D.domainEps (partialV D.domainEps f) (a,p.2)| ≤ _ at hh
        rw [hDG] at hh
        simpa only [b,min_eq_right hv.le,w,W] using hh
      · have hbb : b = p.2 := min_eq_left (le_of_not_gt hv)
        have hz : r (b,p.2) = 0 := (hd.1 _ (hSeg b ⟨hb,le_rfl⟩)).2.mpr hbb
        simp only [w,hz,Real.sqrt_zero,zero_mul,abs_zero]
        positivity
    have hBulkW (s : ℝ) (hsI : s ∈ Ioo p.1 b) :
        |partialU G w (s,p.2)| ≤ N*Real.sqrt (r p)*W p := by
      have hMem := hSeg s ⟨hsI.1.le,hsI.2.le⟩
      have hOff' := hsI.2.trans_le (min_le_left _ _)
      have hBnd := (hBulk (s,p.2) hMem hOff').1
      have hRup := (hLow (s,p.2) hMem).2.2.2.2.2.2.1
      have hRlo := (hGeo p hp).1
      have hRadius : r (s,p.2) ≤ 4*r p := by linarith only [hRup,hRlo,hsI.1,hOff]
      have hSqrt := Real.sqrt_le_sqrt hRadius
      rw [Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 4),show Real.sqrt (4:ℝ) = 2 by norm_num] at hSqrt
      have hA : |s| ≤ |p.1| := by
        rw [abs_of_neg (hOff'.trans (hG0 hp).2),abs_of_neg (hOff.trans (hG0 hp).2)]
        exact neg_le_neg hsI.1.le
      have hWeight : W (s,p.2) ≤ W p :=
        mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (abs_nonneg _) hA (sq_nonneg ce))
          (Real.rpow_nonneg (abs_nonneg _) _)
      calc
        _ ≤ (N/2)*Real.sqrt (r (s,p.2))*W (s,p.2) := hBnd
        _ ≤ (N/2)*(2*Real.sqrt (r p))*W p := by gcongr
        _ = _ := by ring
    have hGap : p.2-p.1 ≤ 4*r p := by linarith only [(hGeo p hp).1]
    have hV := r63b4_clippedSecondScalarTransport hs.2.1 hr3 hf3 hR hW hN.le hGap
      hb hSeg hPos hTraceW hBulkW
    exact ⟨hV,(hBulk p hp hOff).2 P hP.le hV⟩
  have hSecond (p : ℝ × ℝ) (hp : p ∈ G) :
      |partialV G (partialV G f) p| ≤ C*r p*W p ∧
      |partialU G (partialV G (partialV G f)) p| ≤ C*W p := by
    have hP_le : P ≤ C := le_add_of_nonneg_left hN.le
    rcases hp.2.2.1.lt_or_eq with hOff | hAxis
    · exact ⟨(hEst p hp hOff).1.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hP_le (hd.1 p hp).1) (by dsimp [W]; positivity)),
        (hEst p hp hOff).2⟩
    · have hId : p = (p.1,p.1) := Prod.ext rfl hAxis.symm
      have hj := (hJets p.1 (hId ▸ hp)).2.2.2
      rw [← hId] at hj
      refine ⟨by
        rw [hj,abs_zero]
        exact mul_nonneg (mul_nonneg hC.le (hd.1 p hp).1) (by dsimp [W]; positivity),?_⟩
      let b := vCurveEps c Λ eps p.1
      have hb : p.1 < b := hWidths p.1 ⟨hp.1,hp.2.1⟩
      have hSeg (t : ℝ) (ht : t ∈ Icc p.1 b) : (p.1,t) ∈ G :=
        ⟨hp.1,hp.2.1,ht.1,ht.2⟩
      have hV2 := contDiffOn_partialV (n := 1) (contDiffOn_partialV (n := 2) hf3 hs.2.1) hs.2.1
      have hUV2 := contDiffOn_partialU (n := 0) hV2 hs.2.1
      have hc₁ : ContinuousOn (fun t => |partialU G (partialV G (partialV G f)) (p.1,t)|)
          (Icc p.1 b) :=
        (hUV2.continuousOn.comp (by fun_prop) hSeg).abs
      have hc₀ : ContinuousOn (fun t : ℝ => |t|^(-ce^2-1)) (Icc p.1 b) :=
        continuousOn_id.abs.rpow_const (fun t ht => Or.inl
          (abs_pos.mpr (hG0 (hSeg t ht)).2.ne).ne')
      have hc₂ : ContinuousOn (fun t => C*W (p.1,t)) (Icc p.1 b) := by
        simpa only [Pi.mul_def,W,mul_assoc] using
          (continuousOn_const (c := C*|p.1|^(ce^2))).mul hc₀
      have hClose : closure (Ioc p.1 b) = Icc p.1 b := closure_Ioc hb.ne
      have hI (t : ℝ) (ht : t ∈ Ioc p.1 b) :
          |partialU G (partialV G (partialV G f)) (p.1,t)| ≤ C*W (p.1,t) :=
        (hEst (p.1,t) (hSeg t ⟨ht.1.le,ht.2⟩) ht.1).2
      have hc := le_on_closure hI (by simpa only [hClose] using hc₁)
        (by simpa only [hClose] using hc₂)
      rw [hId]
      exact hc (show p.1 ∈ closure (Ioc p.1 b) from by rw [hClose]; exact ⟨le_rfl,hb.le⟩)
  let L := logLapseError D.OmegaEpsSq ce
  have hLapse (p : ℝ × ℝ) (hp : p ∈ G) :
      |partialU G (partialV G (partialV G L)) p| ≤ E*W p := by
    let X := (|p.1|/|p.2|)^(ce^2)
    let Z := |p.1|^(ce^2-1/2)*|p.2|^(-ce^2-1/2)
    have hV : 0 < |p.2| := abs_pos.mpr (hG0 hp).2.ne
    have hU : 0 < |p.1| := abs_pos.mpr (hp.2.2.1.trans_lt (hG0 hp).2).ne
    have hVU : |p.2| ≤ |p.1| := by
      rw [abs_of_neg (hG0 hp).2,abs_of_neg (hp.2.2.1.trans_lt (hG0 hp).2)]
      exact neg_le_neg hp.2.2.1
    have hT : W p = X/|p.2| := c2phiMain_T_weight hU hV
    have hR := (hd.1 p hp).1
    have hRU := (hGeo p hp).2.2.2.1
    have hS₁ := (hGeo p hp).2.2.2.2.1
    have hS₂ : r p*|p.1| *Z*|p.2| ≤ 1 := by
      have hX : 0 ≤ X := by dsimp [X]; positivity
      have hU2 : |p.1|^2*X ≤ 1 := by
        have hh := hSmall p hp
        have hm := mul_le_mul_of_nonneg_right (show 1 ≤ M by dsimp [M]; linarith only [hB])
          (show 0 ≤ |p.1|^2*X by positivity)
        nlinarith only [hh,hm]
      have hz := (ribB15_weights (d := ce^2) hV hVU).2.2.1
      have h₁ := mul_le_mul_of_nonneg_left hz (show 0 ≤ r p*|p.1| by positivity)
      have h₂ := mul_le_mul_of_nonneg_right hRU (show 0 ≤ |p.1| *X by positivity)
      nlinarith only [h₁,h₂,hU2]
    obtain ⟨_,_,_,hUj,hVj,hUV⟩ := hImproved p hp
    have hUj' : |partialU G f p| ≤ Q*r p*Z*|p.2| :=
      (hUj.trans (mul_le_mul_of_nonneg_left (min_le_right _ _) hQ.le)).trans_eq (by ring)
    have hV2 : |partialV G (partialV G f) p| ≤ C*r p*X/|p.2| := by
      rw [mul_div_assoc,← hT]
      exact (hSecond p hp).1
    have hh := r63b4_secondLapseBulk hs hG0 hp (hCl hp) (by linarith only [hcLo])
      hcHi.le hQ.le hC.le hL₁.le hR hRU hS₁ hS₂ hUV hVj hUj' hV2
      (hFirst p hp).2.2.2.2.1
    change _ ≤ E*W p
    rw [hT,← mul_div_assoc]
    exact hh
  refine ⟨D,hDB,hDG,hdB,hd,hTrace,?_⟩
  intro r' f' L' h1 h2 p hp T X A0 A1 A2
  have hSigned := HD c hc uIn (hConeRange huD) eps ⟨he.1,lt_min heD' heIn⟩
    D hDB hDG hdB hd hLapse p hp
  refine ⟨(hSecond p hp).1,(hSecond p hp).2,hLapse p hp,hSigned,?_⟩
  have he₁ := heT'.le.trans he16
  have hV : 0 < |p.2| := abs_pos.mpr (hG0 hp).2.ne
  have hU₁ : |p.1| ≤ 1 := by
    rw [abs_of_neg (hp.2.1.trans_lt ha)]
    have hUcut := (hConeRange huO).1
    linarith only [hp.1,hUcut,hUO.2]
  have hAn : |if a < p.2 then h2 p.2 else 0| ≤ B₂*K₂/|p.2|^2 := by
    by_cases hAbove : a < p.2
    · rw [ite_eq_left hAbove]
      have hTop := ((r63b3_regionIEps_compactPast (uIn := uIn) (c := c) (Λ := Λ)
        (eps := eps) ha).2.1 hp).2.2.2
      have h := ((HH c uIn eps hc hu.2 huH he.1 he₁ D hDB hdB).1 p.2
        ⟨hAbove.le,hTop⟩).2.2.2.2.2.1
      have hPow : |p.2|^(-c^2-2) = |p.2|^(-c^2)/|p.2|^2 := by
        rw [Real.rpow_sub hV,Real.rpow_two]
      rw [hPow] at h
      have hW := (HK c eps uIn hc he.1 he₁ p hp).1.trans (HK c eps uIn hc he.1 he₁ p hp).2
      have hW' := hW.trans (mul_le_of_le_one_right hK₂.le (he₁.trans (by norm_num)))
      calc
        _ ≤ B₂*eps*|a|^(c^2+2)*(|p.2|^(-c^2)/|p.2|^2) := h
        _ = (B₂*(eps*|a|^(c^2+2)*|p.2|^(-c^2)))/|p.2|^2 := by ring
        _ ≤ _ := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hW' hB₂.le) (sq_nonneg _)
    · rw [ite_eq_right hAbove,abs_zero]
      positivity
  have hErr : |partialV G (partialV G L) p+Λ/2| ≤
      S*(|p.1|/|p.2|)^(ce^2+1)+(B₂*K₂)/|p.2|^2 := by
    have h := abs_add_le
      (partialV G (partialV G L) p+Λ/2-(if a < p.2 then h2 p.2 else 0))
      (if a < p.2 then h2 p.2 else 0)
    rw [sub_add_cancel] at h
    exact h.trans (add_le_add hSigned hAn)
  have hCrude := r63b4_crudeSecondOutgoingLapse hSol hG0 hcHi.le hS.le hp hU₁
    (hGeo p hp).2.2.2.2.2.2 (hFirst p hp).2.2.2.1 hErr
  refine ⟨hCrude.1,hCrude.2,?_⟩
  have hceAbs : |ce| ≤ 1 := by
    rw [← sq_le_sq₀ (abs_nonneg ce) zero_le_one,sq_abs,one_pow]
    exact hcHi.le
  have hTop := ((r63b3_regionIEps_compactPast (uIn := uIn) (c := c) (Λ := Λ)
    (eps := eps) ha).2.1 hp).2.2.2
  let H := if a < p.2 then eps*(2-eps)*Real.log (2*partialV D.domain D.radius (a,p.2)) else 0
  have hA0 : 0 ≤ A0 ∧ |H| = A0 := by
    by_cases hv : a < p.2
    · dsimp only [A0,H]
      rw [ite_eq_left hv,ite_eq_left hv]
      obtain ⟨hh,hn,_⟩ := HZ c uIn a (epsilonSeam c Λ eps) eps hc hu.2 huZ he.1.le
        (he₁.trans (by norm_num)) D hDB hdB p.2 ⟨hv.le,hTop⟩
      change (∫ v in a..p.2, |h1 v|) = _ at hh
      rw [hh,abs_of_nonneg hn]
      exact ⟨hn,rfl⟩
    · simp only [A0,H,ite_eq_right hv,abs_zero,le_refl,and_self]
  have hA1 : 0 ≤ A1 := by dsimp only [A1]; split <;> positivity
  have hA2 : 0 ≤ A2 := by dsimp only [A2]; split <;> positivity
  obtain ⟨_,hLv,hPhys⟩ := hImprovedLapse p hp
  have hLvv : |partialV G (partialV G L) p+Λ/2| ≤ S*X^(ce^2+1)+A2 := by
    have h := abs_add_le
      (partialV G (partialV G L) p+Λ/2-(if a < p.2 then h2 p.2 else 0))
      (if a < p.2 then h2 p.2 else 0)
    rw [sub_add_cancel,show |if a < p.2 then h2 p.2 else 0| = A2 from by
      dsimp only [A2]; split <;> simp] at h
    exact h.trans (add_le_add hSigned le_rfl)
  change |D.OmegaEpsSq p-lapse ce p| ≤
    L₀*(r p*|p.1|^(2*ce^2+1/2)*|p.2|^(-2*ce^2+1/2)+lapse ce p*|H|) at hPhys
  rw [hA0.2] at hPhys
  exact r63b4_physicalSecondWithSourceWeights hSol hG0 hp hceAbs hQ.le hL₀.le hS.le hL₁.le
    (hd.1 p hp).1 (hGeo p hp).2.2.2.1 hA0.1 hA1 hA2
    (hGeo p hp).2.2.2.2.2.2 (hFirst p hp).2.2.2.1
    hPhys hLv hLvv

end CriticalCollapse.Prio7
