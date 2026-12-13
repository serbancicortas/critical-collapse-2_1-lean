module

public import CriticalCollapse.Proofs.Prio7.ConstructedThirdWeightedScalar
public import CriticalCollapse.Proofs.Prio7.HigherLapseAboveSeam
public import CriticalCollapse.Proofs.Prio7.ThirdLapseBulk
public import CriticalCollapse.Proofs.Ria279.C3PhiBackConversionSix
public import CriticalCollapse.Proofs.RrChainA.HigherScalarBelowSeam

@[expose] public section
namespace CriticalCollapse.Prio7
open Set DoubleNull GarfExact NCData Elem Ri211 Riabc272 Ria279
open Rrx294 GammaCe MiscBGB Rij276 RiEps RrChainA

/-- R63B-4 K6b–K6d (RR-63B-STEPS §5.2). Back-conversion of the
third weighted scalar jet and the bulk lapse wave estimate give the
third scalar and signed lapse rows on a common development. -/
theorem r63b4_constructedThirdScalarLapse {n : ℕ} {Λ : ℝ} (hn : 4 ≤ n) (hΛ : Λ < 0) :
    ∃ B > 0, ∃ L > 0, ∃ C > 0, ∃ U > 0, ∃ e > 0, e ≤ 1/(200*(n:ℝ)^2) ∧
    ∀ c : ℝ, c^2 = (2*(n:ℝ)-1)/(2*(n:ℝ)) →
    ∀ uIn ∈ Ico (-U) (0:ℝ), ∀ eps ∈ Ioo (0:ℝ) (min e (eps1 uIn)),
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
      let f := fun q => D.phiEps q-phi ce q
      let l := logLapseError D.OmegaEpsSq ce
      let h2 := fun v => eps*(2-eps)*
        (partialV D.domain (partialV D.domain (partialV D.domain D.radius)) (a,v)/
          partialV D.domain D.radius (a,v)-
          (partialV D.domain (partialV D.domain D.radius) (a,v)/
            partialV D.domain D.radius (a,v))^2)
      let h3 := derivWithin h2 (Icc a (epsilonSeam c Λ eps))
      ∀ p ∈ G,
        |partialV G (partialV G (partialV G f)) p| ≤ B*|p.1|^(ce^2+1)*|p.2|^(-ce^2-2) ∧
        |partialV G (partialV G (partialU G (partialV G l))) p| ≤ L*|p.1|^(ce^2)*|p.2|^(-ce^2-2) ∧
        |partialV G (partialV G (partialV G l)) p-(if a < p.2 then h3 p.2 else 0)| ≤
          C*(|p.1|^(ce^2+1)*|p.2|^(-ce^2-2)) := by
  obtain ⟨_,_,_,_,_,_,J,hJ,Q,hQ,_,_,U₁,hU₁,e₁,he₁,_,H₁⟩ :=
    r63b4_constructedFirstAndImprovedRows hn hΛ
  obtain ⟨A,hA,E,hE,_,_,_,_,P,hP,_,_,U₂,hU₂,e₂,he₂,heCap,H₂⟩ :=
    r63b4_constructedSecondScalarRows hn hΛ
  obtain ⟨R,hR,_,_,_,_,_,_,U₃,hU₃,e₃,he₃,_,H₃⟩ := r63b4_constructedThirdRadiusAndForcing hn hΛ
  obtain ⟨W,hW,U₄,hU₄,e₄,he₄,_,H₄⟩ := r63b4_constructedThirdWeightedScalarAboveSeam hn hΛ
  obtain ⟨T,hT,U₅,hU₅,e₅,he₅,_,H₅⟩ := r63b4_higherScalarBelowSeam_source hn hΛ
  obtain ⟨_,_,U₀,hU₀,e₀,he₀,_,H₀⟩ := r63b3_rowsOnPrescribedDevelopment hn hΛ
  obtain ⟨UO,hUO,HO⟩ := epsilonRegion_uniform_order hn hΛ
  obtain ⟨_,_,US,hUS,_,HS⟩ := r63b3_clippedUniform hn hΛ (C := 1) (F := 0) (by norm_num) le_rfl
  let B := A+T+(W+3*(A+Q)+2*J*(A+Q)+Q*R+Q*J+Q)
  have hB : 0 < B := by dsimp [B]; positivity
  let L := B*(1+Q)+Q+2*Q*(1+B)+2*B+Q*(1+B)+B+(|Λ|/2)*P
  have hL : 0 < L := by dsimp [L]; positivity
  let M := E+L
  obtain ⟨C,hC,UL,hUL,eL,heL,_,HL⟩ :=
    rrF1L1_higherSignedOnRegion hn hΛ (A := M) (by dsimp [M]; positivity)
  let U := min U₁ (min U₂ (min U₃ (min U₄ (min U₅ (min U₀ (min UO (min US UL)))))))
  let e := min e₂ (min e₁ (min e₃ (min e₄ (min e₅ (min e₀ (min eL (1/16)))))))
  refine ⟨B,hB,L,hL,C,hC,U,lt_min hU₁ (lt_min hU₂ (lt_min hU₃ (lt_min hU₄
    (lt_min hU₅ (lt_min hU₀ (lt_min hUO.1 (lt_min hUS hUL))))))),
    e,lt_min he₂ (lt_min he₁ (lt_min he₃ (lt_min he₄ (lt_min he₅ (lt_min he₀ (lt_min heL (by norm_num))))))),
    (min_le_left _ _).trans heCap,?_⟩
  intro c hc uIn hu eps he a G ce
  have huAbs : |uIn| ≤ U := by rw [abs_of_neg hu.2]; linarith only [hu.1]
  simp only [U,le_min_iff] at huAbs
  obtain ⟨hu₁,hu₂,hu₃,hu₄,hu₅,hu₀,huO,huS,huL⟩ := huAbs
  have hCone {b : ℝ} (hb : |uIn| ≤ b) : uIn ∈ Ico (-b) (0:ℝ) := by
    rw [abs_of_neg hu.2] at hb
    exact ⟨by linarith only [hb],hu.2⟩
  have heIn := he.2.trans_le (min_le_right e (eps1 uIn))
  have heMin := he.2.trans_le (min_le_left e (eps1 uIn))
  simp only [e,lt_min_iff] at heMin
  obtain ⟨he₂',he₁',he₃',he₄',he₅',he₀',heL',he16⟩ := heMin
  have ha := uEps_neg he.1
  obtain ⟨hIn,_,hCl⟩ := HO c hc uIn (hCone huO) eps ⟨he.1,lt_min he16 heIn⟩
  obtain ⟨D,hDB,hDG,hdB,hd,hTrace,hSecond⟩ := H₂ c hc uIn (hCone hu₂) eps ⟨he.1,lt_min he₂' heIn⟩
  change D.domainEps = G at hDG
  have hs : IsDoubleNullSolution 3 Λ G D.OmegaEpsSq D.radiusEps D.phiEps := hDG ▸ D.solutionEps
  have hSame (D' : NonCollapsingSolutionData a (epsilonSeam c Λ eps) eps Λ)
      (hG' : D'.domainEps = G)
      (hd' : HasCenterData G (phiCenterLog ce) D'.OmegaEpsSq D'.radiusEps D'.phiEps)
      (hTrace' : ∀ v, (a,v) ∈ G →
        D'.radiusEps (a,v) = bgSourceRadius hn hΛ uIn (a,v) ∧
        D'.phiEps (a,v) = (1-eps)*((c/b0c n)*bgSourceScalar hn hΛ uIn (a,v))) :
      EqOn D'.radiusEps D.radiusEps G ∧ EqOn D'.phiEps D.phiEps G := by
    have hEdge (v : ℝ) (hv : v ∈ Icc a (epsilonSeam c Λ eps)) : (a,v) ∈ G :=
      ⟨hIn.le,le_rfl,hv.1,hv.2⟩
    have hs' : IsDoubleNullSolution 3 Λ G D'.OmegaEpsSq D'.radiusEps D'.phiEps := hG' ▸ D'.solutionEps
    have h' := r63b4_prescribedRegionI_eq hΛ ha hIn.le D.hab hs' hs hd' hd
      (fun v hv => (hTrace' v (hEdge v hv)).1.trans (hTrace v (hEdge v hv)).1.symm)
      (fun v hv => (hTrace' v (hEdge v hv)).2.trans (hTrace v (hEdge v hv)).2.symm)
      (fun v hv => by change 0 < partialV G D.radiusEps (a,v)
                      rw [← hDG,D.dRadius_eq hv]
                      exact D.dRadius_pos v hv)
    exact ⟨fun p hp => (h' p hp).2.1,fun p hp => (h' p hp).2.2⟩
  obtain ⟨D₁,_,hDG₁,_,hd₁,hTrace₁,_,hFirst,⟨hGeo,hImproved⟩,_⟩ :=
    H₁ c hc uIn (hCone hu₁) eps ⟨he.1,lt_min he₁' heIn⟩
  obtain ⟨D₃,_,hDG₃,_,hd₃,hTrace₃,hRadius,_⟩ :=
    H₃ c hc uIn (hCone hu₃) eps ⟨he.1,lt_min he₃' heIn⟩
  obtain ⟨D₄,_,hDG₄,_,hd₄,hTrace₄,hWeighted⟩ :=
    H₄ c hc uIn (hCone hu₄) eps ⟨he.1,lt_min he₄' heIn⟩
  obtain ⟨hR₁,hF₁⟩ := hSame D₁ hDG₁ hd₁ hTrace₁
  obtain ⟨hR₃,_⟩ := hSame D₃ hDG₃ hd₃ hTrace₃
  obtain ⟨hR₄,hF₄⟩ := hSame D₄ hDG₄ hd₄ hTrace₄
  have hLow := H₀ c hc uIn hu.2 hu₀ eps he.1 he₀' hIn D hDG hd hTrace
  have hBelow := H₅ c hc uIn hu.2 hu₅ eps he.1 he₅' hIn D.OmegaEpsSq D.radiusEps D.phiEps hs hd
  let k := curveCoeffEps c Λ eps
  have hPar : (ce^2,k) ∈ campaignParameters n Λ :=
    r63b3srcClipped_epsParameters8 hn hΛ hc he.1.le he16.le
  obtain ⟨hcl,hch,hk⟩ := (riaBc_campaign_compact (by omega : 2 ≤ n) hΛ).2 hPar
  have hce : ce ≠ 0 := sq_pos_iff.mp (by linarith only [hcl])
  have hGk : G ⊆ regionK (ce^2) k uIn := r63b3srcClipped_epsRegion8 hce ha
  have hG0 := hGk.trans (regionK_subset_D0 hk)
  let r := D.radiusEps
  let f := fun q => D.phiEps q-phi ce q
  let w := fun q => Real.sqrt (r q)*f q
  let l := logLapseError D.OmegaEpsSq ce
  have hf3 : ContDiffOn ℝ 3 f G := hs.2.2.2.2.1.sub
    (((garfExact_smooth ce).2.of_le (by norm_num)).mono hG0)
  have hr3 : ContDiffOn ℝ 3 r G := hs.2.2.2.1.of_le (by norm_num)
  have hF : EqOn (fun q => D₁.phiEps q-phi ce q) f G :=
    fun q hq => congrArg (fun t => t-phi ce q) (hF₁ hq)
  have eqV {g g' : ℝ × ℝ → ℝ} (h : EqOn g g' G) : EqOn (partialV G g) (partialV G g') G :=
    fun _ hq => partialV_congr h hq
  have hw₄ : EqOn (fun q => Real.sqrt (D₄.radiusEps q)*(D₄.phiEps q-phi ce q)) w G :=
    fun q hq => by simp only [w,r,f,hR₄ hq,hF₄ hq]
  have hA_B : A ≤ B := by dsimp [B]; linarith only [show 0 ≤ T+W+3*(A+Q)+2*J*(A+Q)+Q*R+Q*J+Q by positivity]
  have hRows (p : ℝ × ℝ) (hp : p ∈ G) :
      |partialV G (partialV G (partialV G f)) p| ≤ B*|p.1|^(ce^2+1)*|p.2|^(-ce^2-2) ∧
      |partialV G (partialV G (partialU G (partialV G l))) p| ≤ L*|p.1|^(ce^2)*|p.2|^(-ce^2-2) := by
    let Ux := |p.1|
    let V := |p.2|
    let X := (Ux/V)^(ce^2)
    let Z := Ux^(ce^2-1/2)*V^(-ce^2-1/2)
    have hU : 0 < Ux := abs_pos.mpr ((hG0 hp).1.trans_lt (hG0 hp).2).ne
    have hV : 0 < V := abs_pos.mpr (hG0 hp).2.ne
    have hVU : V ≤ Ux := by
      dsimp only [V,Ux]
      rw [abs_of_neg (hG0 hp).2,abs_of_neg ((hG0 hp).1.trans_lt (hG0 hp).2)]
      exact neg_le_neg (hG0 hp).1
    have hX : 0 ≤ X := by dsimp [X]; positivity
    have hZ : 0 ≤ Z := by dsimp [Z]; positivity
    have hZT : Z ≤ X/V := (le_div_iff₀ hV).2 (ribB15_weights (d := ce^2) hV hVU).2.2.1
    have hpU : Ux ≤ US := by
      dsimp only [Ux]
      rw [abs_of_neg ((hG0 hp).1.trans_lt (hG0 hp).2)]
      rw [abs_of_neg hu.2] at huS
      exact (neg_le_neg hp.1).trans huS
    have hSmall : Ux^2*X ≤ 1 := by
      have ht := ((HS _ _ hPar).2.2.2.2.1 _ hU hpU).2.1
      exact ((riaEs_region_weight (sq_nonneg ce) hk (hGk hp)).trans
        (by simpa only [one_mul,epsilonK] using ht)).trans (by norm_num)
    have hr : 0 ≤ r p := (hd.1 p hp).1
    obtain ⟨_,_,_,hRU,hS₁,_,_⟩ := hGeo p hp
    change D₁.radiusEps p ≤ Ux at hRU
    change (D₁.radiusEps p)^2*X ≤ 1 at hS₁
    rw [hR₁ hp] at hRU hS₁
    have hS₂ : r p*Ux*Z*V ≤ 1 := by
      have h₁ := mul_le_mul_of_nonneg_left ((le_div_iff₀ hV).1 hZT) (show 0 ≤ r p*Ux by positivity)
      have h₂ := mul_le_mul_of_nonneg_right hRU (show 0 ≤ Ux*X by positivity)
      nlinarith only [h₁,h₂,hSmall]
    have hT₁ : Ux^(ce^2)*V^(-ce^2-1) = X/V := c2phiMain_T_weight hU hV
    have hT₂ : Ux^(ce^2+1)*V^(-ce^2-2) = X*Ux/V^2 := (ribF2_finalWeight (d := ce^2) hU hV).symm
    obtain ⟨_,_,hf₀,hfu,hfv,hfuv⟩ := hImproved p hp
    change |(fun q => D₁.phiEps q-phi ce q) p| ≤ Q*min ((D₁.radiusEps p)^3*Z) ((D₁.radiusEps p)^2*Z*V) at hf₀
    change |partialU G (fun q => D₁.phiEps q-phi ce q) p| ≤ Q*min ((D₁.radiusEps p)^2*Z) (D₁.radiusEps p*Z*V) at hfu
    change |partialV G (fun q => D₁.phiEps q-phi ce q) p| ≤ Q*(D₁.radiusEps p)^2*Z at hfv
    change |partialU G (partialV G (fun q => D₁.phiEps q-phi ce q)) p| ≤ Q*D₁.radiusEps p*Z at hfuv
    rw [hF hp,hR₁ hp] at hf₀
    rw [partialU_congr hF hp,hR₁ hp] at hfu
    rw [eqV hF hp,hR₁ hp] at hfv
    rw [partialU_congr (eqV hF) hp,hR₁ hp] at hfuv
    obtain ⟨hfvv,hfuvv,_,_,_,hΩvv,_⟩ := hSecond p hp
    change |partialV G (partialV G f) p| ≤ A*r p*(Ux^(ce^2)*V^(-ce^2-1)) at hfvv
    change |partialU G (partialV G (partialV G f)) p| ≤ A*(Ux^(ce^2)*V^(-ce^2-1)) at hfuvv
    rw [hT₁,← mul_div_assoc] at hfvv hfuvv
    have hVVV : |partialV G (partialV G (partialV G f)) p| ≤ B*Ux^(ce^2+1)*V^(-ce^2-2) := by
      by_cases hv : a < p.2
      · have hPos : 0 < r p := lt_of_le_of_ne hr
          (fun h => (hp.2.1.trans_lt hv).ne ((hd.1 p hp).2.mp h.symm))
        have hw := hWeighted p hp hv
        change |partialV G (partialV G (partialV G (fun q => Real.sqrt (D₄.radiusEps q)*(D₄.phiEps q-phi ce q)))) p| ≤
          W*Real.sqrt (D₄.radiusEps p)*Ux^(ce^2+1)*V^(-ce^2-2) at hw
        rw [eqV (eqV (eqV hw₄)) hp,hR₄ hp,mul_assoc (W*Real.sqrt (r p)),hT₂] at hw
        have hw' : |partialV G (partialV G (partialV G w)) p| ≤ W*Real.sqrt (r p)*X*Ux/V^2 :=
          hw.trans_eq (by ring)
        have hRV := (hLow p hp).2.2.2.1
        have hRV' := (hLow p hp).2.2.2.2.1
        have hrv : |partialV G r p| ≤ 1 := abs_le.mpr ⟨by linarith only [hRV],by linarith only [hRV']⟩
        have hrvv := (hFirst p hp).2.2.2.2.2.2.2.1
        change |partialV G (partialV G D₁.radiusEps) p| ≤ J*D₁.radiusEps p*(Ux/V)^(ce^2+1) at hrvv
        rw [eqV (eqV hR₁) hp,hR₁ hp,Real.rpow_add_one (div_pos hU hV).ne'] at hrvv
        have hrvv' : |partialV G (partialV G r) p| ≤ J*r p*X*Ux/V := hrvv.trans_eq (by ring)
        have hrvvv := hRadius p hp
        change |partialV G (partialV G (partialV G D₃.radiusEps)) p| ≤ R*(Ux/V)^(ce^2+2) at hrvvv
        rw [eqV (eqV (eqV hR₃)) hp,Real.rpow_add (div_pos hU hV),Real.rpow_two] at hrvvv
        have hrvvv' : |partialV G (partialV G (partialV G r)) p| ≤ R*X*(Ux/V)^2 := hrvvv.trans_eq (by ring)
        let S := Real.sqrt (r p)
        have hS : 0 < S := Real.sqrt_pos.mpr hPos
        have hS₂' : S^2 = r p := Real.sq_sqrt hr
        have hS₄ : S^4 = (r p)^2 := by rw [show S^4 = (S^2)^2 by ring,hS₂']
        have hS₆ : S^6 = (r p)^3 := by rw [show S^6 = (S^2)^3 by ring,hS₂']
        have hQ' : 0 ≤ A+Q := by positivity
        have hf₁ := (hf₀.trans (mul_le_mul_of_nonneg_left (min_le_left _ _) hQ.le)).trans_eq
          (show Q*((r p)^3*Z) = Q*S^6*Z by rw [hS₆]; ring)
        have hf₂ := (hf₀.trans (mul_le_mul_of_nonneg_left (min_le_right _ _) hQ.le)).trans_eq
          (show Q*((r p)^2*Z*V) = Q*S^4*Z*V by rw [hS₄]; ring)
        have hfv' : |partialV G f p| ≤ (A+Q)*S^4*Z := by rw [hS₄]; exact hfv.trans (by gcongr; linarith only [hA])
        have hfvv' : |partialV G (partialV G f) p| ≤ (A+Q)*S^2*X/V := by
          rw [hS₂']; exact hfvv.trans (by gcongr; linarith only [hQ])
        have hb := ribC3phi_backConversion6 hS hU hV hVU (by simpa only [hS₂'] using hRU)
          hX hZ hZT (by simpa only [hS₄] using hS₁) (by simpa only [hS₂'] using hS₂)
          hQ.le hQ' hW.le hJ.le hR.le hf₁ hf₂ hfv' hfvv' hrv (by simpa only [hS₂'] using hrvv')
          hrvvv' hw' (sqrtProduct_thirdV5 hs.2.1 hr3 hf3 hp hPos)
        have hb' : W+3*(A+Q)+2*J*(A+Q)+Q*R+Q*J+Q ≤ B := by
          dsimp only [B]; linarith only [hA,hT]
        rw [mul_assoc,hT₂]
        refine hb.trans ?_
        calc
          _ ≤ B*X*Ux/V^2 := by gcongr
          _ = _ := by ring
      · have h := (hBelow p hp (le_of_not_gt hv)).2.2.2
        exact h.trans (by gcongr; dsimp only [B]; linarith only [hA,show 0 ≤ W+3*(A+Q)+2*J*(A+Q)+Q*R+Q*J+Q by positivity])
    have hfVV : |partialV G (partialV G f) p| ≤ B*r p*X/V := hfvv.trans (by gcongr)
    have hfUVV : |partialU G (partialV G (partialV G f)) p| ≤ B*X/V := hfuvv.trans (by gcongr)
    have hfVVV : |partialV G (partialV G (partialV G f)) p| ≤ B*X*Ux/V^2 := by
      rw [mul_assoc,hT₂,← mul_div_assoc,← mul_assoc] at hVVV
      exact hVVV
    have hfU : |partialU G f p| ≤ Q*r p*Z*V :=
      (hfu.trans (mul_le_mul_of_nonneg_left (min_le_right _ _) hQ.le)).trans_eq (by ring)
    have hWave := r63b4_thirdLapseBulk hs hG0 hCl hp (by linarith only [hcl]) hch.le
      hQ.le hB.le hP.le hr hRU hSmall hS₁ hS₂ hfU hfv hfuv hfVV hfUVV hfVVV hΩvv
    exact ⟨hVVV,hWave⟩
  have hLRows (p : ℝ × ℝ) (hp : p ∈ G) :
      |partialU G (partialV G (partialV G l)) p| ≤ M*(|p.1|^(ce^2)*|p.2|^(-ce^2-1)) ∧
      |partialV G (partialV G (partialU G (partialV G l))) p| ≤ M*(|p.1|^(ce^2)*|p.2|^(-ce^2-2)) := by
    constructor
    · have h := (hSecond p hp).2.2.1
      change |partialU G (partialV G (partialV G l)) p| ≤ E*(|p.1|^(ce^2)*|p.2|^(-ce^2-1)) at h
      exact h.trans (mul_le_mul_of_nonneg_right (show E ≤ M from le_add_of_nonneg_right hL.le) (by positivity))
    · have h := (hRows p hp).2
      rw [mul_assoc] at h
      exact h.trans (mul_le_mul_of_nonneg_right (show L ≤ M from le_add_of_nonneg_left hE.le) (by positivity))
  refine ⟨D,hDB,hDG,hdB,hd,hTrace,?_⟩
  intro f' l' h2 h3 p hp
  have hSigned := HL c hc uIn (hCone huL) eps ⟨he.1,lt_min heL' heIn⟩ D hDB hDG hdB hd hLRows p hp
  exact ⟨(hRows p hp).1,(hRows p hp).2,hSigned.2⟩

end CriticalCollapse.Prio7
