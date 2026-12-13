module

public import CriticalCollapse.Proofs.Prio7.ConstructedSecondScalarRows
public import CriticalCollapse.Proofs.Prio7.AnomalySecondRadiusWeight
public import CriticalCollapse.Proofs.Prio7.ThirdRadiusPointwise
public import CriticalCollapse.Proofs.Prio7.WeightedSecondMixedJet
public import CriticalCollapse.Proofs.Prio7.ScalarForcingSecondOutgoingJet
public import CriticalCollapse.Proofs.Ria279.C3PhiPointwiseSix

@[expose] public section
namespace CriticalCollapse.Prio7
open Set DoubleNull GarfExact NCData Elem Ri211 Riabc272 Ria279
open Rrx294 GammaCe MiscBGB Rij276 RiEps RrChainA

/-- R63B-4 K5a, K5g and K6a (RR-63B-STEPS §5.2). On the prescribed
Region I development, the third-radius weight holds through the centre
and the commuted scalar forcing and weighted scalar estimates hold at
positive radius. -/
theorem r63b4_constructedThirdRadiusAndForcing {n : ℕ} {Λ : ℝ} (hn : 4 ≤ n) (hΛ : Λ < 0) :
    ∃ B > 0, ∃ N > 0, ∃ N₂ > 0, ∃ W > 0, ∃ U > 0, ∃ e > 0, e ≤ 1/(200*(n:ℝ)^2) ∧
    ∀ c : ℝ, c^2 = (2*(n : ℝ)-1)/(2*(n : ℝ)) →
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
      (∀ p ∈ G,
        |partialV G (partialV G (partialV G D.radiusEps)) p| ≤
          B*(|p.1|/|p.2|)^(ce^2+2)) ∧
      ∀ p ∈ G, p.1 < p.2 →
        let r := D.radiusEps
        let f := fun q => D.phiEps q-phi ce q
        let g := fun q => Real.sqrt (r q)*f q
        |partialU G (partialV G (partialV G g)) p| ≤
          N*Real.sqrt (r p)*|p.1|^(ce^2)*|p.2|^(-ce^2-1) ∧
        |partialV G (partialV G (scalarForcing G r ce)) p| ≤
          N₂*|p.1|^(ce^2+1)*|p.2|^(-ce^2-2) ∧
        |partialV G (partialV G (partialU G (partialV G g))) p| ≤
          W*(r p)^(-(1:ℝ)/2)*|p.1|^(ce^2+1)*|p.2|^(-ce^2-2) := by
  obtain ⟨_,_,_,_,L,hL,J,hJ,Q,hQ,_,_,U₁,hU₁,e₁,he₁,heCap,H₁⟩ :=
    r63b4_constructedFirstAndImprovedRows hn hΛ
  obtain ⟨A,hA,_,_,S,hS,M,hM,P,hP,_,_,U₂,hU₂,e₂,he₂,_,H₂⟩ :=
    r63b4_constructedSecondScalarRows hn hΛ
  obtain ⟨B,hB,U₃,hU₃,e₃,he₃,_,H₃⟩ := r63b4_secondAnomalyThirdRadiusWeight hn hΛ
  obtain ⟨C,hC,U₀,hU₀,e₀,he₀,_,H₀⟩ := r63b3_rowsOnPrescribedDevelopment hn hΛ
  obtain ⟨F,hFpos,UF,hUF,eF,heF,_,HF⟩ := r63b4_constructedScalarForcingOutgoing hn hΛ
  let C' := 64*C
  let Ksmall := 1+C'
  have hKsmall : 0 < Ksmall := by dsimp [Ksmall,C']; positivity
  obtain ⟨_,_,US,hUS,_,HS⟩ := r63b3_clippedUniform hn hΛ (F := 0) hKsmall.le le_rfl
  obtain ⟨UO,hUO,HO⟩ := epsilonRegion_uniform_order hn hΛ
  let U := min U₁ (min U₂ (min U₃ (min U₀ (min UF (min US UO)))))
  let e := min e₁ (min e₂ (min e₃ (min e₀ (min eF (1/16)))))
  let E := S+B+|Λ|/2
  let R := (C'*(1+Q)^2+Q+Q^2/2)+2*(C'*(1+Q)*(1+A)+2*Q*(1+A)+2*A)+(J*L+C'*M+E/2)
  let M₁ := (|Λ|/2)*C'
  let B' := Q+A
  let CP := 2*C'+(|Λ|/2)*C'
  let CQ := 2*C'+J
  let CS := J+2*C'
  let CW := (|Λ|/2)*(L+3*C'/4)
  let N₂ := CS+CW+2*CP+4*C'+CS+R+2*CQ
  let N := (3/2)*A+4*Q+2*M₁*Q+3*J*Q
  let W := (N₂+F+Q+Q*J)+(|Λ|/4)*(3*B'*C'+2*B'*L+2*Q*(J+1)*C'+2*Q*L+Q*P)+
    (B'+4*B'*(M₁+J+2)+2*Q*(6*J+2*M₁*J+R+3*M₁+4))
  have hRConst : 0 < R := by dsimp [R,C',E]; positivity
  have hN₂ : 0 < N₂ := by dsimp [N₂,CS,CW,CP,CQ,C']; positivity
  refine ⟨R,hRConst,N,by dsimp [N,M₁,C']; positivity,N₂,hN₂,W,by dsimp [W,B',M₁,C']; positivity,
    U,lt_min hU₁ (lt_min hU₂ (lt_min hU₃ (lt_min hU₀ (lt_min hUF (lt_min hUS hUO.1))))),
    e,lt_min he₁ (lt_min he₂ (lt_min he₃ (lt_min he₀ (lt_min heF (by norm_num))))),
    (min_le_left _ _).trans heCap,?_⟩
  intro c hc uIn hu eps he a G ce
  have huAbs : |uIn| ≤ U := by rw [abs_of_neg hu.2]; linarith only [hu.1]
  have hCuts := huAbs
  simp only [U,le_min_iff] at hCuts
  obtain ⟨hu₁,hu₂,hu₃,hu₀,huF,huS,huO⟩ := hCuts
  have hCone {b : ℝ} (hb : |uIn| ≤ b) : uIn ∈ Ico (-b) (0:ℝ) := by
    rw [abs_of_neg hu.2] at hb
    exact ⟨by linarith only [hb],hu.2⟩
  have heIn := he.2.trans_le (min_le_right e (eps1 uIn))
  have heMin := he.2.trans_le (min_le_left e (eps1 uIn))
  simp only [e,lt_min_iff] at heMin
  obtain ⟨he₁',he₂',he₃',he₀',heF',he16⟩ := heMin
  have ha := uEps_neg he.1
  obtain ⟨hIn,_,hCl⟩ := HO c hc uIn (hCone huO) eps ⟨he.1,lt_min he16 heIn⟩
  obtain ⟨D,hDB,hDG,hdB,hd,hTrace,hSecond⟩ :=
    H₂ c hc uIn (hCone hu₂) eps ⟨he.1,lt_min he₂' heIn⟩
  obtain ⟨D₁,_,hDG₁,_,hd₁,hTrace₁,_,hFirst,⟨hGeo,hImproved⟩,_⟩ :=
    H₁ c hc uIn (hCone hu₁) eps ⟨he.1,lt_min he₁' heIn⟩
  change D.domainEps = G at hDG
  change D₁.domainEps = G at hDG₁
  have hs : IsDoubleNullSolution 3 Λ G D.OmegaEpsSq D.radiusEps D.phiEps := hDG ▸ D.solutionEps
  have hs₁ : IsDoubleNullSolution 3 Λ G D₁.OmegaEpsSq D₁.radiusEps D₁.phiEps := hDG₁ ▸ D₁.solutionEps
  have hEdge (v : ℝ) (hv : v ∈ Icc a (epsilonSeam c Λ eps)) : (a,v) ∈ G :=
    ⟨hIn.le,le_rfl,hv.1,hv.2⟩
  have hSame := r63b4_prescribedRegionI_eq hΛ ha hIn.le D.hab hs₁ hs hd₁ hd
    (fun v hv => (hTrace₁ v (hEdge v hv)).1.trans (hTrace v (hEdge v hv)).1.symm)
    (fun v hv => (hTrace₁ v (hEdge v hv)).2.trans (hTrace v (hEdge v hv)).2.symm)
    (fun v hv => by
      change 0 < partialV G D.radiusEps (a,v)
      rw [← hDG,D.dRadius_eq hv]
      exact D.dRadius_pos v hv)
  have hR : EqOn D₁.radiusEps D.radiusEps G := fun p hp => (hSame p hp).2.1
  have hO : EqOn (fun p => Real.log (D₁.OmegaEpsSq p))
      (fun p => Real.log (D.OmegaEpsSq p)) G := fun p hp => congrArg Real.log (hSame p hp).1
  have hF : EqOn (fun p => D₁.phiEps p-phi ce p) (fun p => D.phiEps p-phi ce p) G :=
    fun p hp => congrArg (fun t => t-phi ce p) (hSame p hp).2.2
  have hRV : EqOn (partialV G D₁.radiusEps) (partialV G D.radiusEps) G :=
    fun p hp => partialV_congr hR hp
  have low := H₀ c hc uIn hu.2 hu₀ eps he.1 he₀' hIn D hDG hd hTrace
  let k := curveCoeffEps c Λ eps
  have hPar : (ce^2,k) ∈ campaignParameters n Λ :=
    r63b3srcClipped_epsParameters8 hn hΛ hc he.1.le he16.le
  obtain ⟨hcl,hch,hk⟩ := (riaBc_campaign_compact (by omega : 2 ≤ n) hΛ).2 hPar
  have hce : ce ≠ 0 := sq_pos_iff.mp (by linarith only [hcl])
  have hGk : G ⊆ regionK (ce^2) k uIn := r63b3srcClipped_epsRegion8 hce ha
  have hG0 := hGk.trans (regionK_subset_D0 hk)
  have hSol := LocRi191.gtContU_solution_two hs
  have hCap (p : ℝ × ℝ) (hp : p ∈ G) :
      Ksmall*(|p.1|^2*(|p.1|/|p.2|)^(ce^2)) ≤ 1/64 := by
    have huCut : |p.1| ≤ US := by
      rw [abs_of_neg ((hG0 hp).1.trans_lt (hG0 hp).2)]
      rw [abs_of_neg hu.2] at huS
      exact (neg_le_neg hp.1).trans huS
    have huPos := abs_pos.mpr ((hG0 hp).1.trans_lt (hG0 hp).2).ne
    have ht := ((HS _ _ hPar).2.2.2.2.1 _ huPos huCut).2.1
    exact (mul_le_mul_of_nonneg_left
      (riaEs_region_weight (sq_nonneg ce) hk (hGk hp)) hKsmall.le).trans (by simpa only [epsilonK] using ht)
  have hThird (p : ℝ × ℝ) (hp : p ∈ G) :
      |partialV G (partialV G (partialV G D.radiusEps)) p| ≤ R*(|p.1|/|p.2|)^(ce^2+2) := by

    let X := (|p.1|/|p.2|)^(ce^2)
    let Z := |p.1|^(ce^2-1/2)*|p.2|^(-ce^2-1/2)
    let Y := |p.1|/|p.2|
    let r := D.radiusEps p
    have hUpos := abs_pos.mpr ((hG0 hp).1.trans_lt (hG0 hp).2).ne
    have hVpos := abs_pos.mpr (hG0 hp).2.ne
    have hVU : |p.2| ≤ |p.1| := by
      rw [abs_of_neg (hG0 hp).2,abs_of_neg ((hG0 hp).1.trans_lt (hG0 hp).2)]
      exact neg_le_neg (hG0 hp).1
    have hY : 1 ≤ Y := (one_le_div hVpos).mpr hVU
    have hSmall : |p.1|^2*X ≤ 1 := by
      have h₁ := mul_le_mul_of_nonneg_right (show 1 ≤ Ksmall by dsimp [Ksmall,C']; linarith only [hC])
        (show 0 ≤ |p.1|^2*X by positivity)
      have h₂ := hCap p hp
      nlinarith only [h₁,h₂]
    have hr := (hd.1 p hp).1
    obtain ⟨_,_,_,hRU,hS₁,_,_⟩ := hGeo p hp
    change D₁.radiusEps p ≤ |p.1| at hRU
    change (D₁.radiusEps p)^2*X ≤ 1 at hS₁
    rw [hR hp] at hRU hS₁
    have hS₂ : r*|p.1| *Z*|p.2| ≤ 1 := by
      have hz := (ribB15_weights (d := ce^2) hVpos hVU).2.2.1
      have h₁ := mul_le_mul_of_nonneg_left hz (show 0 ≤ r*|p.1| by positivity)
      have h₂ := mul_le_mul_of_nonneg_right hRU (show 0 ≤ |p.1| *X by positivity)
      nlinarith only [h₁,h₂,hSmall]
    obtain ⟨_,_,_,_,_,hLo,_,_,_,_,_,_,_,hV,_,_,hErr,_,_,_,_,_,_⟩ := low p hp
    have hGap : p.2-p.1 ≤ 4*r := by dsimp only [r]; linarith only [hLo]
    have hRV₀ : |partialV G D.radiusEps p-1/2| ≤ C'*r^2*X := by
      refine hV.trans ?_
      calc
        C*((p.2-p.1)^2*X) ≤ C*((4*r)^2*X) := by gcongr <;> exact sub_nonneg.mpr hp.2.2.1
        _ ≤ _ := by dsimp only [C']; nlinarith only [show 0 ≤ C*r^2*X by positivity]
    have hRE : |r-radius p| ≤ C'*r^3*X := by
      refine (hErr.trans (mul_le_mul_of_nonneg_left (min_le_left _ _) hC.le)).trans ?_
      calc
        C*((p.2-p.1)^3*X) ≤ C*((4*r)^3*X) := by gcongr <;> exact sub_nonneg.mpr hp.2.2.1
        _ = _ := by dsimp only [C']; ring
    have hGarf : |radius p| ≤ 2*r := by
      rw [abs_of_nonneg (show 0 ≤ radius p from by dsimp [radius]; linarith only [hp.2.2.1])]
      dsimp [radius,r]
      linarith only [hLo]
    have hVf := (hImproved p hp).2.2.2.2.1
    change |partialV G (fun q => D₁.phiEps q-phi ce q) p| ≤ Q*(D₁.radiusEps p)^2*Z at hVf
    rw [partialV_congr hF hp,hR hp] at hVf
    have hRVV := (hFirst p hp).2.2.2.2.2.2.2.1
    change |partialV G (partialV G D₁.radiusEps) p| ≤ J*D₁.radiusEps p*Y^(ce^2+1) at hRVV
    rw [partialV_congr hRV hp,hR hp] at hRVV
    have hLog := (hFirst p hp).2.2.2.1
    change |partialV G (fun q => Real.log (D₁.OmegaEpsSq q)) p| ≤ L/|p.2| at hLog
    rw [partialV_congr hO hp] at hLog
    have hScalar := (hSecond p hp).1
    change |partialV G (partialV G (fun q => D.phiEps q-phi ce q)) p| ≤
      A*r*(|p.1|^(ce^2)*|p.2|^(-ce^2-1)) at hScalar
    rw [c2phiMain_T_weight hUpos hVpos,← mul_div_assoc] at hScalar
    let h2 := fun v => eps*(2-eps)*
      (partialV D.domain (partialV D.domain (partialV D.domain D.radius)) (a,v)/
        partialV D.domain D.radius (a,v)-
        (partialV D.domain (partialV D.domain D.radius) (a,v)/partialV D.domain D.radius (a,v))^2)
    let l₂ := partialV G (partialV G (logLapseError D.OmegaEpsSq ce)) p
    have hAn := H₃ c hc uIn (hCone hu₃) eps ⟨he.1,lt_min he₃' heIn⟩ D hDB hdB p hp
    change (if a < p.2 then |h2 p.2| else 0) ≤ B*eps*Y^(ce^2+2) at hAn
    have hSign := (hSecond p hp).2.2.2.1
    change |l₂+Λ/2-(if a < p.2 then h2 p.2 else 0)| ≤ S*Y^(ce^2+1) at hSign
    have hEy : |l₂| ≤ E*Y^(ce^2+2) := by
      let j := if a < p.2 then h2 p.2 else 0
      have hj : |j| ≤ B*eps*Y^(ce^2+2) := by
        by_cases hh : a < p.2 <;> simpa only [j,hh,ite_true,ite_false,abs_zero] using hAn
      have h₁ := Real.rpow_le_rpow_of_exponent_le hY (show ce^2+1 ≤ ce^2+2 by linarith)
      have h₂ := Real.one_le_rpow hY (show 0 ≤ ce^2+2 by positivity)
      have h₃ : B*eps*Y^(ce^2+2) ≤ B*Y^(ce^2+2) :=
        mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hB.le (by linarith only [he16])) (by positivity)
      have ht := abs_sub (l₂+Λ/2-j+j) (Λ/2)
      rw [sub_add_cancel,add_sub_cancel_right,abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)] at ht
      have hm := abs_add_le (l₂+Λ/2-j) j
      rw [sub_add_cancel] at hm
      dsimp only [E]
      nlinarith only [ht,hm,hSign,hj,h₃,mul_le_mul_of_nonneg_left h₁ hS.le,
        mul_le_mul_of_nonneg_left h₂ (show 0 ≤ |Λ|/2 by positivity)]
    have hLog₂ := (hSecond p hp).2.2.2.2.1
    exact r63b4_thirdRadiusPointwise (LocRi191.gtContU_solution_two hs) hG0 hp
      (by linarith only [hcl]) hch.le hr hRU (by dsimp [C']; positivity)
      hQ.le hA.le hJ.le hL.le hM.le hS₁ hS₂ hRV₀ hRE hGarf hVf hScalar hRVV hLog hLog₂ hEy
  refine ⟨D,hDB,hDG,hdB,hd,hTrace,hThird,?_⟩
  intro p hp hOff
  let r := D.radiusEps
  let f := fun q => D.phiEps q-phi ce q
  let Ux := |p.1|
  let V := |p.2|
  let X := (Ux/V)^(ce^2)
  let Z := Ux^(ce^2-1/2)*V^(-ce^2-1/2)
  have hUpos : 0 < Ux := abs_pos.mpr (hOff.trans (hG0 hp).2).ne
  have hVpos : 0 < V := abs_pos.mpr (hG0 hp).2.ne
  have hVU : V ≤ Ux := by
    dsimp only [Ux,V]
    rw [abs_of_neg (hG0 hp).2,abs_of_neg (hOff.trans (hG0 hp).2)]
    exact neg_le_neg hOff.le
  have hY : 1 ≤ Ux/V := (one_le_div hVpos).mpr hVU
  have hX : 0 ≤ X := by dsimp [X]; positivity
  have hZ : 0 ≤ Z := by dsimp [Z]; positivity
  have hX1 : 1 ≤ X := Real.one_le_rpow hY (sq_nonneg ce)
  have hZT : Z ≤ X/V := (le_div_iff₀ hVpos).2
    (ribB15_weights (d := ce^2) hVpos hVU).2.2.1
  have hWgt₁ : Ux^(ce^2)*V^(-ce^2-1) = X/V := c2phiMain_T_weight hUpos hVpos
  have hWgt₂ : Ux^(ce^2+1)*V^(-ce^2-2) = X*Ux/V^2 :=
    (ribF2_finalWeight (d := ce^2) hUpos hVpos).symm
  obtain ⟨_,_,_,hVlo,hVhi,hLo,hHi,_,_,_,_,_,_,hVr,_,hUr,hErr,_,_,_,hΩ,_,_⟩ := low p hp
  have hr : 0 < r p :=
    (div_pos (sub_pos.mpr hOff) (by norm_num : (0:ℝ) < 4)).trans_le hLo
  have hGap : p.2-p.1 ≤ 4*r p := by linarith only [hLo]
  have hGapU : p.2-p.1 ≤ Ux := by
    dsimp only [Ux]
    rw [abs_of_neg (hOff.trans (hG0 hp).2)]
    linarith only [(hG0 hp).2]
  have hGarf : 2*r p/3 ≤ radius p := by dsimp only [r,radius]; linarith only [hHi]
  have hRU := (hGeo p hp).2.2.2.1
  have hS₁ := (hGeo p hp).2.2.2.2.1
  change D₁.radiusEps p ≤ Ux at hRU
  change (D₁.radiusEps p)^2*X ≤ 1 at hS₁
  rw [hR hp] at hRU hS₁
  have hSmall : Ux^2*X ≤ 1 := by
    have hm := mul_le_mul_of_nonneg_right (show 1 ≤ Ksmall by dsimp [Ksmall,C']; linarith only [hC])
      (show 0 ≤ Ux^2*X by positivity)
    have hn := hCap p hp
    change Ksmall*(Ux^2*X) ≤ 1/64 at hn
    nlinarith only [hm,hn]
  have hS₂ : r p*Ux*Z*V ≤ 1 := by
    have h₁ := mul_le_mul_of_nonneg_left ((le_div_iff₀ hVpos).1 hZT) (show 0 ≤ r p*Ux by positivity)
    have h₂ := mul_le_mul_of_nonneg_right hRU (show 0 ≤ Ux*X by positivity)
    nlinarith only [h₁,h₂,hSmall]
  have hC' : 0 ≤ C' := by dsimp [C']; positivity
  have hC_le : C ≤ C' := by dsimp [C']; linarith only [hC]
  have hRv : |partialV G r p-1/2| ≤ C'*(r p)^2*X := by
    refine hVr.trans ?_
    calc
      C*((p.2-p.1)^2*X) ≤ C*((4*r p)^2*X) := by gcongr
      _ ≤ _ := by dsimp only [C']; nlinarith only [show 0 ≤ C*(r p)^2*X by positivity]
  have hRu : |partialU G r p+1/2| ≤ C'*min ((r p)^2*X) (r p*Ux) := by
    refine hUr.trans ?_
    rw [mul_min_of_nonneg _ _ hC.le,mul_min_of_nonneg _ _ hC']
    apply min_le_min
    · calc
        C*((p.2-p.1)^2*X) ≤ C*((4*r p)^2*X) := by gcongr
        _ ≤ _ := by dsimp only [C']; nlinarith only [show 0 ≤ C*(r p)^2*X by positivity]
    · calc
        C*((p.2-p.1)*Ux) ≤ C*((4*r p)*Ux) := by gcongr
        _ ≤ _ := by dsimp only [C']; nlinarith only [show 0 ≤ C*r p*Ux by positivity]
  have hRe : |r p-radius p| ≤ C'*min ((r p)^3*X) ((r p)^2*Ux) := by
    refine hErr.trans ?_
    rw [mul_min_of_nonneg _ _ hC.le,mul_min_of_nonneg _ _ hC']
    apply min_le_min
    · calc
        C*((p.2-p.1)^3*X) ≤ C*((4*r p)^3*X) := by gcongr
        _ = _ := by dsimp only [C']; ring
    · calc
        C*((p.2-p.1)^2*Ux) ≤ C*((4*r p)^2*Ux) := by gcongr
        _ ≤ _ := by dsimp only [C']; nlinarith only [show 0 ≤ C*(r p)^2*Ux by positivity]
  have hRv₁ : |partialV G r p| ≤ 3/4 := abs_le.mpr ⟨by linarith only [hVlo],hVhi⟩
  have hRu₁ : |partialU G r p| ≤ 1 := by
    have h₁ := (abs_le.mp (hRu.trans (mul_le_mul_of_nonneg_left (min_le_left _ _) hC')))
    have h₂ := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hr.le hRU 2)
      (show 0 ≤ C'*X by positivity)
    have h₃ := mul_le_mul_of_nonneg_right (show C' ≤ Ksmall by dsimp [Ksmall]; linarith)
      (show 0 ≤ Ux^2*X by positivity)
    have h₄ := hCap p hp
    change Ksmall*(Ux^2*X) ≤ 1/64 at h₄
    exact abs_le.mpr ⟨by nlinarith only [h₁.1,h₂,h₃,h₄],by nlinarith only [h₁.2,h₂,h₃,h₄]⟩
  have hΩ₀ : D.OmegaEpsSq p ≤ C'*X := hΩ.trans (mul_le_mul_of_nonneg_right hC_le hX)
  have hEqΩ : EqOn D₁.OmegaEpsSq D.OmegaEpsSq G := fun x hx => (hSame x hx).1
  have hΩv := (hFirst p hp).2.2.2.2.1
  change |partialV G D₁.OmegaEpsSq p| ≤ L*X/V at hΩv
  rw [partialV_congr hEqΩ hp] at hΩv
  have hRuV : |partialU G (partialV G r) p| ≤ M₁*r p*X := by
    have hh : partialU G (partialV G r) p = (Λ/2)*D.OmegaEpsSq p*r p := by
      linear_combination (hSol.2.2.2.2.2.2 p hp).2.1/2
    rw [hh,abs_mul,abs_mul,abs_div,abs_of_pos (by norm_num : (0:ℝ) < 2),
      abs_of_pos (hs.2.2.2.2.2.1 p hp),abs_of_pos hr]
    exact (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hΩ₀ (by positivity : 0 ≤ |Λ|/2)) hr.le).trans_eq (by dsimp [M₁]; ring)
  have hRvv := (hFirst p hp).2.2.2.2.2.2.2.1
  change |partialV G (partialV G D₁.radiusEps) p| ≤ J*D₁.radiusEps p*(Ux/V)^(ce^2+1) at hRvv
  rw [partialV_congr hRV hp,hR hp] at hRvv
  have hRvvEq : EqOn (partialV G (partialV G D₁.radiusEps)) (partialV G (partialV G r)) G :=
    fun _ hx => partialV_congr hRV hx
  have hRuvv := (hFirst p hp).2.2.2.2.2.1
  change |partialU G (partialV G (partialV G D₁.radiusEps)) p| ≤ J*(Ux/V)^(ce^2+1) at hRuvv
  rw [partialU_congr hRvvEq hp] at hRuvv
  have hPow₁ : (Ux/V)^(ce^2+1) = X*Ux/V := by
    dsimp only [X]
    rw [Real.rpow_add_one (div_pos hUpos hVpos).ne']
    ring
  have hRvv' : |partialV G (partialV G r) p| ≤ J*r p*X*Ux/V :=
    hRvv.trans_eq (by rw [hPow₁]; ring)
  have hRuvv' : |partialU G (partialV G (partialV G r)) p| ≤ J*X*Ux/V :=
    hRuvv.trans_eq (by rw [hPow₁]; ring)
  have hRvvv := hThird p hp
  have hRvvv' : |partialV G (partialV G (partialV G r)) p| ≤ R*X*(Ux/V)^2 :=
    hRvvv.trans_eq (by
      dsimp only [X,Ux,V]
      rw [Real.rpow_add (div_pos hUpos hVpos),Real.rpow_two]
      ring)
  have hF₂ := r63b4_scalarForcingSecondOutgoingDerivative hSol hG0 hp hCl hOff
    (by linarith only [hcl]) hch.le hC' hJ.le hL.le hRConst.le hr hGarf hRU
    hRe hRv hRu hΩ₀ hΩv hRv₁ hRvv hRvvv
  have hF₂' : |partialV G (partialV G (scalarForcing G r ce)) p| ≤ N₂*X*Ux/V^2 := by
    refine hF₂.trans_eq ?_
    change N₂*Ux^(ce^2+1)*V^(-ce^2-2) = _
    rw [mul_assoc,hWgt₂]
    ring
  obtain ⟨hF₀,_,hf₀,hfu,hfv,hfuv⟩ := hImproved p hp
  have hF₀' : |scalarForcing G r ce p| ≤ Q*(r p)^2*Z := by
    have hfEq : EqOn (scalarForcing G D₁.radiusEps ce) (scalarForcing G D.radiusEps ce) G :=
      fun _ hx => by simp only [scalarForcing,hR hx,partialV_congr hR hx,partialU_congr hR hx]
    change |scalarForcing G D₁.radiusEps ce p| ≤ Q*(D₁.radiusEps p)^2*Z at hF₀
    rwa [hfEq hp,hR hp] at hF₀
  have hf₀' : |f p| ≤ Q*min ((r p)^3*Z) ((r p)^2*Z*V) := by
    change |(fun q => D₁.phiEps q-phi ce q) p| ≤ Q*min ((D₁.radiusEps p)^3*Z)
      ((D₁.radiusEps p)^2*Z*V) at hf₀
    rwa [hF hp,hR hp] at hf₀
  have hfu' : |partialU G f p| ≤ Q*min ((r p)^2*Z) (r p*Z*V) := by
    change |partialU G (fun q => D₁.phiEps q-phi ce q) p| ≤
      Q*min ((D₁.radiusEps p)^2*Z) (D₁.radiusEps p*Z*V) at hfu
    rwa [partialU_congr hF hp,hR hp] at hfu
  have hfv' : |partialV G f p| ≤ Q*(r p)^2*Z := by
    change |partialV G (fun q => D₁.phiEps q-phi ce q) p| ≤ Q*(D₁.radiusEps p)^2*Z at hfv
    rwa [partialV_congr hF hp,hR hp] at hfv
  have hfvEq : EqOn (partialV G (fun q => D₁.phiEps q-phi ce q)) (partialV G f) G :=
    fun _ hx => partialV_congr hF hx
  have hfuv' : |partialU G (partialV G f) p| ≤ Q*r p*Z := by
    change |partialU G (partialV G (fun q => D₁.phiEps q-phi ce q)) p| ≤
      Q*D₁.radiusEps p*Z at hfuv
    rwa [partialU_congr hfvEq hp,hR hp] at hfuv
  obtain ⟨hfvv,hfuvv,_,_,_,hΩvv,_⟩ := hSecond p hp
  change |partialV G (partialV G f) p| ≤ A*r p*(Ux^(ce^2)*V^(-ce^2-1)) at hfvv
  change |partialU G (partialV G (partialV G f)) p| ≤ A*(Ux^(ce^2)*V^(-ce^2-1)) at hfuvv
  rw [hWgt₁,← mul_div_assoc] at hfvv hfuvv
  have hf3 : ContDiffOn ℝ 3 f G := hs.2.2.2.2.1.sub
    (((garfExact_smooth ce).2.of_le (by norm_num)).mono hG0)
  have hMixed := r63b4_weightedSecondMixedJet hs.2.1 (hs.2.2.2.1.of_le (by norm_num))
    hf3 hp hr hUpos.le hVpos hX hZ hQ.le (show 0 ≤ M₁ by dsimp [M₁]; positivity)
    hJ.le hA.le hZT hS₁ hS₂ hf₀' hfu' hfv' hfuv' hfvv hfuvv
    (hRv₁.trans (by norm_num)) hRu₁ hRuV hRvv' hRuvv'
  refine ⟨hMixed.trans_eq ?_,?_,?_⟩
  · change N*Real.sqrt (r p)*X/V = N*Real.sqrt (r p)*Ux^(ce^2)*V^(-ce^2-1)
    rw [mul_assoc (N*Real.sqrt (r p)),hWgt₁,← mul_div_assoc]
  · change _ ≤ N₂*Ux^(ce^2+1)*V^(-ce^2-2)
    convert hF₂ using 1 <;> dsimp [N₂,CP,CQ,CS,CW] <;> ring
  obtain ⟨Df,_,hDGf,_,hdf,hTracef,hForcing⟩ :=
    HF c hc uIn (hCone huF) eps ⟨he.1,lt_min heF' heIn⟩
  change Df.domainEps = G at hDGf
  have hsF : IsDoubleNullSolution 3 Λ G Df.OmegaEpsSq Df.radiusEps Df.phiEps := hDGf ▸ Df.solutionEps
  have hSameF := r63b4_prescribedRegionI_eq hΛ ha hIn.le D.hab hsF hs hdf hd
    (fun v hv => (hTracef v (hEdge v hv)).1.trans (hTrace v (hEdge v hv)).1.symm)
    (fun v hv => (hTracef v (hEdge v hv)).2.trans (hTrace v (hEdge v hv)).2.symm)
    (fun v hv => by
      change 0 < partialV G D.radiusEps (a,v)
      rw [← hDG,D.dRadius_eq hv]
      exact D.dRadius_pos v hv)
  have hRF : EqOn Df.radiusEps r G := fun x hx => (hSameF x hx).2.1
  have hForcingEq : EqOn (scalarForcing G Df.radiusEps ce) (scalarForcing G r ce) G :=
    fun _ hx => by simp only [scalarForcing,hRF hx,partialV_congr hRF hx,partialU_congr hRF hx]
  have hFv := hForcing p hp hOff
  change |partialV G (scalarForcing G Df.radiusEps ce) p| ≤
    F*Df.radiusEps p*Ux^(ce^2)*V^(-ce^2-1) at hFv
  rw [partialV_congr hForcingEq hp,hRF hp,mul_assoc (F*r p),hWgt₁,← mul_div_assoc] at hFv
  have hΩ₀' : |D.OmegaEpsSq p| ≤ C'*X := by rw [abs_of_pos (hs.2.2.2.2.2.1 p hp)]; exact hΩ₀
  have hB' : 0 ≤ B' := by dsimp [B']; positivity
  have hfvv' := hfvv.trans (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (show A ≤ B' by dsimp [B']; linarith only [hQ]) hr.le) hX) hVpos.le)
  have hfv'' := hfv'.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (show Q ≤ B' by dsimp [B']; linarith only [hA]) (sq_nonneg _)) hZ)
  have hf₁ : |f p| ≤ Q*(r p)^3*Z :=
    (hf₀'.trans (mul_le_mul_of_nonneg_left (min_le_left _ _) hQ.le)).trans_eq (by ring)
  have hf₂ : |f p| ≤ Q*(r p)^2*Z*V :=
    (hf₀'.trans (mul_le_mul_of_nonneg_left (min_le_right _ _) hQ.le)).trans_eq (by ring)
  have hh := ribC3phi_PG2_pointwise6 hSol hG0 hCl hp hOff hr hUpos hVpos hVU hRU hX hZ hZT hS₁ hS₂
    hQ.le hFpos.le hN₂.le hQ.le hB' hC' hL.le hP.le (show 0 ≤ M₁ by dsimp [M₁]; positivity)
    hJ.le hRConst.le hF₀' hFv hF₂' hf₁ hf₂
    hfv'' hfvv' hΩ₀' hΩv hΩvv hRu₁ (hRv₁.trans (by norm_num)) hRuV hRvv' hRuvv' hRvvv'
  refine hh.trans_eq ?_
  change W*X*Ux/(Real.sqrt (r p)*V^2) = W*(r p)^(-(1:ℝ)/2)*Ux^(ce^2+1)*V^(-ce^2-2)
  rw [show (r p)^(-(1:ℝ)/2) = (Real.sqrt (r p))⁻¹ by
    rw [show -(1:ℝ)/2 = -(1/2) by ring,Real.rpow_neg hr.le,← Real.sqrt_eq_rpow]]
  rw [mul_assoc (W*(Real.sqrt (r p))⁻¹),hWgt₂]
  ring

end CriticalCollapse.Prio7
