module

public import CriticalCollapse.Proofs.RrChainA.ClippedMixedData
public import CriticalCollapse.Proofs.RrChainA.ClippedSweep
public import CriticalCollapse.Proofs.RrChainA.ClippedUniform
public import CriticalCollapse.Proofs.RrChainA.ClippedConeStart
public import CriticalCollapse.Proofs.RrChainA.ClippedFinalGamma
public import CriticalCollapse.Proofs.RrChainA.ClippedFinalEnergy
public import CriticalCollapse.Proofs.RrChainA.ClippedRadiusBootstrap

@[expose] public section
namespace CriticalCollapse.RrChainA
open Set MeasureTheory GarfExact Geom LocRi191 Gcc258 NCData Elem Ri211 Ria279 Riabc272 Rij276 MiscBGB Rrx294

/-- Graph node R63B-3 (RR-63B-STEPS L127–174): the prescribed
epsilon development covers the compact Region I strip and satisfies
the three clipped bootstrap bounds, the preliminary and improved
radius rows, and the final energy and gamma estimates. -/
theorem r63b3_source {n : ℕ} {Λ : ℝ} (hn : 4 ≤ n) (hΛ : Λ < 0) :
    ∃ C > 0, ∃ U > 0, ∃ epsRR > 0, epsRR ≤ 1/(200*(n : ℝ)^2) ∧
    ∀ c : ℝ, c^2 = (2*(n : ℝ)-1)/(2*(n : ℝ)) →
    ∀ uIn : ℝ, uIn < 0 → |uIn| ≤ U →
    ∀ eps : ℝ, 0 < eps → eps < epsRR → uIn < uEps eps →
    ∃ Ω r φ : ℝ × ℝ → ℝ,
      let G := regionIEps uIn (uEps eps) c Λ eps
      let ce := cEps c eps
      let f := fun q => φ q - GarfExact.phi ce q
      let δ := (1-ce^2)*(3+2*ce^2)/2
      let β := (2-alphaEps c eps)/2
      let γ := fun p => Ω p / partialV G r p
      let EΔ := fun p : ℝ × ℝ =>
        (∫ t in p.1..p.2, (partialV G f (p.1,t))^2) +
        ∫ s in p.1..min p.2 (uEps eps), (partialU G f (s,p.2))^2
      IsDoubleNullSolution 3 Λ G Ω r φ ∧
      HasCenterData G (phiCenterLog ce) Ω r φ ∧
      (∀ v, (uEps eps,v) ∈ G →
        r (uEps eps,v) = bgSourceRadius hn hΛ uIn (uEps eps,v) ∧
        φ (uEps eps,v) = (1-eps)*((c/b0c n)*bgSourceScalar hn hΛ uIn (uEps eps,v))) ∧
      ∀ p ∈ G,
        let gap := p.2-p.1
        let x := |p.1|
        let X := x/|p.2|
        EΔ p ≤ gap*x^δ ∧
        |Real.log (γ p) - Real.log (gamma ce p)| ≤ x^β ∧
        |partialV G r p-1/2| ≤ x^β ∧
        (1/4 : ℝ) ≤ partialV G r p ∧ partialV G r p ≤ 3/4 ∧
        gap/4 ≤ r p ∧ r p ≤ 3*gap/4 ∧
        |r p-gap/2| ≤ x^β*gap ∧
        Ω p = γ p*partialV G r p ∧
        Real.exp (-1)*gamma ce p ≤ γ p ∧ γ p ≤ Real.exp 1*gamma ce p ∧
        |Real.log (2*partialV G r p)| ≤ C*(gap^2*X^(ce^2)) ∧
        |Real.log (2*partialV G r p)| ≤ C*x^(2-alphaEps c eps) ∧
        |partialV G r p-1/2| ≤ C*(gap^2*X^(ce^2)) ∧
        |partialV G r p-1/2| ≤ C*x^(2-alphaEps c eps) ∧
        |partialU G r p+1/2| ≤ C*min (gap^2*X^(ce^2)) (gap*x) ∧
        |r p-gap/2| ≤ C*min (gap^3*X^(ce^2)) (gap^2*x) ∧
        EΔ p ≤ C*(gap*x^(2*δ)) ∧
        |Real.log (γ p) - Real.log (gamma ce p)| ≤ C*x^(2-alphaEps c eps) ∧
        C⁻¹*X^(ce^2) ≤ Ω p ∧ Ω p ≤ C*X^(ce^2) ∧
        C⁻¹*X^(ce^2) ≤ γ p ∧ γ p ≤ C*X^(ce^2) := by
  obtain ⟨UD,hUD,eD,heD,heDcap,HD⟩ := r63b3_sourceMixedData hn hΛ
  obtain ⟨UI,hUI,eI,heI,heI16,_,HI⟩ := r63b3_coneStart hn hΛ
  obtain ⟨FR,hFR,UR,hUR,eR,heR,_,HR⟩ := r63b3_coneRadiusWeight hn hΛ
  obtain ⟨FE,hFE,UE,hUE,eE,heE,_,HE⟩ := r63b3_coneFluxWeight hn hΛ
  let N := 2*(n : ℝ)
  let C := 64*(1+FR+3*|Λ|)*N
  have hnR : (4 : ℝ) ≤ n := by exact_mod_cast hn
  have hN : 1 ≤ N := by dsimp only [N]; linarith
  have hC : 0 < C := by dsimp only [C]; positivity
  obtain ⟨Q,hQ,UA,hUA,hUA1,HA⟩ := r63b3_clippedUniform hn hΛ hC.le
    (show 0 ≤ 4*FE by positivity)
  obtain ⟨H,hH,HH⟩ := r63b3_sharpWeightUniform hn hΛ
  let Fout := 4*(4*FE)+4*(48*C*H)^2
  let Cout := 1+4*C+4*Q+Fout+32*Real.exp 1
  have hOut : 0 < Cout := by dsimp [Cout,Fout]; positivity
  have hC' : 4*C ≤ Cout := by
    dsimp [Cout,Fout]
    linarith only [hQ,hFE,sq_nonneg (48*C*H),Real.exp_pos 1]
  have hQ' : 4*Q ≤ Cout := by
    dsimp [Cout,Fout]
    linarith only [hC,hFE,sq_nonneg (48*C*H),Real.exp_pos 1]
  have hF' : Fout ≤ Cout := by dsimp only [Cout]; linarith only [hC,hQ,Real.exp_pos 1]
  have hCompare : 32*Real.exp 1 ≤ Cout := by
    dsimp [Cout,Fout]
    linarith only [hC,hQ,hFE,sq_nonneg (48*C*H)]
  let U := min UD (min UI (min UR (min UE UA)))
  let e := min eD (min eI (min eR eE))
  refine ⟨Cout,hOut,
    U,lt_min hUD (lt_min hUI (lt_min hUR (lt_min hUE hUA))),
    e,lt_min heD (lt_min heI (lt_min heR heE)),(min_le_left _ _).trans heDcap,?_⟩
  intro c hc uIn huIn hu eps he0 he hIn
  let seam := uEps eps
  let top := vCurveEps c Λ eps seam
  let ce := cEps c eps
  let K := curveCoeffEps c Λ eps
  let P := regionIEps uIn seam c Λ eps
  let δ := (1-ce^2)*(3+2*ce^2)/2
  let β := (2-ce^2*(ce^2+1))/2
  have heD' : eps < eD := he.trans_le (min_le_left _ _)
  have heI' : eps ≤ eI := he.le.trans ((min_le_right _ _).trans (min_le_left _ _))
  have heTail : eps ≤ min eR eE := he.le.trans ((min_le_right _ _).trans (min_le_right _ _))
  have huD : |uIn| ≤ UD := hu.trans (min_le_left _ _)
  have huI : |uIn| ≤ UI := hu.trans ((min_le_right _ _).trans (min_le_left _ _))
  have huR : |uIn| ≤ UR := hu.trans
    ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have huTail : |uIn| ≤ min UE UA := hu.trans
    ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  have huA := huTail.trans (min_le_right UE UA)
  have he16 := heI'.trans heI16
  have hps := r63b3srcClipped_epsParameters8 hn hΛ hc he0.le he16
  obtain ⟨hce0,hce1,hK⟩ := (riaBc_campaign_compact (by omega : 2 ≤ n) hΛ).2 hps
  have hce : ce ≠ 0 := sq_pos_iff.mp (by linarith only [hce0])
  have hs : seam < 0 := uEps_neg he0
  have htop0 : top < 0 := vCurveEps_neg c Λ eps seam hΛ hce hs
  have hce2 : ce^2 ≤ c^2 := (rrP_parameterShifts
    (rrP_sourceParameterBounds hn hc).1 (rrP_sourceParameterBounds hn hc).2 he0.le he16).2.2.2.2.1
  have hInv : (1-ce^2)⁻¹ ≤ N := by
    have heq : (1-c^2)*N = 1 := by dsimp [N]; rw [hc]; field_simp; ring
    rw [← one_div]
    apply (div_le_iff₀ (sub_pos.mpr hce1)).2
    calc
      1 = N*(1-c^2) := by rw [mul_comm]; exact heq.symm
      _ ≤ N*(1-ce^2) := mul_le_mul_of_nonneg_left (sub_le_sub_left hce2 1) (zero_le_one.trans hN)
  obtain ⟨hP1,ΩB,rB,φB,XL,hB,hdataB,hcone,_,hBRadius,hBScalar,hL0,η,hη,W,R,F,hDM⟩ :=
    HD c hc uIn huIn huD eps he0 heD' hIn
  have htop : seam < top := (lt_add_of_pos_right _ hη).trans_le hDM.eta_right
  obtain ⟨d,hmax,_,_⟩ := Boot271.gtContBoot_mixed_of_data hΛ hDM
  have hdata := NonColl.nonCollapsingDataDefinition_centerNormalization hIn (by
    intro t ht
    unfold phiCenterLog
    exact (differentiableAt_id.neg.log (show -t ≠ 0 by linarith only [ht.2,hs])).const_mul _) d
  have hDs0 : d.domain ⊆ D0 := fun _ hp =>
    ⟨(d.sub hp).2.2.1,(d.sub hp).2.2.2.trans_lt htop0⟩
  have hSol := gtContU_solution_two d.solution
  have hClosure := r63b3_mixedDomain_closureInterior hIn htop d
  obtain ⟨Dc,hDc,hDcE,hDcΩ,hDcr,hDcφ,hDcΩE,hDcrE,hDcφE⟩ :=
    r63b3_coneData_of_mixedDevelopment htop (hB 3 (by norm_num)) hdataB hcone hL0 d
  have hDcB : HasCenterData Dc.domain (phiCenterLog c) Dc.OmegaSq Dc.radius Dc.phi := by
    simpa only [hDc,hDcΩ,hDcr,hDcφ] using hdataB
  have hDcData : HasCenterData Dc.domainEps (phiCenterLog ce) Dc.OmegaEpsSq Dc.radiusEps Dc.phiEps := by
    simpa only [hDcE,hDcΩE,hDcrE,hDcφE] using hdata
  have hDc0 : Dc.domainEps ⊆ D0 := hDcE.symm ▸ hDs0
  obtain ⟨hPC,hBP⟩ := r63b3_regionIEps_compactPast (uIn := uIn) (c := c) (Λ := Λ) (eps := eps) hs
  have hPI := (r63b3_mixedData_le_regionIEps hIn.le hs hΛ hce hP1).2
  have hPR : P ⊆ regionK (ce^2) K uIn := r63b3srcClipped_epsRegion8 hce hs
  obtain ⟨hQI,hQII,hQL,hQG,hQC,hQA⟩ := HA (ce^2) K hps
  have hPoint (p : ℝ × ℝ) (hp : p ∈ P) :
      0 < |p.1| ∧ |p.1| ≤ UA ∧ 0 < |p.2| ∧ |p.2| ≤ |p.1| := by
    have hD := regionK_subset_D0 hK (hPR hp)
    have hu0 := hD.1.trans_lt hD.2
    have habsu : |p.1| ≤ |uIn| := by
      rw [abs_of_neg hu0,abs_of_neg huIn]
      exact neg_le_neg hp.1
    refine ⟨abs_pos.mpr hu0.ne,habsu.trans huA,abs_pos.mpr hD.2.ne,?_⟩
    rw [abs_of_neg hu0,abs_of_neg hD.2]
    exact neg_le_neg hD.1
  have hWeights (p : ℝ × ℝ) (hp : p ∈ P) :
      |p.1| ≤ 1 ∧ |p.1|^β ≤ 1/4 ∧
        C*(K^(-ce^2)*|p.1|^(2-alphaC ce)) ≤ 1/64 ∧ Q*|p.1|^β ≤ 1/2 := by
    obtain ⟨hx,hxU,_,_⟩ := hPoint p hp
    exact ⟨hxU.trans hUA1,hQC _ hx hxU⟩
  let q := clippedBootstrapQ ce seam d.domain d.lapse d.radius d.scalar
  have hInit (p : ℝ × ℝ) (hp : p ∈ dataM uIn seam top) (i : Fin 3) :
      q i p ≤ 1/2 := by
    rcases hp with ⟨he,hu,hs'⟩ | ⟨he,hv⟩
    · have hp' : p ∈ d.domain := d.contains (Or.inl ⟨he,hu,hs'⟩)
      have ep : p = (p.1,p.1) := Prod.ext rfl he.symm
      have hZ := r63b3_clippedBootstrap_center (seam := seam) (δ := δ) (β := β)
        (ep ▸ hp') hs' ((hDs0 hp').1.trans_lt (hDs0 hp').2) hdata
      rw [ep]
      fin_cases i
      · exact hZ.1.trans_le (by norm_num)
      · exact hZ.2.1.trans_le (by norm_num)
      · exact hZ.2.2.trans_le (by norm_num)
    · have ep : p = (seam,p.2) := Prod.ext he rfl
      have hm : (seam,p.2) ∈ P := hPI (Or.inr ⟨rfl,hv⟩)
      have h := HI c eps uIn top hc he0 heI' huIn huI Dc hDc hDcB hDcData hDc0 p.2 hv hm
      simp only [hDcE,hDcrE,hDcφE,hDcΩE] at h
      rw [ep]
      fin_cases i
      · exact h.2.2.1
      · exact h.2.2.2.1
      · exact h.2.2.2.2
  have hEdgeR := HR c eps uIn top hc he0 (heTail.trans (min_le_left _ _)) huIn huR Dc hDc hDcB
  have hEdgeE := HE c eps uIn top hc he0 (heTail.trans (min_le_right _ _)) huIn
    (huTail.trans (min_le_left _ _)) Dc hDc hDcB hDc0
  simp only [hDcE,hDcrE,hDcφE] at hEdgeR hEdgeE
  have hLocal (S : Set (ℝ × ℝ)) (hS : IsBPast (kM uIn seam top) S)
      (hSP : S ⊆ d.domain ∩ P) (hpre : ∀ p ∈ S, ∀ i, q i p ≤ 1) :=
    let hSD : S ⊆ d.domain := fun _ hp => (hSP hp).1
    let hS0 : S ⊆ D0 := hSD.trans hDs0
    have hPast (p : ℝ × ℝ) (hp : p ∈ S) : clippedDelta7 p.1 p.2 seam ⊆ S := by
      rw [r63b3_clippedPast_eq (hS.1 hp).1 (hS.1 hp).2.2.2]
      exact fun _ h => hS.2 p hp _ h.1 h.2
    let hseam := fun p hp => (hS.1 hp).2.1
    have hPrelim := r63b3_clippedPreliminary hSol hdata hSD hS0 hseam hPast
      (fun p hp => (hWeights p (hSP hp).2).2.1)
      (fun p hp => hpre p hp 0) (fun p hp => hpre p hp 1) (fun p hp => hpre p hp 2)
    have hInit' (p : ℝ × ℝ) (hp : p ∈ S) (heq : p.1 = p.2 ∨ p.1 = seam) :=
      hInit p (heq.elim (fun e => Or.inl ⟨e,(hS.1 hp).1,(hS.1 hp).2.1⟩)
        (fun e => Or.inr ⟨e,e.ge.trans (hS.1 hp).2.2.1,(hS.1 hp).2.2.2⟩))
    r63b3_clippedImprove hSol hdata hDs0
      (fun t ht => (r63b3_mixedCentreJets hIn d hdata hDs0 ht).1)
      hSD (fun p hp => hPR (hSP hp).2) (hSD.trans hClosure) hseam hPast
      hce0 hce1 hK hFR.le hFE.le hN hInv
      (fun p hp hv => hEdgeR p (hSP hp).2 hv (hS.1 hp).2.2.2)
      (fun p hp => hEdgeE p (hSP hp).2 (hS.1 hp).2.2.2)
      hInit' hpre hQI hQII hQL hQG
      (fun p hp => hWeights p (hSP hp).2) (by
        intro p hp
        have hpP := (hSP hp).2
        obtain ⟨_,hxU,hy,hyx⟩ := hPoint p hpP
        have hp0 := hS0 hp
        have hrle : d.radius p ≤ |p.1| := by
          have h := (hPrelim p hp).2.2.2.2.2.2.1
          rw [abs_of_neg (hp0.1.trans_lt hp0.2)]
          linarith only [h,hp0.1,hp0.2]
        have hboundary : K*|p.1|^(ce^2+2) ≤ |p.2| := by
          rw [abs_of_neg hp0.2]
          linarith only [(hPR hpP).2.2.2]
        exact hQA _ _ _ hy hyx hxU (hdata.1 p (hSD hp)).1 hrle hboundary)
  have hsweep := r63b3_clippedSweep hΛ htop0 hDM d hmax hdata hPC hBP hPI
    (fun p hp => (hWeights p hp).2.1) hInit
    (fun S _ hS hSP hpre => (hLocal S hS hSP hpre).1)
  have hFinal := (hLocal P hBP (fun p hp => ⟨hsweep.1 hp,hp⟩)
    (fun p hp i => (hsweep.2 p hp i).trans (by norm_num))).2
  have hPUD := r63b3_regionIEps_uniqueDiff hIn hs hΛ hce hP1
  have hPSol := Model2.isDoubleNullSolution_mono d.solution hsweep.1 hPUD
  have hPdata := LocRi191.hasCenterData_restrict hSol hdata hsweep.1 hPUD
  let f := fun p => d.scalar p-phi ce p
  have hpast (p : ℝ × ℝ) (hp : p ∈ P) : clippedDelta7 p.1 p.2 seam ⊆ P := by
    rw [r63b3_clippedPast_eq (hBP.1 hp).1 (hBP.1 hp).2.2.2]
    exact fun _ hz => hBP.2 p hp _ hz.1 hz.2
  have hsp (p : ℝ × ℝ) (hp : p ∈ P) := (hBP.1 hp).2.1
  have hP0 := hsweep.1.trans hDs0
  have hPrelim := r63b3_clippedPreliminary hSol hdata hsweep.1 hP0 hsp hpast
    (fun p hp => (hWeights p hp).2.1) (fun p hp => (hsweep.2 p hp 0).trans (by norm_num))
    (fun p hp => (hsweep.2 p hp 1).trans (by norm_num)) (fun p hp => (hsweep.2 p hp 2).trans (by norm_num))
  have hC1 : 1 ≤ C := by
    have h := mul_le_mul_of_nonneg_right hN (show 0 ≤ 64*(1+FR+3*|Λ|) by positivity)
    dsimp only [C]
    nlinarith only [h,hFR,abs_nonneg Λ]
  have hbound (p : ℝ × ℝ) (hp : p ∈ P) : K*|p.1|^(ce^2+2) ≤ |p.2| := by
    rw [abs_of_neg (hP0 hp).2]
    linarith only [(hPR hp).2.2.2]
  have hGeom (p : ℝ × ℝ) (hp : p ∈ P) :
      |p.1| ≤ 1 ∧ d.radius p ≤ |p.1| ∧ K*|p.1|^(ce^2+2) ≤ |p.2| ∧
      C*(K^(-ce^2)*|p.1|^(2-alphaC ce)) ≤ 1/64 := by
    refine ⟨(hWeights p hp).1,?_,hbound p hp,(hWeights p hp).2.2.1⟩
    have hh := (hPrelim p hp).2.2.2.2.2.2.1
    rw [abs_of_neg ((hP0 hp).1.trans_lt (hP0 hp).2)]
    linarith only [hh,(hP0 hp).1,(hP0 hp).2]
  have hPhysV (p : ℝ × ℝ) (hp : p ∈ P) :
      |partialV d.domain d.radius p-1/2| ≤ C*(d.radius p)^2*(|p.1|/|p.2|)^(ce^2) := by
    rw [mul_assoc]
    exact (hFinal p hp).2.2.2.2.1
  have hPhysU (p : ℝ × ℝ) (hp : p ∈ P) := (hFinal p hp).2.2.2.2.2.1
  have hPhysR (p : ℝ × ℝ) (hp : p ∈ P) :
      |d.radius p-radius p| ≤ C*min ((d.radius p)^3*(|p.1|/|p.2|)^(ce^2))
        ((d.radius p)^2*|p.1|) := (hFinal p hp).2.2.2.2.2.2
  have hFluxPhysical (p : ℝ × ℝ) (hp : p ∈ P) :
      (∫ t in min p.2 seam..p.2, (partialV d.domain f (min p.2 seam,t))^2) ≤
        (4*FE)*(d.radius p*|p.1|^(2*δ)) := by
    have hw : p.2-p.1 ≤ 4*d.radius p := by linarith only [(hPrelim p hp).2.2.2.2.2.1]
    have hf := hEdgeE p hp (hBP.1 hp).2.2.2
    have h := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right hw (Real.rpow_nonneg (abs_nonneg p.1) (2*δ))) hFE.le
    change _ ≤ FE*((p.2-p.1)*|p.1|^(2*δ)) at hf
    exact hf.trans (h.trans_eq (by ring))
  have hSharp := r63b3_clippedEnergySharp hSol hdata hDs0 hsweep.1 hs hsp hpast
    hce0 hce1 hK hC1 (show 0 ≤ 4*FE by positivity) (HH _ hps)
    hGeom hPhysV hPhysU hPhysR (fun p hp => (hPrelim p hp).1) hFluxPhysical
  have hr := d.solution.2.2.2.1.differentiableOn (by norm_num)
  have hf : DifferentiableOn ℝ f d.domain :=
    (d.solution.2.2.2.2.1.differentiableOn (by norm_num)).sub
      ((((garfExact_smooth ce).2.of_le (by norm_num) : ContDiffOn ℝ 1 (phi ce) D0).mono hDs0).differentiableOn (by norm_num))
  have hVeq (p : ℝ × ℝ) (hp : p ∈ P) : partialV P d.radius p = partialV d.domain d.radius p :=
    Model2.partialV_subset hsweep.1 hPUD hp (hr p (hsweep.1 hp))
  have hUeq (p : ℝ × ℝ) (hp : p ∈ P) : partialU P d.radius p = partialU d.domain d.radius p :=
    Model2.partialU_subset hsweep.1 hPUD hp (hr p (hsweep.1 hp))
  have hEeq (p : ℝ × ℝ) (hp : p ∈ P) :
      clippedEnergy7 P f p.1 p.2 seam = clippedEnergy7 d.domain f p.1 p.2 seam :=
    r63b3_clippedEnergy_restrict hsweep.1 hPUD hf (hP0 hp).1 (hsp p hp) (hpast p hp)
  have hPSol₂ := gtContU_solution_two hPSol
  have hPpv (p : ℝ × ℝ) (hp : p ∈ P) : 1/4 ≤ partialV P d.radius p := by
    rw [hVeq p hp]
    exact (hPrelim p hp).2.2.2.1
  have hGamma (p : ℝ × ℝ) (hp : p ∈ P) :
      |Real.log (d.lapse p/partialV P d.radius p)-Real.log (gamma ce p)| ≤
        Q*|p.1|^(2-alphaEps c eps) := by
    have hsmall := (mul_le_mul_of_nonneg_left (riaEs_region_weight (sq_nonneg _) hK (hPR hp)) hC.le).trans
      (hWeights p hp).2.2.1
    have hδ0 : 0 ≤ δ := by
      dsimp [δ]
      exact div_nonneg (mul_nonneg (sub_nonneg.mpr hce1.le) (by positivity)) (by norm_num)
    have hb := r63b3srcClipped_gammaSource8 (hP0 hp).1 (hP0 hp).2 (hsp p hp)
      hce0 hce1 hC.le hδ0 hK (hWeights p hp).1 (by simpa only [mul_assoc] using hsmall)
      hPSol₂ hPdata hP0 (hpast p hp) hPpv
      (fun z hz => by
        have hm := hpast p hp hz
        rw [hVeq z hm]
        exact hPhysV z hm)
      (fun z hz => by
        have hm := hpast p hp hz
        rw [hUeq z hm]
        exact hPhysU z hm)
      (fun z hz => hPhysR z (hpast p hp hz))
      (by
        change clippedEnergy7 P f p.1 p.2 seam ≤ _
        rw [hEeq p hp]
        simpa only [Prod.mk.eta] using (hPrelim p hp).1)
      (hbound p hp)
    have hseg (t : ℝ) (ht : t ∈ Icc p.1 p.2) : (p.1,t) ∈ P :=
      hpast p hp ⟨le_rfl,le_min ht.1 (hsp p hp),ht.2⟩
    have hInt := r63b3_gammaFromBulk hPSol₂ hPdata hP0
      (fun z hz => lt_of_lt_of_le (by norm_num) (hPpv z hz)) (hP0 hp).1 hseg
    have h := hInt.trans (hb.trans (mul_le_mul_of_nonneg_right hQG (by positivity)))
    simpa only [Model2.renormLapse,Prod.mk.eta,alphaC,alphaEps,ce] using h
  refine ⟨d.lapse,d.radius,d.scalar,hPSol,hPdata,?_,?_⟩
  · intro v hv
    have hv' : v ∈ Icc seam top := ⟨hv.2.2.1,(hBP.1 hv).2.2.2⟩
    have hb := hcone v hv'
    have hcr := Dc.radius_data v hv'
    have hcφ := Dc.scalar_data v hv'
    rw [hDcrE,hDcr] at hcr
    rw [hDcφE,hDcφ] at hcφ
    exact ⟨hcr.trans (hBRadius hb.1),hcφ.trans (congrArg _ (hBScalar hb.1))⟩
  · intro p hp gap x X
    have hg : 0 ≤ p.2-p.1 := sub_nonneg.mpr (hP0 hp).1
    have hCX : C ≤ Cout := by linarith only [hC,hC']
    have hCQ : Q ≤ Cout := by linarith only [hQ,hQ']
    obtain ⟨hE,hlog,hv,hvlo,hvhi,hRlo,hRhi,hRerr,hΩ,hγlo,hγhi,_⟩ := hPrelim p hp
    obtain ⟨hvW,hvT,huW,hrW,_⟩ := hFinal p hp
    rw [← hVeq p hp] at hlog hv hvlo hvhi hΩ hγlo hγhi hvW hvT
    rw [← hUeq p hp] at huW
    have hrGap : d.radius p ≤ gap := by dsimp [gap]; linarith only [hRhi,hg]
    have hE₁' : clippedEnergy7 P f p.1 p.2 seam ≤ gap*x^δ := by
      rw [hEeq p hp]
      exact hE.trans (mul_le_mul_of_nonneg_right hrGap (by positivity))
    have hE₂' : clippedEnergy7 P f p.1 p.2 seam ≤ Cout*(gap*x^(2*δ)) := by
      rw [hEeq p hp]
      exact (hSharp p hp).trans (mul_le_mul hF' (mul_le_mul_of_nonneg_right hrGap (by positivity))
        (mul_nonneg (hdata.1 p (hsweep.1 hp)).1 (by positivity)) hOut.le)
    have hlogV := r63b3_logRadiusError hvlo
    have hVlogW : |Real.log (2*partialV P d.radius p)| ≤ Cout*(gap^2*X^(ce^2)) := by
      refine hlogV.trans ((mul_le_mul_of_nonneg_left hvW (by norm_num)).trans ?_)
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right hC' (by positivity)
    have hVlogT : |Real.log (2*partialV P d.radius p)| ≤ Cout*x^(2-alphaEps c eps) := by
      refine hlogV.trans ((mul_le_mul_of_nonneg_left hvT (by norm_num)).trans ?_)
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right hQ' (by positivity)
    refine ⟨hE₁',hlog,hv,hvlo,hvhi,hRlo,hRhi,hRerr,hΩ,hγlo,hγhi,hVlogW,hVlogT,
      hvW.trans (mul_le_mul_of_nonneg_right hCX (by positivity)),
      hvT.trans (mul_le_mul_of_nonneg_right hCQ (by positivity)),
      huW.trans (mul_le_mul_of_nonneg_right hCX (by positivity)),
      hrW.trans (mul_le_mul_of_nonneg_right hCX (by positivity)),hE₂',
      (hGamma p hp).trans (mul_le_mul_of_nonneg_right hCQ (by positivity)),?_⟩
    exact r63b3_gammaLapseComparability (hP0 hp) hce1.le hCompare hvlo hvhi hΩ hγlo hγhi

end CriticalCollapse.RrChainA
