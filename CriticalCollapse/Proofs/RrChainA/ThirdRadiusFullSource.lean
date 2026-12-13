module

public import CriticalCollapse.Proofs.RrChainA.ThirdRadiusPointwise
public import CriticalCollapse.Proofs.RrChainA.SecondLapseCrudeSource
public import CriticalCollapse.Proofs.RrChainA.SecondAnomalyRadiusWeight
public import CriticalCollapse.Proofs.RrChainA.FirstRadiusFullSource

@[expose] public section
namespace CriticalCollapse.RrChainA
open Set DoubleNull GarfExact NCData Elem Ri211 Ria279 Riabc272 Rij276 MiscBGB Rrx294 GammaCe RiEps

/-- R63B-4 K5g (RR-63B-STEPS L225), on the prescribed Region I
development. The signed second anomaly is absorbed at the third-radius
scale. All scalar and lapse estimates use the same solution and domain. -/
theorem r63b4_thirdRadius_source {n : ℕ} {Λ : ℝ} (hn : 4 ≤ n) (hΛ : Λ < 0) :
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
      ∀ p ∈ G,
        |partialV G (partialV G (partialV G D.radiusEps)) p| ≤
          B*|p.1|^(ce^2+2)*|p.2|^(-ce^2-2) := by
  obtain ⟨A,hA,UA,hUA,eA,heA,hecap,HA⟩ := rrF1L1_secondSigned_source hn hΛ
  obtain ⟨B,hB,UB,hUB,eB,heB,_,HB⟩ := r63b4_secondLapseCrude_source hn hΛ
  obtain ⟨C,hC,UC,hUC,eC,heC,_,HC⟩ := r63b4_firstLapse_source hn hΛ
  obtain ⟨R,hR,UR,hUR,eR,heR,_,HR⟩ := r63b3_source hn hΛ
  obtain ⟨T,hT,UT,hUT,eT,heT,_,HT⟩ := r63b4_improvedScalar_source hn hΛ
  obtain ⟨F,hF,UF,hUF,eF,heF,_,HF⟩ := r63b4_scalarSecondClosed_source hn hΛ
  obtain ⟨J,hJ,UJ,hUJ,eJ,heJ,_,HJ⟩ := r63b4_firstRadius_source hn hΛ
  obtain ⟨M,hM,UM,hUM,eM,heM,he16,HM⟩ := r63b4_secondAnomalyRadiusWeight hn hΛ
  obtain ⟨UG,hUG,HG⟩ := epsilonRegion_uniform_order hn hΛ
  obtain ⟨_,_,US,hUS,_,HS⟩ := r63b3_clippedUniform (C := 1) (F := 0) hn hΛ
    (by norm_num) le_rfl
  let U := min UA (min UB (min UC (min UR (min UT (min UF (min UJ (min UM (min UG US))))))))
  let e := min eA (min eB (min eC (min eR (min eT (min eF (min eJ eM))))))
  let N := 64*R
  let K := N*(1+T)^2+T+T^2/2+
    2*(N*(1+T)*(1+F)+2*T*(1+F)+2*F)+(J*C+N*B+(|Λ|/2+A+M)/2)
  have hN : 0 ≤ N := by dsimp [N]; positivity
  refine ⟨K,by dsimp [K]; positivity,U,by dsimp [U]; have := hUG.1; positivity,
    e,by dsimp [e]; positivity,(min_le_left _ _).trans hecap,?_⟩
  intro c hc uIn hu hU eps he he' hi a G ce
  simp only [U,le_min_iff] at hU
  obtain ⟨hUA',hUB',hUC',hUR',hUT',hUF',hUJ',hUM',hUG',hUS'⟩ := hU
  have he' : eps < eA ∧ eps < eB ∧ eps < eC ∧ eps < eR ∧
      eps < eT ∧ eps < eF ∧ eps < eJ ∧ eps < eM := by
    simpa only [e,lt_min_iff] using he'
  obtain ⟨heA',heB',heC',heR',heT',heF',heJ',heM'⟩ := he'
  have he16' := heM'.trans_le he16
  have ha := uEps_neg he
  have hu1 : -1 < uIn := by rw [abs_of_neg hu] at hUG'; linarith only [hUG',hUG.2]
  have hTop := (HG c hc uIn ⟨by rw [abs_of_neg hu] at hUG'; linarith only [hUG'],hu⟩ eps
    ⟨he,lt_min he16' ((bn01_between_iff hu hu1 he).1 ⟨hi,ha⟩)⟩).2.1 a ⟨hi.le,le_rfl⟩
  let Q := curveCoeffEps c Λ eps
  have hParam := r63b3srcClipped_epsParameters8 hn hΛ hc he.le he16'.le
  obtain ⟨hc₀,hc₁,hQ⟩ := (riaBc_campaign_compact (by omega : 2 ≤ n) hΛ).2 hParam
  have hce : ce ≠ 0 := sq_pos_iff.mp (by linarith only [hc₀])
  have hcAbs : |ce| ≤ 1 := by
    rw [← sq_le_sq₀ (abs_nonneg ce) zero_le_one,sq_abs,one_pow]
    exact hc₁.le
  have hGQ : G ⊆ regionK (ce^2) Q uIn := r63b3srcClipped_epsRegion8 hce ha
  have hG0 : G ⊆ D0 := hGQ.trans (regionK_subset_D0 hQ)
  have hCut := ((HS (ce^2) Q hParam).2.2.2.2.1 |uIn| (abs_pos.mpr hu.ne) hUS').2.1
  obtain ⟨D,hDB,hDG,hDBc,hdD,hConeD,hSigned⟩ := HA c hc uIn hu hUA' eps he heA' hi
  obtain ⟨DB,_,hDGB,_,hdB,hConeB,hCrude⟩ := HB c hc uIn hu hUB' eps he heB' hi
  obtain ⟨DC,_,hDGC,_,hdC,hConeC,hFirst⟩ := HC c hc uIn hu hUC' eps he heC' hi
  obtain ⟨DJ,_,hDGJ,_,hdJ,hConeJ,hRadius⟩ := HJ c hc uIn hu hUJ' eps he heJ' hi
  obtain ⟨Ω,r,φ,hs,hd,hCone,hRows⟩ := HR c hc uIn hu hUR' eps he heR' hi
  obtain ⟨ΩT,rT,φT,hsT,hdT,hConeT,hScalar₁⟩ := HT c hc uIn hu hUT' eps he heT' hi
  obtain ⟨ΩF,rF,φF,hsF,hdF,hConeF,hScalar₂⟩ := HF c hc uIn hu hUF' eps he heF' hi
  have hEdge (v : ℝ) (hv : v ∈ Icc a (epsilonSeam c Λ eps)) : (a,v) ∈ G :=
    ⟨hi.le,le_rfl,hv.1,hv.2⟩
  have hUniq {O R P : ℝ × ℝ → ℝ} (hS : IsDoubleNullSolution 3 Λ G O R P)
      (hD : HasCenterData G (phiCenterLog ce) O R P)
      (hC : ∀ v, (a,v) ∈ G →
        R (a,v) = bgSourceRadius hn hΛ uIn (a,v) ∧
        P (a,v) = (1-eps)*((c/b0c n)*bgSourceScalar hn hΛ uIn (a,v))) :=
    r63b4_prescribedRegionI_eq hΛ ha hi.le hTop hS hs hD hd
      (fun v hv => (hC v (hEdge v hv)).1.trans (hCone v (hEdge v hv)).1.symm)
      (fun v hv => (hC v (hEdge v hv)).2.trans (hCone v (hEdge v hv)).2.symm)
      (fun v hv => (by norm_num : (0:ℝ) < 1/4).trans_le ((hRows _ (hEdge v hv)).2.2.2.1))
  have hSol (E : NonCollapsingSolutionData a (epsilonSeam c Λ eps) eps Λ)
      (hE : E.domainEps = G) : IsDoubleNullSolution 3 Λ G E.OmegaEpsSq E.radiusEps E.phiEps := by
    rw [← hE]
    exact E.solutionEps
  have hsD := hSol D hDG
  have hEqD := hUniq hsD hdD hConeD
  have hEqT := hUniq hsT hdT hConeT
  have hEqF := hUniq hsF hdF hConeF
  have hEqB := hUniq (hSol DB hDGB) hdB hConeB
  have hEqC := hUniq (hSol DC hDGC) hdC hConeC
  have hEqJ := hUniq (hSol DJ hDGJ) hdJ hConeJ
  have hEr : EqOn D.radiusEps r G := fun q hq => (hEqD q hq).2.1
  have hE₁ : EqOn (fun q => φT q-phi ce q) (fun q => D.phiEps q-phi ce q) G :=
    fun q hq => congrArg (fun x => x-phi ce q) ((hEqT q hq).2.2.trans (hEqD q hq).2.2.symm)
  have hE₂ : EqOn (fun q => φF q-phi ce q) (fun q => D.phiEps q-phi ce q) G :=
    fun q hq => congrArg (fun x => x-phi ce q) ((hEqF q hq).2.2.trans (hEqD q hq).2.2.symm)
  have hEB : EqOn (fun q => Real.log (DB.OmegaEpsSq q))
      (fun q => Real.log (D.OmegaEpsSq q)) G :=
    fun q hq => congrArg Real.log ((hEqB q hq).1.trans (hEqD q hq).1.symm)
  have hEC : EqOn (fun q => Real.log (DC.OmegaEpsSq q))
      (fun q => Real.log (D.OmegaEpsSq q)) G :=
    fun q hq => congrArg Real.log ((hEqC q hq).1.trans (hEqD q hq).1.symm)
  have hEJ : EqOn DJ.radiusEps D.radiusEps G :=
    fun q hq => (hEqJ q hq).2.1.trans (hEqD q hq).2.1.symm
  refine ⟨D,hDB,hDG,hDBc,hdD,hConeD,?_⟩
  intro p hp
  let X := |p.1|/|p.2|
  let d := ce^2
  let h2 := fun v => eps*(2-eps)*
    (partialV D.domain (partialV D.domain (partialV D.domain D.radius)) (a,v)/
      partialV D.domain D.radius (a,v)-
    (partialV D.domain (partialV D.domain D.radius) (a,v)/
      partialV D.domain D.radius (a,v))^2)
  let anomaly := if a < p.2 then h2 p.2 else 0
  have hp0 := hG0 hp
  have hsmall : |p.1|^2*X^d ≤ 1 := by
    have hh := riaEs_region_small (sq_nonneg ce) hc₁ hQ (by norm_num : (0:ℝ) ≤ 1)
      hu hCut (hGQ hp)
    simpa only [one_mul] using hh.trans (by norm_num : (1:ℝ)/64 ≤ 1)
  obtain ⟨_,_,_,_,_,hrLo,hrHi,_,_,_,_,_,_,hRv,_,_,hRerr,_,_,_,_,_⟩ := hRows p hp
  rw [← hEr hp] at hrLo hrHi hRerr
  rw [← partialV_congr hEr hp] at hRv
  have hr := (hdD.1 p hp).1
  have hrU : D.radiusEps p ≤ |p.1| := by
    rw [abs_of_neg (hp0.1.trans_lt hp0.2)]
    linarith only [hrHi,hp0.2,hp0.1.trans_lt hp0.2]
  have hRefR : |radius p| ≤ 2*D.radiusEps p := by
    rw [abs_of_nonneg (garfExact_radius_sign hp0).1]
    change (p.2-p.1)/2 ≤ _
    linarith only [hrLo]
  have hGap := sub_nonneg.mpr hp0.1
  have hGapR : p.2-p.1 ≤ 4*D.radiusEps p := by linarith only [hrLo]
  have hhRv : |partialV G D.radiusEps p-1/2| ≤ N*D.radiusEps p^2*X^d := by
    refine hRv.trans ?_
    calc
      _ ≤ R*((4*D.radiusEps p)^2*X^d) := by gcongr
      _ = (16*R)*D.radiusEps p^2*X^d := by ring
      _ ≤ _ := by dsimp only [N]; gcongr; linarith only [hR]
  have hhRerr : |D.radiusEps p-radius p| ≤ N*D.radiusEps p^3*X^d := by
    change |D.radiusEps p-(p.2-p.1)/2| ≤ _
    calc
      _ ≤ R*((p.2-p.1)^3*X^d) :=
        hRerr.trans (mul_le_mul_of_nonneg_left (min_le_left _ _) hR.le)
      _ ≤ R*((4*D.radiusEps p)^3*X^d) := by gcongr
      _ = _ := by dsimp only [N]; ring
  have hF₁ := (hScalar₁ p hp).2.2.2.2.1
  have hF₂ := (hScalar₂ p hp).1
  rw [partialV_congr hE₁ hp,(hEqT p hp).2.1,← hEr hp] at hF₁
  rw [partialV_congr (fun q hq => partialV_congr hE₂ hq) hp,(hEqF p hp).2.1,← hEr hp] at hF₂
  have hRvv := (hRadius p hp).2.2.1
  rw [partialV_congr (fun q hq => partialV_congr hEJ hq) hp,hEJ hp] at hRvv
  have hLog₁ := (hFirst p hp).2.2.2.1
  rw [partialV_congr hEC hp] at hLog₁
  have hLog₂ := (hCrude p hp).1
  rw [partialV_congr (fun q hq => partialV_congr hEB hq) hp] at hLog₂
  have hAnom := HM c eps uIn hc he heM'.le hu hUM' D hDB hDBc p hp
  have hA' : |anomaly| ≤ M*X^(d+2) := by
    have hEq : |anomaly| = if a < p.2 then |h2 p.2| else 0 := by
      by_cases hs : a < p.2 <;> simp [anomaly,hs]
    rw [hEq]
    refine hAnom.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
    exact mul_le_of_le_one_right hM.le (he16'.le.trans (by norm_num))
  exact r63b4_thirdRadiusPointwise (LocRi191.gtContU_solution_two hsD) hG0
    (by linarith only [hc₀]) hcAbs hN hT.le hF.le hJ.le hC.le hB.le hA.le hM.le hp hr hrU
    hsmall hRefR hhRerr hhRv hF₁ hF₂ hRvv hLog₁ hLog₂ (hSigned p hp).1 hA'

end CriticalCollapse.RrChainA
