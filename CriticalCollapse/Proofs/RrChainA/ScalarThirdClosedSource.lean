module

public import CriticalCollapse.Proofs.RrChainA.WeightedThirdAboveSeam
public import CriticalCollapse.Proofs.RrChainA.ScalarThirdBackConversion

@[expose] public section
namespace CriticalCollapse.RrChainA
open Set DoubleNull GarfExact NCData Elem Ri211 Ria279 Riabc272 Rij276 MiscBGB Rrx294 GammaCe RiEps

/-- R63B-4 K6b, the physical third scalar derivative throughout the
closed prescribed Region I development. Below and on the seam the
reference solution supplies the estimate, while above the seam the
weighted transport and scalar back-conversion supply it. -/
theorem r63b4_scalarThirdClosed_source {n : ℕ} {Λ : ℝ} (hn : 4 ≤ n) (hΛ : Λ < 0) :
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
        let f := fun q => D.phiEps q-phi ce q
        |partialV G (partialV G (partialV G f)) p| ≤ B*(|p.1|^(ce^2+1)*|p.2|^(-ce^2-2)) := by
  obtain ⟨A,hA,UA,hUA,eA,heA,hecap,HA⟩ := r63b4_weightedThirdAboveSeam_source hn hΛ
  obtain ⟨B,hB,UB,hUB,eB,heB,_,HB⟩ := r63b4_higherScalarBelowSeam_source hn hΛ
  obtain ⟨J,hJ,UJ,hUJ,eJ,heJ,_,HJ⟩ := r63b4_firstRadius_source hn hΛ
  obtain ⟨P,hP,UP,hUP,eP,heP,_,HP⟩ := r63b4_thirdRadius_source hn hΛ
  obtain ⟨C,hC,UC,hUC,eC,heC,_,HC⟩ := r63b4_improvedScalar_source hn hΛ
  obtain ⟨F,hF,UF,hUF,eF,heF,_,HF⟩ := r63b4_scalarSecondClosed_source hn hΛ
  obtain ⟨_,_,UR,hUR,eR,heR,_,HR⟩ := r63b3_source hn hΛ
  obtain ⟨_,_,US,hUS,_,HS⟩ := r63b3_clippedUniform (C := 1) (F := 0) hn hΛ
    (by norm_num) le_rfl
  let U := min UA (min UB (min UJ (min UP (min UC (min UF (min UR US))))))
  let e := min eA (min eB (min eJ (min eP (min eC (min eF eR)))))
  let T := C+F
  let K := A+3*T+2*J*T+C*P+C*J+C
  have hT : 0 ≤ T := by dsimp [T]; positivity
  have hK : 0 ≤ K := by dsimp [K]; positivity
  refine ⟨K+B,add_pos_of_nonneg_of_pos hK hB,U,by dsimp [U]; positivity,
    e,by dsimp [e]; positivity,(min_le_left _ _).trans hecap,?_⟩
  intro c hc uIn hu hU eps he he' hi a G ce
  simp only [U,le_min_iff] at hU
  obtain ⟨hUA',hUB',hUJ',hUP',hUC',hUF',hUR',hUS'⟩ := hU
  have he' : eps < eA ∧ eps < eB ∧ eps < eJ ∧ eps < eP ∧
      eps < eC ∧ eps < eF ∧ eps < eR := by simpa only [e,lt_min_iff] using he'
  obtain ⟨heA',heB',heJ',heP',heC',heF',heR'⟩ := he'
  have hnR : (4 : ℝ) ≤ n := by exact_mod_cast hn
  have hCap16 : 1/(200*(n:ℝ)^2) ≤ 1/16 := by
    apply (div_le_iff₀ (by positivity : 0 < 200*(n:ℝ)^2)).2
    nlinarith only [hnR,sq_nonneg ((n:ℝ)-4)]
  have he16 := (heA'.trans_le hecap).trans_le hCap16
  have ha := uEps_neg he
  let Kc := curveCoeffEps c Λ eps
  have hParam := r63b3srcClipped_epsParameters8 hn hΛ hc he.le he16.le
  obtain ⟨hc₀,hc₁,hKc⟩ := (riaBc_campaign_compact (by omega : 2 ≤ n) hΛ).2 hParam
  have hce : ce ≠ 0 := sq_pos_iff.mp (by linarith only [hc₀])
  have hGk : G ⊆ regionK (ce^2) Kc uIn := r63b3srcClipped_epsRegion8 hce ha
  have hG0 := hGk.trans (regionK_subset_D0 hKc)
  have hCut := ((HS (ce^2) Kc hParam).2.2.2.2.1 |uIn| (abs_pos.mpr hu.ne) hUS').2.1
  obtain ⟨D,hDB,hDG,hDBc,hdD,hConeD,hWeighted⟩ := HA c hc uIn hu hUA' eps he heA' hi
  obtain ⟨DJ,_,hDGJ,_,hdJ,hConeJ,hRadius₂⟩ := HJ c hc uIn hu hUJ' eps he heJ' hi
  obtain ⟨DP,_,hDGP,_,hdP,hConeP,hRadius₃⟩ := HP c hc uIn hu hUP' eps he heP' hi
  obtain ⟨ΩC,rC,φC,hsC,hdC,hConeC,hScalar₁⟩ := HC c hc uIn hu hUC' eps he heC' hi
  obtain ⟨ΩF,rF,φF,hsF,hdF,hConeF,hScalar₂⟩ := HF c hc uIn hu hUF' eps he heF' hi
  obtain ⟨Ω,r,φ,hs,hd,hCone,hRows⟩ := HR c hc uIn hu hUR' eps he heR' hi
  have hSol (E : NonCollapsingSolutionData a (epsilonSeam c Λ eps) eps Λ)
      (hE : E.domainEps = G) : IsDoubleNullSolution 3 Λ G E.OmegaEpsSq E.radiusEps E.phiEps := by
    rw [← hE]
    exact E.solutionEps
  have hsD := hSol D hDG
  have hEdge (v : ℝ) (hv : v ∈ Icc a (epsilonSeam c Λ eps)) : (a,v) ∈ G :=
    ⟨hi.le,le_rfl,hv.1,hv.2⟩
  have hUniq {O R Z : ℝ × ℝ → ℝ} (hS : IsDoubleNullSolution 3 Λ G O R Z)
      (hD : HasCenterData G (phiCenterLog ce) O R Z)
      (hC : ∀ v, (a,v) ∈ G →
        R (a,v) = bgSourceRadius hn hΛ uIn (a,v) ∧
        Z (a,v) = (1-eps)*((c/b0c n)*bgSourceScalar hn hΛ uIn (a,v))) :=
    r63b4_prescribedRegionI_eq hΛ ha hi.le D.hab hS hs hD hd
      (fun v hv => (hC v (hEdge v hv)).1.trans (hCone v (hEdge v hv)).1.symm)
      (fun v hv => (hC v (hEdge v hv)).2.trans (hCone v (hEdge v hv)).2.symm)
      (fun v hv => (by norm_num : (0:ℝ) < 1/4).trans_le ((hRows _ (hEdge v hv)).2.2.2.1))
  have hEqD := hUniq hsD hdD hConeD
  have hEqJ := hUniq (hSol DJ hDGJ) hdJ hConeJ
  have hEqP := hUniq (hSol DP hDGP) hdP hConeP
  have hEqC := hUniq hsC hdC hConeC
  have hEqF := hUniq hsF hdF hConeF
  let rD := D.radiusEps
  have hEqR : EqOn rD r G := fun q hq => (hEqD q hq).2.1
  have hRJ : EqOn DJ.radiusEps rD G := fun q hq => (hEqJ q hq).2.1.trans (hEqR hq).symm
  have hRP : EqOn DP.radiusEps rD G := fun q hq => (hEqP q hq).2.1.trans (hEqR hq).symm
  have hE₁ : EqOn (fun q => φC q-phi ce q) (fun q => D.phiEps q-phi ce q) G :=
    fun q hq => congrArg (fun x => x-phi ce q) ((hEqC q hq).2.2.trans (hEqD q hq).2.2.symm)
  have hE₂ : EqOn (fun q => φF q-phi ce q) (fun q => D.phiEps q-phi ce q) G :=
    fun q hq => congrArg (fun x => x-phi ce q) ((hEqF q hq).2.2.trans (hEqD q hq).2.2.symm)
  have hBelow := HB c hc uIn hu hUB' eps he heB' hi D.OmegaEpsSq D.radiusEps D.phiEps hsD hdD
  refine ⟨D,hDB,hDG,hDBc,hdD,hConeD,?_⟩
  intro p hp f
  by_cases hAbove : a < p.2
  · have hOff := hp.2.1.trans_lt hAbove
    have hp0 := hG0 hp
    have hUpos := abs_pos.mpr (hp0.1.trans_lt hp0.2).ne
    have hVpos := abs_pos.mpr hp0.2.ne
    have hVU : |p.2| ≤ |p.1| := by
      rw [abs_of_neg hp0.2,abs_of_neg (hp0.1.trans_lt hp0.2)]
      exact neg_le_neg hp0.1
    obtain ⟨_,_,_,hvLo,hvHi,hrLo,hrHi,_⟩ := hRows p hp
    rw [← hEqR hp] at hrLo hrHi
    have hr : 0 < rD p := by linarith only [hrLo,hOff]
    have hrU : rD p ≤ |p.1| := by
      rw [abs_of_neg (hp0.1.trans_lt hp0.2)]
      linarith only [hrHi,hp0.2,hp0.1.trans_lt hp0.2]
    have hRv : |partialV G rD p| ≤ 1 := by
      rw [partialV_congr hEqR hp,abs_of_nonneg ((by norm_num : (0:ℝ) ≤ 1/4).trans hvLo)]
      exact hvHi.trans (by norm_num)
    have hSmall := riaEs_region_small (sq_nonneg ce) hc₁ hKc (by norm_num : 0 ≤ (1:ℝ))
      hu hCut (hGk hp)
    have hSmall' : |p.1|^2*(|p.1|/|p.2|)^(ce^2) ≤ 1 := by
      simpa only [one_mul] using hSmall.trans (by norm_num : (1:ℝ)/64 ≤ 1)
    have hfv := (hScalar₁ p hp).2.2.2.2.1
    have hf₀ := (hScalar₁ p hp).2.2.1
    have hfvv := (hScalar₂ p hp).1
    rw [partialV_congr hE₁ hp,(hEqC p hp).2.1,← hEqR hp] at hfv
    rw [hE₁ hp,(hEqC p hp).2.1,← hEqR hp] at hf₀
    rw [partialV_congr (fun q hq => partialV_congr hE₂ hq) hp,(hEqF p hp).2.1,← hEqR hp,
      mul_assoc (F*rD p)] at hfvv
    have hR₂ := (hRadius₂ p hp).2.2.1
    have hR₃ := hRadius₃ p hp
    rw [partialV_congr (fun q hq => partialV_congr hRJ hq) hp,hRJ hp] at hR₂
    rw [partialV_congr (fun q hq => partialV_congr (fun z hz => partialV_congr hRP hz) hq) hp,mul_assoc] at hR₃
    have hf : ContDiffOn ℝ 3 f G :=
      hsD.2.2.2.2.1.sub (((garfExact_smooth ce).2.of_le (by norm_num)).mono hG0)
    have hh := r63b4_scalarThirdBackConversion hsD.2.1 (hsD.2.2.2.1.of_le (by norm_num)) hf
      hp hr hUpos hVpos hVU hrU (d := ce^2) hC.le hT hA.le hJ.le hP.le
      hSmall' hf₀ (hfv.trans (by gcongr; dsimp [T]; linarith))
      (hfvv.trans (by gcongr; dsimp [T]; linarith)) hRv hR₂ hR₃ (hWeighted p hp hAbove)
    change |partialV G (partialV G (partialV G f)) p| ≤ K*_ at hh
    exact hh.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hB.le) (by positivity))
  · have hh := (hBelow p hp (le_of_not_gt hAbove)).2.2.2
    rw [mul_assoc] at hh
    exact hh.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hK) (by positivity))

end CriticalCollapse.RrChainA
