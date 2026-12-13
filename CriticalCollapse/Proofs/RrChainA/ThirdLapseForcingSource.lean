module

public import CriticalCollapse.Proofs.RrChainA.ThirdLapseForcingPointwise
public import CriticalCollapse.Proofs.RrChainA.ScalarThirdClosedSource

@[expose] public section
namespace CriticalCollapse.RrChainA
open Set DoubleNull GarfExact NCData Elem Ri211 Ria279 Riabc272 Rij276 MiscBGB Rrx294 GammaCe

/-- R63B-4 K6c, the twice-differentiated lapse wave source estimate
on the whole prescribed development. The third scalar estimate and
the crude second lapse bound are transferred by prescribed-data uniqueness. -/
theorem r63b4_thirdLapseForcing_source {n : ℕ} {Λ : ℝ} (hn : 4 ≤ n) (hΛ : Λ < 0) :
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
        let L := logLapseError D.OmegaEpsSq ce
        |partialV G (partialV G (partialU G (partialV G L))) p| ≤
          B*(|p.1|/|p.2|)^(ce^2)/|p.2|^2 := by
  obtain ⟨C,hC,UC,hUC,eC,heC,hecap,HC⟩ := r63b4_scalarThirdClosed_source hn hΛ
  obtain ⟨O,hO,UO,hUO,eO,heO,_,HO⟩ := r63b4_secondLapseCrude_source hn hΛ
  obtain ⟨T,hT,UT,hUT,eT,heT,_,HT⟩ := r63b4_improvedScalar_source hn hΛ
  obtain ⟨B,hB,UB,hUB,eB,heB,_,HB⟩ := r63b4_scalarSecondClosed_source hn hΛ
  obtain ⟨_,_,UR,hUR,eR,heR,_,HR⟩ := r63b3_source hn hΛ
  obtain ⟨UG,hUG,HG⟩ := RiEps.epsilonRegion_uniform_order hn hΛ
  obtain ⟨_,_,US,hUS,_,HS⟩ := r63b3_clippedUniform (C := 1) (F := 0) hn hΛ
    (by norm_num) le_rfl
  let U := min UC (min UO (min UT (min UB (min UR (min UG US)))))
  let e := min eC (min eO (min eT (min eB eR)))
  let A := T+O
  let K := B*(1+A)+A+2*A*(1+B)+2*B+A*(1+C)+C+(|Λ|/2)*A
  have hA : 0 ≤ A := by dsimp [A]; positivity
  refine ⟨K,by dsimp [K]; positivity,U,by dsimp [U]; have := hUG.1; positivity,
    e,by dsimp [e]; positivity,(min_le_left _ _).trans hecap,?_⟩
  intro c hc uIn hu hU eps he he' hi a G ce
  simp only [U,le_min_iff] at hU
  obtain ⟨hUC',hUO',hUT',hUB',hUR',hUG',hUS'⟩ := hU
  have he' : eps < eC ∧ eps < eO ∧ eps < eT ∧ eps < eB ∧ eps < eR := by
    simpa only [e,lt_min_iff] using he'
  obtain ⟨heC',heO',heT',heB',heR'⟩ := he'
  have hnR : (4 : ℝ) ≤ n := by exact_mod_cast hn
  have hCap16 : 1/(200*(n:ℝ)^2) ≤ 1/16 := by
    apply (div_le_iff₀ (by positivity : 0 < 200*(n:ℝ)^2)).2
    nlinarith only [hnR,sq_nonneg ((n:ℝ)-4)]
  have he16 := (heC'.trans_le hecap).trans_le hCap16
  have ha := uEps_neg he
  have hu1 : -1 < uIn := by rw [abs_of_neg hu] at hUG'; linarith only [hUG',hUG.2]
  have hClose := (HG c hc uIn ⟨by rw [abs_of_neg hu] at hUG'; linarith only [hUG'],hu⟩ eps
    ⟨he,lt_min he16 ((bn01_between_iff hu hu1 he).1 ⟨hi,ha⟩)⟩).2.2
  let Kc := curveCoeffEps c Λ eps
  have hParam := r63b3srcClipped_epsParameters8 hn hΛ hc he.le he16.le
  obtain ⟨hc₀,hc₁,hKc⟩ := (riaBc_campaign_compact (by omega : 2 ≤ n) hΛ).2 hParam
  have hce : ce ≠ 0 := sq_pos_iff.mp (by linarith only [hc₀])
  have hcAbs : |ce| ≤ 1 := by
    rw [← sq_le_sq₀ (abs_nonneg ce) zero_le_one,sq_abs,one_pow]
    exact hc₁.le
  have hGk : G ⊆ regionK (ce^2) Kc uIn := r63b3srcClipped_epsRegion8 hce ha
  have hG0 := hGk.trans (regionK_subset_D0 hKc)
  have hCut := ((HS (ce^2) Kc hParam).2.2.2.2.1 |uIn| (abs_pos.mpr hu.ne) hUS').2.1
  obtain ⟨D,hDB,hDG,hDBc,hdD,hConeD,hThird⟩ := HC c hc uIn hu hUC' eps he heC' hi
  obtain ⟨DO,_,hDGO,_,hdO,hConeO,hLapse⟩ := HO c hc uIn hu hUO' eps he heO' hi
  obtain ⟨ΩT,rT,φT,hsT,hdT,hConeT,hScalar₁⟩ := HT c hc uIn hu hUT' eps he heT' hi
  obtain ⟨ΩB,rB,φB,hsB,hdB,hConeB,hScalar₂⟩ := HB c hc uIn hu hUB' eps he heB' hi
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
  have hEqO := hUniq (hSol DO hDGO) hdO hConeO
  have hEqT := hUniq hsT hdT hConeT
  have hEqB := hUniq hsB hdB hConeB
  let rD := D.radiusEps
  have hEqR : EqOn rD r G := fun q hq => (hEqD q hq).2.1
  have hEqL : EqOn DO.OmegaEpsSq D.OmegaEpsSq G :=
    fun q hq => (hEqO q hq).1.trans (hEqD q hq).1.symm
  let f := fun q => D.phiEps q-phi ce q
  have hE₁ : EqOn (fun q => φT q-phi ce q) f G :=
    fun q hq => congrArg (fun x => x-phi ce q) ((hEqT q hq).2.2.trans (hEqD q hq).2.2.symm)
  have hE₂ : EqOn (fun q => φB q-phi ce q) f G :=
    fun q hq => congrArg (fun x => x-phi ce q) ((hEqB q hq).2.2.trans (hEqD q hq).2.2.symm)
  refine ⟨D,hDB,hDG,hDBc,hdD,hConeD,?_⟩
  intro p hp L
  have hp0 := hG0 hp
  have hUpos := abs_pos.mpr (hp0.1.trans_lt hp0.2).ne
  have hVpos := abs_pos.mpr hp0.2.ne
  have hr := (hdD.1 p hp).1
  have hrU : rD p ≤ |p.1| := by
    rw [hEqR hp,abs_of_neg (hp0.1.trans_lt hp0.2)]
    linarith only [(hRows p hp).2.2.2.2.2.2.1,hp0.2,hp0.1.trans_lt hp0.2]
  have hSmall := riaEs_region_small (sq_nonneg ce) hc₁ hKc (by norm_num : 0 ≤ (1:ℝ))
    hu hCut (hGk hp)
  have hSmall' : |p.1|^2*(|p.1|/|p.2|)^(ce^2) ≤ 1 := by
    simpa only [one_mul] using hSmall.trans (by norm_num : (1:ℝ)/64 ≤ 1)
  have hF₁ := (hScalar₁ p hp).2.2.2.2.1
  have hFuv := (hScalar₁ p hp).2.2.2.2.2
  have hFu := (hScalar₁ p hp).2.2.2.1
  have hE₁v : EqOn (partialV G (fun q => φT q-phi ce q)) (partialV G f) G :=
    fun _ hq => partialV_congr hE₁ hq
  dsimp only at hF₁ hFuv
  rw [hE₁v hp,(hEqT p hp).2.1,← hEqR hp,c2phiL_scalar_weight hUpos hVpos,← mul_assoc] at hF₁
  rw [partialU_congr hE₁v hp,(hEqT p hp).2.1,← hEqR hp,
    c2phiL_scalar_weight hUpos hVpos,← mul_assoc] at hFuv
  have hFu' := hFu.trans (mul_le_mul_of_nonneg_left (min_le_right _ _) hT.le)
  dsimp only at hFu'
  rw [partialU_congr hE₁ hp,(hEqT p hp).2.1,← hEqR hp,c2phiL_scalar_weight hUpos hVpos] at hFu'
  obtain ⟨hF₂,hFuvv⟩ := hScalar₂ p hp
  have hE₂vv : EqOn (partialV G (partialV G (fun q => φB q-phi ce q)))
      (partialV G (partialV G f)) G :=
    fun _ hq => partialV_congr (fun _ hz => partialV_congr hE₂ hz) hq
  rw [hE₂vv hp,(hEqB p hp).2.1,← hEqR hp,mul_assoc (B*rD p),
    c2phiMain_T_weight hUpos hVpos,← mul_div_assoc] at hF₂
  rw [partialU_congr hE₂vv hp,mul_assoc,c2phiMain_T_weight hUpos hVpos,← mul_div_assoc] at hFuvv
  have hF₃ := hThird p hp
  rw [← ribF2_finalWeight (d := ce^2) hUpos hVpos,← mul_div_assoc,← mul_assoc] at hF₃
  have hΩ := (hLapse p hp).2
  rw [partialV_congr (fun _ hq => partialV_congr hEqL hq) hp] at hΩ
  have hTA : T ≤ A := le_add_of_nonneg_right hO.le
  have hOA : O ≤ A := le_add_of_nonneg_left hT.le
  exact r63b4_thirdLapseForcingPointwise
    (LocRi191.gtContU_solution_two hsD) hsD.2.2.2.2.1 hG0 hClose
    (by linarith only [hc₀]) hcAbs hA hB.le hC.le hp hr hrU hSmall'
    (hF₁.trans (by gcongr)) (hFuv.trans (by gcongr))
    (by
      apply LE.le.trans hFu'
      simp only [mul_assoc]
      gcongr)
    hF₂ hFuvv hF₃ (hΩ.trans (by gcongr))

end CriticalCollapse.RrChainA
