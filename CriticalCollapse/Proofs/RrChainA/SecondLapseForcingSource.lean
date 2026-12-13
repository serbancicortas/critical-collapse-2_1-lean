module

public import CriticalCollapse.Proofs.RrChainA.SecondLapseForcingBound
public import CriticalCollapse.Proofs.RrChainA.ScalarSecondClosedSource
public import CriticalCollapse.Proofs.RrChainA.ImprovedScalarFullSource
public import CriticalCollapse.Proofs.RrChainA.FirstLapseFullSource

@[expose] public section
namespace CriticalCollapse.RrChainA
open Set DoubleNull GarfExact NCData Elem Ri211 Ria279 Riabc272 Rij276 MiscBGB Rrx294 GammaCe RiEps

/-- R63B-4 K5c, arXiv v1 L.1236, on the full prescribed Region I
development. Uniqueness puts both scalar rows and the crude first
lapse on the same fields before applying the commuted equation. -/
theorem r63b4_secondLapseForcing_source {n : ℕ} {Λ : ℝ} (hn : 4 ≤ n) (hΛ : Λ < 0) :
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
        |partialU G (partialV G (partialV G (logLapseError D.OmegaEpsSq ce))) p| ≤
          B*|p.1|^(ce^2)*|p.2|^(-ce^2-1) := by
  obtain ⟨A,hA,UA,hUA,eA,heA,_,HA⟩ := r63b4_improvedScalar_source hn hΛ
  obtain ⟨B,hB,UB,hUB,eB,heB,_,HB⟩ := r63b4_scalarSecondClosed_source hn hΛ
  obtain ⟨C,hC,UC,hUC,eC,heC,hecap,HC⟩ := r63b4_firstLapse_source hn hΛ
  obtain ⟨R,hR,UR,hUR,eR,heR,_,HR⟩ := r63b3_source hn hΛ
  obtain ⟨UG,hUG,HG⟩ := epsilonRegion_uniform_order hn hΛ
  obtain ⟨_,_,US,hUS,_,HS⟩ := r63b3_clippedUniform (C := 1) (F := 0) hn hΛ
    (by norm_num) le_rfl
  let U := min UA (min UB (min UC (min UR (min UG US))))
  let e := min eA (min eB (min eC eR))
  let J := A*(1+A)+A+A*(1+B)+B+(|Λ|/2)*C
  have heCap : e ≤ 1/(200*(n : ℝ)^2) :=
    ((min_le_right eA _).trans ((min_le_right eB _).trans (min_le_left eC eR))).trans hecap
  refine ⟨J,by dsimp [J]; positivity,U,by dsimp [U]; have := hUG.1; positivity,
    e,by dsimp [e]; positivity,heCap,?_⟩
  intro c hc uIn hu hU eps he he' hi a G ce
  simp only [U,le_min_iff] at hU
  obtain ⟨hUA',hUB',hUC',hUR',hUG',hUS'⟩ := hU
  have he' : eps < eA ∧ eps < eB ∧ eps < eC ∧ eps < eR := by
    simpa only [e,lt_min_iff] using he'
  obtain ⟨heA',heB',heC',heR'⟩ := he'
  have hnR : (4 : ℝ) ≤ n := by exact_mod_cast hn
  have he16 : eps < 1/16 :=
    (heC'.trans_le hecap).trans_le ((div_le_iff₀ (by positivity : 0 < 200*(n:ℝ)^2)).2
      (by nlinarith only [hnR,sq_nonneg ((n:ℝ)-4)]))
  have ha := uEps_neg he
  have hu1 : -1 < uIn := by rw [abs_of_neg hu] at hUG'; linarith only [hUG',hUG.2]
  have hGeom := HG c hc uIn ⟨by rw [abs_of_neg hu] at hUG'; linarith only [hUG'],hu⟩ eps
    ⟨he,lt_min he16 ((bn01_between_iff hu hu1 he).1 ⟨hi,ha⟩)⟩
  have hTop := hGeom.2.1 a ⟨hi.le,le_rfl⟩
  have hClose := hGeom.2.2
  let K := curveCoeffEps c Λ eps
  have hParam := r63b3srcClipped_epsParameters8 hn hΛ hc he.le he16.le
  obtain ⟨hce0,hce1,hK⟩ := (riaBc_campaign_compact (by omega : 2 ≤ n) hΛ).2 hParam
  have hce : ce ≠ 0 := sq_pos_iff.mp (by linarith only [hce0])
  have hGk : G ⊆ regionK (ce^2) K uIn := r63b3srcClipped_epsRegion8 hce ha
  have hG0 : G ⊆ D0 := hGk.trans (regionK_subset_D0 hK)
  have hCut := ((HS (ce^2) K hParam).2.2.2.2.1 |uIn| (abs_pos.mpr hu.ne) hUS').2.1
  obtain ⟨Ω,r,φ,hs,hd,htrace,hRows⟩ := HR c hc uIn hu hUR' eps he heR' hi
  obtain ⟨D,hDB,hDG,hDBc,hdD,hConeD,hLapse⟩ := HC c hc uIn hu hUC' eps he heC' hi
  obtain ⟨ΩA,rA,φA,hsA,hdA,hConeA,hArows⟩ := HA c hc uIn hu hUA' eps he heA' hi
  obtain ⟨ΩB,rB,φB,hsB,hdB,hConeB,hBrows⟩ := HB c hc uIn hu hUB' eps he heB' hi
  change D.domainEps = G at hDG
  have hsD : IsDoubleNullSolution 3 Λ G D.OmegaEpsSq D.radiusEps D.phiEps := by
    rw [← hDG]
    exact D.solutionEps
  have hEdge (v : ℝ) (hv : v ∈ Icc a (vCurveEps c Λ eps a)) : (a,v) ∈ G :=
    ⟨hi.le,le_rfl,hv.1,hv.2⟩
  have hUniq {O R P : ℝ × ℝ → ℝ} (hS : IsDoubleNullSolution 3 Λ G O R P)
      (hD : HasCenterData G (phiCenterLog ce) O R P)
      (hC : ∀ v, (a,v) ∈ G →
        R (a,v) = bgSourceRadius hn hΛ uIn (a,v) ∧
        P (a,v) = (1-eps)*((c/b0c n)*bgSourceScalar hn hΛ uIn (a,v))) :=
    r63b4_prescribedRegionI_eq hΛ ha hi.le hTop hS hs hD hd
      (fun v hv => (hC v (hEdge v hv)).1.trans (htrace v (hEdge v hv)).1.symm)
      (fun v hv => (hC v (hEdge v hv)).2.trans (htrace v (hEdge v hv)).2.symm)
      (fun v hv => (by norm_num : (0:ℝ) < 1/4).trans_le ((hRows _ (hEdge v hv)).2.2.2.1))
  have hEqD := hUniq hsD hdD hConeD
  have hEqA := hUniq hsA hdA hConeA
  have hEqB := hUniq hsB hdB hConeB
  let f := fun q => D.phiEps q-phi ce q
  let fA := fun q => φA q-phi ce q
  let fB := fun q => φB q-phi ce q
  have hFA : EqOn fA f G := fun q hq => by
    dsimp [fA,f]
    rw [(hEqA q hq).2.2,(hEqD q hq).2.2]
  have hFB : EqOn fB f G := fun q hq => by
    dsimp [fB,f]
    rw [(hEqB q hq).2.2,(hEqD q hq).2.2]
  have hFAV : EqOn (partialV G fA) (partialV G f) G := fun q hq => partialV_congr hFA hq
  have hFBV : EqOn (partialV G fB) (partialV G f) G := fun q hq => partialV_congr hFB hq
  refine ⟨D,hDB,hDG,hDBc,hdD,hConeD,?_⟩
  intro p hp
  have hNeg := hG0 hp
  have hrU : D.radiusEps p ≤ |p.1| := by
    rw [(hEqD p hp).2.1,abs_of_neg (hNeg.1.trans_lt hNeg.2)]
    linarith only [(hRows p hp).2.2.2.2.2.2.1,hNeg.2,hNeg.1.trans_lt hNeg.2]
  have hSmall : |p.1|^2*(|p.1|/|p.2|)^(ce^2) ≤ 1 := by
    have hh := riaEs_region_small (sq_nonneg ce) hce1 hK (by norm_num : (0:ℝ) ≤ 1)
      hu hCut (hGk hp)
    simpa only [one_mul] using hh.trans (by norm_num : (1:ℝ)/64 ≤ 1)
  have hceAbs : |ce| ≤ 1 := by
    rw [← sq_le_sq₀ (abs_nonneg ce) zero_le_one,sq_abs,one_pow]
    exact hce1.le
  obtain ⟨_,_,_,hUrow,hVrow,hUVrow⟩ := hArows p hp
  change |partialU G fA p| ≤ A*min _ _ at hUrow
  change |partialV G fA p| ≤ _ at hVrow
  change |partialU G (partialV G fA) p| ≤ _ at hUVrow
  have hVVrow := (hBrows p hp).1
  change |partialV G (partialV G fB) p| ≤ _ at hVVrow
  have hRA : rA p = D.radiusEps p := (hEqA p hp).2.1.trans (hEqD p hp).2.1.symm
  have hRB : rB p = D.radiusEps p := (hEqB p hp).2.1.trans (hEqD p hp).2.1.symm
  rw [partialU_congr hFA hp,hRA] at hUrow
  rw [hFAV hp,hRA] at hVrow
  rw [partialU_congr hFAV hp,hRA] at hUVrow
  rw [partialV_congr hFBV hp,hRB] at hVVrow
  have hUrow' := hUrow.trans (mul_le_mul_of_nonneg_left (min_le_right _ _) hA.le)
  have hBound := r63b4_secondLapseForcingBound hsD hG0 hceAbs
    (by linarith only [hce0]) hA.le hB.le hC.le hp (hClose hp) (hdD.1 p hp).1 hrU
    hSmall hUVrow hVrow hUrow' hVVrow (hLapse p hp).2.2.2.2
  simpa only [mul_assoc] using hBound

end CriticalCollapse.RrChainA
