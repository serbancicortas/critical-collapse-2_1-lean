module

public import CriticalCollapse.Proofs.RrChainA.ThirdScalarForcingSource
public import CriticalCollapse.Proofs.RrChainA.ScalarForcingSecondCentre
public import CriticalCollapse.Proofs.RrChainA.ScalarForcingDerivativeSource

@[expose] public section
namespace CriticalCollapse.RrChainA
open Set DoubleNull GarfExact NCData Elem Ria279 Rij276 Ri211 Rrx294 GammaCe Riabc272 LocRi191 MiscBGB RiEps

/-- R63B-4 K6a on the actual prescribed development. The second outgoing
forcing derivative has the closed-region bound. The weighted commuted
wave estimate uses the inverse square root on the positive-radius part. -/
theorem r63b4_thirdScalarForcingClosed_source {n : ℕ} {Λ : ℝ}
    (hn : 4 ≤ n) (hΛ : Λ < 0) :
    ∃ B > 0, ∃ U > 0, ∃ e > 0, e ≤ 1/(200*(n : ℝ)^2) ∧
    ∀ c : ℝ, c^2 = (2*(n : ℝ)-1)/(2*(n : ℝ)) →
    ∀ uIn < 0, |uIn| ≤ U →
    ∀ eps : ℝ, 0 < eps → eps < e → uIn < uEps eps →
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
      ∀ p ∈ G,
        let F := scalarForcing G D.radiusEps ce
        let f := fun q => D.phiEps q-phi ce q
        let W := |p.1|^(ce^2+1)*|p.2|^(-ce^2-2)
        |partialV G (partialV G F) p| ≤ B*W ∧
        (p.1 < p.2 → |partialV G (partialV G (partialU G (partialV G
          (fun q => Real.sqrt (D.radiusEps q)*f q)))) p| ≤
          B*W/Real.sqrt (D.radiusEps p)) := by
  obtain ⟨A,hA,UA,hUA,eA,heA,_,HA⟩ := r63b4_scalarForcingV_source hn hΛ
  obtain ⟨B,hB,UB,hUB,eB,heB,hCap,HB⟩ := r63b4_thirdScalarForcing_source hn hΛ
  obtain ⟨_,_,UR,hUR,eR,heR,_,HR⟩ := r63b3_source hn hΛ
  obtain ⟨UG,hUG,HG⟩ := epsilonRegion_uniform_order hn hΛ
  let U := min UA (min UB (min UR UG))
  let e := min eB (min eA eR)
  refine ⟨A+B,by positivity,U,by dsimp [U]; have := hUG.1; positivity,
    e,by dsimp [e]; positivity,(min_le_left _ _).trans hCap,?_⟩
  intro c hc uIn hu hU eps he he' hi a G ce
  simp only [U,le_min_iff] at hU
  obtain ⟨hUA',hUB',hUR',hUG'⟩ := hU
  have he' : eps < eB ∧ eps < eA ∧ eps < eR := by
    simpa only [e,lt_min_iff] using he'
  obtain ⟨heB',heA',heR'⟩ := he'
  have hnR : (4 : ℝ) ≤ n := by exact_mod_cast hn
  have he16 := (heB'.trans_le hCap).trans_le
    ((div_le_iff₀ (by positivity : 0 < 200*(n:ℝ)^2)).2
      (show (1:ℝ) ≤ 1/16*(200*(n:ℝ)^2) by nlinarith only [hnR,sq_nonneg ((n:ℝ)-4)]))
  have ha := uEps_neg he
  have hu1 : -1 < uIn := by rw [abs_of_neg hu] at hUG'; linarith only [hUG',hUG.2]
  have hClose := (HG c hc uIn ⟨by rw [abs_of_neg hu] at hUG'; linarith only [hUG'],hu⟩ eps
    ⟨he,lt_min he16 ((bn01_between_iff hu hu1 he).1 ⟨hi,ha⟩)⟩).2.1
  obtain ⟨hc₀,hc₁⟩ := rrP_sourceParameterBounds hn hc
  have hShift := rrP_parameterShifts hc₀ hc₁ he.le he16.le
  have hce : ce ≠ 0 := sq_pos_iff.mp (by linarith only [hShift.2.2.2.1])
  obtain ⟨D,hDB,hDG,hDBc,hdD,hConeD,hThird⟩ := HB c hc uIn hu hUB' eps he heB' hi
  obtain ⟨O₁,r₁,φ₁,hs₁,hd₁,hCone₁,_,_,hFirst⟩ := HA c hc uIn hu hUA' eps he heA' hi
  obtain ⟨Ω,r,φ,hs,hd,hCone,hRows⟩ := HR c hc uIn hu hUR' eps he heR' hi
  change D.domainEps = G at hDG
  have hsD : IsDoubleNullSolution 3 Λ G D.OmegaEpsSq D.radiusEps D.phiEps := by
    rw [← hDG]
    exact D.solutionEps
  have hEdge (v : ℝ) (hv : v ∈ Icc a (epsilonSeam c Λ eps)) : (a,v) ∈ G :=
    ⟨hi.le,le_rfl,hv.1,hv.2⟩
  have hUniq {O R P : ℝ × ℝ → ℝ} (hS : IsDoubleNullSolution 3 Λ G O R P)
      (hD : HasCenterData G (phiCenterLog ce) O R P)
      (hC : ∀ v, (a,v) ∈ G →
        R (a,v) = bgSourceRadius hn hΛ uIn (a,v) ∧
        P (a,v) = (1-eps)*((c/b0c n)*bgSourceScalar hn hΛ uIn (a,v))) :=
    r63b4_prescribedRegionI_eq hΛ ha hi.le D.hab hS hs hD hd
      (fun v hv => (hC v (hEdge v hv)).1.trans (hCone v (hEdge v hv)).1.symm)
      (fun v hv => (hC v (hEdge v hv)).2.trans (hCone v (hEdge v hv)).2.symm)
      (fun v hv => (by norm_num : (0:ℝ) < 1/4).trans_le ((hRows _ (hEdge v hv)).2.2.2.1))
  have hD := hUniq hsD hdD hConeD
  have h₁ := hUniq hs₁ hd₁ hCone₁
  have hRadius : EqOn r₁ D.radiusEps G :=
    fun p hp => (h₁ p hp).2.1.trans (hD p hp).2.1.symm
  have hForce : EqOn (scalarForcing G r₁ ce) (scalarForcing G D.radiusEps ce) G := by
    intro p hp
    unfold scalarForcing
    rw [hRadius hp,partialU_congr hRadius hp,partialV_congr hRadius hp]
  have hFirstD (p : ℝ × ℝ) (hp : p ∈ G) :
      |partialV G (scalarForcing G D.radiusEps ce) p| ≤
        A*D.radiusEps p*|p.1|^(ce^2)*|p.2|^(-ce^2-1) := by
    have hh := hFirst p hp
    change |partialV G (scalarForcing G r₁ ce) p| ≤ A*r₁ p*|p.1|^(ce^2)*|p.2|^(-ce^2-1) at hh
    rwa [partialV_congr hForce hp,hRadius hp] at hh
  have hCentre := r63b4_scalarForcingSecondCentre hΛ he hce hA.le hsD hdD hClose hFirstD
  have hG0 : G ⊆ D0 := (r63b3srcClipped_epsRegion8 hce ha).trans
    (regionK_subset_D0 (rrP_curveCoefficient_pos hΛ))
  refine ⟨D,hDB,hDG,hDBc,hdD,hConeD,?_⟩
  intro p hp F f W
  have hu0 := abs_pos.mpr ((hG0 hp).1.trans_lt (hG0 hp).2).ne
  have hv0 := abs_pos.mpr (hG0 hp).2.ne
  have hEq : (|p.1|/|p.2|)^(ce^2)*|p.1|/|p.2|^2 = W :=
    ribF2_finalWeight (d := ce^2) hu0 hv0
  have hm : 0 ≤ W := by dsimp [W]; positivity
  have hB' : B ≤ A+B := le_add_of_nonneg_left hA.le
  rcases hp.2.2.1.lt_or_eq with hOff | hCentrePoint
  · obtain ⟨hF,hWave⟩ := hThird p hp hOff
    refine ⟨hF.trans (calc
      _ = B*W := by rw [← hEq]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hB' hm),fun _ => hWave.trans ?_⟩
    calc
      _ = B*W/Real.sqrt (D.radiusEps p) := by rw [← hEq]; ring
      _ ≤ _ := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hB' hm) (Real.sqrt_nonneg _)
  · have hp' : p = (p.1,p.1) := Prod.ext rfl hCentrePoint.symm
    have hF := hCentre p.1 (hp' ▸ hp)
    refine ⟨?_,fun h => (h.ne hCentrePoint).elim⟩
    rw [hp']
    have hAB : A/2 ≤ A+B := by linarith only [hA,hB]
    exact hF.trans (by
      have hW : W = |p.1|^(ce^2+1)*|p.1|^(-ce^2-2) := by dsimp [W]; rw [← hCentrePoint]
      rw [hW,mul_assoc]
      exact mul_le_mul_of_nonneg_right hAB (by positivity))

end CriticalCollapse.RrChainA
