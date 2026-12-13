module

public import CriticalCollapse.Proofs.RrChainA.FirstRadiusFullSource
public import CriticalCollapse.Proofs.RrChainA.ScalarForcingDerivative
public import CriticalCollapse.Proofs.RrChainA.ClippedScalarCentreJets

@[expose] public section
namespace CriticalCollapse.RrChainA
open Set DoubleNull GarfExact NCData Elem Ri211 MiscBGB Rij276 Ria279 Rrx294 RiEps GammaCe

/-- The K5a forcing estimate on the prescribed epsilon
development. The K3 radial row is transferred by prescribed-data uniqueness. -/
theorem r63b4_scalarForcingV_source {n : ℕ} {Λ : ℝ} (hn : 4 ≤ n) (hΛ : Λ < 0) :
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
      ContDiffOn ℝ 1 (scalarForcing G r ce) G ∧
      (let f := fun q => φ q-phi ce q
       EqOn (fun q => 2*r q*partialU G (partialV G f) q)
        (fun q => scalarForcing G r ce q-partialU G r q*partialV G f q-
          partialV G r q*partialU G f q) G) ∧
      ∀ p ∈ G,
        |partialV G (scalarForcing G r ce) p| ≤
          B*r p*|p.1|^(ce^2)*|p.2|^(-ce^2-1) := by
  obtain ⟨C,hC,U0,hU0,e0,he0,hecap,H⟩ := r63b3_source hn hΛ
  obtain ⟨J,hJ,UR,hUR,eR,heR,_,HR⟩ := r63b4_firstRadius_source hn hΛ
  obtain ⟨UG,hUG,HG⟩ := epsilonRegion_uniform_order hn hΛ
  obtain ⟨UZ,hUZ,eZ,heZ,_,HZ⟩ := r63b4_clippedScalarCentreJets hn hΛ
  let B := 8*(64*C)+(|Λ|/2)*(64*C)+J
  have hB : 0 < B := by dsimp [B]; positivity
  refine ⟨B,hB,min U0 (min UR (min UG UZ)),lt_min hU0 (lt_min hUR (lt_min hUG.1 hUZ)),
    min e0 (min eR eZ),lt_min he0 (lt_min heR heZ),(min_le_left _ _).trans hecap,?_⟩
  intro c hc uIn hu hU eps heps he hIn a G ce
  have he0' := he.trans_le (min_le_left e0 (min eR eZ))
  obtain ⟨Ω,r,φ,hs,hd,hcone,HE⟩ := H c hc uIn hu (hU.trans (min_le_left _ _)) eps heps he0' hIn
  have hUR' := (hU.trans (min_le_right _ _)).trans (min_le_left UR (min UG UZ))
  have hGeomCut := (hU.trans (min_le_right _ _)).trans (min_le_right UR (min UG UZ))
  have hUG' := hGeomCut.trans (min_le_left UG UZ)
  obtain ⟨D,_,hDG,_,hdD,hconeD,hRadRows⟩ :=
    HR c hc uIn hu hUR' eps heps ((he.trans_le (min_le_right e0 _)).trans_le (min_le_left eR eZ)) hIn
  change D.domainEps = G at hDG
  have hsD : IsDoubleNullSolution 3 Λ G D.OmegaEpsSq D.radiusEps D.phiEps := by
    rw [← hDG]
    exact D.solutionEps
  have hnR : (4 : ℝ) ≤ n := by exact_mod_cast hn
  have he16 : eps ≤ 1/16 := by
    have hden : (0:ℝ) < 200*(n:ℝ)^2 := by positivity
    exact (he0'.le.trans hecap).trans
      ((div_le_iff₀ hden).2 (by nlinarith only [hnR,sq_nonneg ((n:ℝ)-4)]))
  obtain ⟨hc0,hc1⟩ := rrP_sourceParameterBounds hn hc
  have hShift := rrP_parameterShifts hc0 hc1 heps.le he16
  have hce : ce ≠ 0 := sq_pos_iff.mp (by linarith only [hShift.2.2.2.1])
  have hd0 := hShift.2.2.2.1.le
  have hd1 : ce^2 ≤ 1 := hShift.2.2.2.2.1.trans hc1.le
  have hseam := uEps_neg heps
  have hG0 : G ⊆ D0 := fun p hp =>
    ⟨hp.2.2.1,hp.2.2.2.trans_lt (vCurveEps_neg c Λ eps p.1 hΛ hce (hp.2.1.trans_lt hseam))⟩
  have hUbox : uIn ∈ Ico (-UG) 0 := ⟨by rw [abs_of_neg hu] at hUG'; linarith only [hUG'],hu⟩
  have hu1 : -1 < uIn := by linarith only [hUbox.1,hUG.2]
  have heStrict : eps < 1/16 := he0'.trans_le (hecap.trans
    ((div_le_iff₀ (by positivity : (0:ℝ) < 200*(n:ℝ)^2)).2
      (by nlinarith only [hnR,sq_nonneg ((n:ℝ)-4)])))
  have hGeom := HG c hc uIn hUbox eps
    ⟨heps,lt_min heStrict ((bn01_between_iff hu hu1 heps).1 ⟨hIn,hseam⟩)⟩
  have hTop := hGeom.2.1 a ⟨hIn.le,le_rfl⟩
  have hEdge (v : ℝ) (hv : v ∈ Icc a (vCurveEps c Λ eps a)) : (a,v) ∈ G :=
    ⟨hIn.le,le_rfl,hv.1,hv.2⟩
  have hEq := r63b4_prescribedRegionI_eq hΛ hseam hIn.le hTop hsD hs hdD hd
    (fun v hv => (hconeD v (hEdge v hv)).1.trans (hcone v (hEdge v hv)).1.symm)
    (fun v hv => (hconeD v (hEdge v hv)).2.trans (hcone v (hEdge v hv)).2.symm)
    (fun v hv => (by norm_num : (0:ℝ) < 1/4).trans_le ((HE _ (hEdge v hv)).2.2.2.1))
  have hEr : EqOn r D.radiusEps G := fun p hp => (hEq p hp).2.1.symm
  let f := fun q => φ q-phi ce q
  have hJets := HZ c hc uIn hu (hGeomCut.trans (min_le_right UG UZ)) eps heps
    ((he.trans_le (min_le_right e0 _)).trans_le (min_le_right eR eZ)) hIn Ω r φ hs hd
  have hf3 : ContDiffOn ℝ 3 f G := hs.2.2.2.2.1.sub (((garfExact_smooth ce).2.of_le
    (by norm_num) : ContDiffOn ℝ 3 (phi ce) D0).mono hG0)
  have hWave : EqOn (scalarForcing G r ce)
      (fun q => 2*r q*partialU G (partialV G f) q+
        partialU G r q*partialV G f q+partialV G r q*partialU G f q) G := by
    intro q hq
    by_cases hlt : q.1 < q.2
    · exact (rr63aC1_differenceWave (LocRi191.gtContU_solution_two hs) hG0 hq hlt).symm
    have hdg := le_antisymm (hG0 hq).1 (le_of_not_gt hlt)
    have eq : q = (q.1,q.1) := Prod.ext rfl hdg.symm
    have hj := hJets q.1 (eq ▸ hq)
    have hr0 := (hd.1 q hq).2.mpr hdg
    have hdz : q.2-q.1 = 0 := sub_eq_zero.mpr hdg.symm
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,hv,_,hu,_⟩ := HE q hq
    have hv' : partialV G r q-1/2 = 0 := by
      apply abs_nonpos_iff.mp
      simpa [hdz] using hv
    have hu' : partialU G r q+1/2 = 0 := by
      apply abs_nonpos_iff.mp
      simpa [hdz] using hu
    have huj : partialU G f q = 0 := by rw [eq]; exact hj.1
    have hvj : partialV G f q = 0 := by rw [eq]; exact hj.2.1
    change scalarForcing G r ce q = _
    have ev : partialV G r q = 1/2 := sub_eq_zero.mp hv'
    have eu : partialU G r q = -(1/2) := by linarith only [hu']
    simp [scalarForcing,hr0,radius,hdz,ev,eu,huj,hvj]
  have hD := hs.2.1
  have hr1 : ContDiffOn ℝ 1 r G := hs.2.2.2.1.of_le (by norm_num)
  have hr3 : ContDiffOn ℝ 3 r G := hs.2.2.2.1.of_le (by norm_num)
  have hru1 := (contDiffOn_partialU (n := 2) hr3 hD).of_le
    (show (1 : WithTop ℕ∞) ≤ 2 by norm_num)
  have hrv1 := (contDiffOn_partialV (n := 2) hr3 hD).of_le
    (show (1 : WithTop ℕ∞) ≤ 2 by norm_num)
  have hfu1 := (contDiffOn_partialU (n := 2) hf3 hD).of_le
    (show (1 : WithTop ℕ∞) ≤ 2 by norm_num)
  have hfv1 := (contDiffOn_partialV (n := 2) hf3 hD).of_le
    (show (1 : WithTop ℕ∞) ≤ 2 by norm_num)
  have hfuv1 := contDiffOn_partialU (n := 1) (contDiffOn_partialV (n := 2) hf3 hD) hD
  have h2r : ContDiffOn ℝ 1 (fun q => 2*r q) G := contDiffOn_const.mul hr1
  have hreg : ContDiffOn ℝ 1 (scalarForcing G r ce) G :=
    (((h2r.mul hfuv1).add (hru1.mul hfv1)).add (hrv1.mul hfu1)).congr (fun q hq => hWave hq)
  have hEquation : EqOn (fun q => 2*r q*partialU G (partialV G f) q)
      (fun q => scalarForcing G r ce q-partialU G r q*partialV G f q-
        partialV G r q*partialU G f q) G := by
    intro q hq
    have eq := hWave hq
    dsimp only at eq ⊢
    linarith only [eq]
  refine ⟨Ω,r,φ,hs,hd,hcone,hreg,hEquation,?_⟩
  intro p hp
  by_cases hdg : p.1 = p.2
  · have eq : p = (p.1,p.1) := Prod.ext rfl hdg.symm
    have hj := hJets p.1 (eq ▸ hp)
    have hr0 := (hd.1 p hp).2.mpr hdg
    have ha : partialU G f p = 0 := by rw [eq]; exact hj.1
    have hb : partialV G f p = 0 := by rw [eq]; exact hj.2.1
    have hcmt := c2phiMain_commutedWave hD hr3 hf3 hEquation hp (hGeom.2.2 hp)
      (hreg.differentiableOn one_ne_zero p hp)
    have huv : partialU G (partialV G f) p = 0 := by
      rw [partialU_partialV_comm (hf3.of_le (by norm_num)) hD hp (hGeom.2.2 hp),eq]
      exact hj.2.2.1
    have hvv : partialV G (partialV G f) p = 0 := by rw [eq]; exact hj.2.2.2
    rw [hr0,ha,hb,huv,hvv] at hcmt
    have hF0 : partialV G (scalarForcing G r ce) p = 0 := by linarith only [hcmt]
    simp [hF0,hr0]
  have hlt := lt_of_le_of_ne (hG0 hp).1 hdg
  have hp0 := hG0 hp
  let X := |p.1|/|p.2|
  let gap := p.2-p.1
  have hg : 0 ≤ gap := sub_nonneg.mpr hp0.1
  have hX : 0 ≤ X^(ce^2) := Real.rpow_nonneg (div_nonneg (abs_nonneg _) (abs_nonneg _)) _
  obtain ⟨_,_,_,_,_,hRlo,hRhi,_,_,_,_,_,_,hV,_,hU,hErr,_,_,_,hΩ,_⟩ := HE p hp
  have hR : 0 ≤ r p := (hd.1 p hp).1
  have hg₄ : gap ≤ 4*r p := by dsimp [gap]; linarith only [hRlo]
  have hg₂ : gap^2 ≤ (4*r p)^2 := (sq_le_sq₀ hg (by positivity)).2 hg₄
  have hg₃ : gap^3 ≤ (4*r p)^3 := pow_le_pow_left₀ hg hg₄ 3
  have hV' : |partialV G r p-1/2| ≤ (64*C)*(r p)^2*X^(ce^2) := by
    have h := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hg₂ hX) hC.le
    have h' := mul_nonneg (show 0 ≤ 48*C*(r p)^2 by positivity) hX
    change _ ≤ C*(gap^2*X^(ce^2)) at hV
    nlinarith only [hV,h,h']
  have hU' : |partialU G r p+1/2| ≤ (64*C)*min ((r p)^2*X^(ce^2)) (r p*|p.1|) := by
    have hw₁ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hg₂ hX) hC.le
    have hw₂ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hg₄ (abs_nonneg p.1)) hC.le
    change _ ≤ C*min (gap^2*X^(ce^2)) (gap*|p.1|) at hU
    rw [mul_min_of_nonneg _ _ (by positivity)]
    refine le_min (hU.trans ((mul_le_mul_of_nonneg_left (min_le_left _ _) hC.le).trans ?_))
      (hU.trans ((mul_le_mul_of_nonneg_left (min_le_right _ _) hC.le).trans ?_))
    · nlinarith only [hw₁,mul_nonneg (show 0 ≤ 48*C*(r p)^2 by positivity) hX]
    · nlinarith only [hw₂,mul_nonneg (show 0 ≤ 60*C*r p by positivity) (abs_nonneg p.1)]
  have hErr' : |r p-radius p| ≤ (64*C)*
      min ((r p)^3*X^(ce^2)) ((r p)^2*|p.1|) := by
    have hw₁ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hg₃ hX) hC.le
    have hw₂ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hg₂ (abs_nonneg p.1)) hC.le
    change |r p-radius p| ≤ C*min (gap^3*X^(ce^2)) (gap^2*|p.1|) at hErr
    rw [mul_min_of_nonneg _ _ (by positivity)]
    refine le_min (hErr.trans ((mul_le_mul_of_nonneg_left (min_le_left _ _) hC.le).trans ?_))
      (hErr.trans ((mul_le_mul_of_nonneg_left (min_le_right _ _) hC.le).trans ?_))
    · nlinarith only [hw₁]
    · nlinarith only [hw₂,mul_nonneg (show 0 ≤ 48*C*(r p)^2 by positivity) (abs_nonneg p.1)]
  have hrU : r p ≤ |p.1| := by
    rw [abs_of_neg (hp0.1.trans_lt hp0.2)]
    linarith only [hRhi,hp0.1,hp0.2]
  have hRG : 2*r p/3 ≤ radius p := by dsimp [radius]; linarith only [hRhi]
  have hRp : 0 < r p := by linarith only [hRlo,hlt]
  have hΩ' : Ω p ≤ (64*C)*X^(ce^2) := by
    apply hΩ.trans
    exact mul_le_mul_of_nonneg_right (by linarith only [hC]) hX
  have hRv : |partialV G (partialV G r) p| ≤ J*r p*X^(ce^2+1) := by
    rw [partialV_congr (fun q hq => partialV_congr hEr hq) hp,hEr hp]
    exact (hRadRows p hp).2.2.1
  exact r63b4_scalarForcingV_offCentre (LocRi191.gtContU_solution_two hs) hG0 hd0 hd1
    (by positivity) hJ.le hp (hGeom.2.2 hp) hlt hRp hrU hRG hV' hU' hErr' hΩ' hRv

end CriticalCollapse.RrChainA
