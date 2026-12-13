module

public import CriticalCollapse.Proofs.RrChainA.ClippedConeFlux
public import CriticalCollapse.Proofs.RrChainA.ClippedEnergyContinuity
public import CriticalCollapse.Proofs.RrChainA.ClippedGamma
public import CriticalCollapse.Proofs.Rrx294.BoundaryJets

@[expose] public section
namespace CriticalCollapse.RrChainA
open Set MeasureTheory GammaCe GarfExact NCData Elem Rrx294 Ri211 Riabc272 Ria279 Rij276

/-- R63B-3, RR-63B-STEPS L161–165: one cone cutoff initializes all
three normalized functionals on the actual prescribed outgoing data.
The compact parameter margin controls the mismatch of the background
time power and the epsilon bootstrap exponent. -/
theorem r63b3_coneStart {n : ℕ} {Λ : ℝ} (hn : 4 ≤ n) (hΛ : Λ < 0) :
    ∃ U > 0, ∃ epsB > 0, epsB ≤ 1/16 ∧ epsB ≤ 1/(200*(n : ℝ)^2) ∧
    ∀ c eps uIn top : ℝ, c^2 = (2*(n : ℝ)-1)/(2*(n : ℝ)) →
      0 < eps → eps ≤ epsB → uIn < 0 → |uIn| ≤ U →
      ∀ D : NonCollapsingSolutionData (uEps eps) top eps Λ,
      D.domain = regionK (c^2) (curveCoeffEps c Λ 0) uIn →
      HasCenterData D.domain (phiCenterLog c) D.OmegaSq D.radius D.phi →
      HasCenterData D.domainEps (phiCenterLog (cEps c eps)) D.OmegaEpsSq D.radiusEps D.phiEps →
      D.domainEps ⊆ D0 →
      ∀ v ∈ Icc (uEps eps) top, (uEps eps,v) ∈ regionIEps uIn (uEps eps) c Λ eps →
        let seam := uEps eps
        let ce := cEps c eps
        let δ := (1-ce^2)*(3+2*ce^2)/2
        let β := (2-ce^2*(ce^2+1))/2
        let p := (seam,v)
        let G := D.domainEps
        let r := D.radiusEps
        let Ω := D.OmegaEpsSq
        let f := fun q => D.phiEps q-phi ce q
        (v-seam)/4 ≤ r p ∧ Ω p ≤ 6*(|seam|/|v|)^(ce^2) ∧
        (clippedEnergy7 G f seam v seam/(v-seam)) /
          (max (radiusAverage G r p) (1/8)*|seam|^δ) ≤ 1/2 ∧
        |Real.log (Ω p/max (partialV G r p) (1/8))-Real.log (gamma ce p)| /
          |seam|^β ≤ 1/2 ∧
        |partialV G r p-1/2|/|seam|^β ≤ 1/2 := by
  obtain ⟨F,hF,UF,hUF,eF,heF,heF16,HF⟩ := r63b3_coneFluxWeight hn hΛ
  obtain ⟨_,_,C,hC,UB,hUB,_,HB⟩ := rr63aU_estimates7 hn hΛ
  have hn4 : (4 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by positivity
  let b := 1/(4*(n : ℝ))
  let A := 4+4*C+8*F
  let UC := (1/A)^(1/b)
  have hb : 0 < b := by dsimp [b]; positivity
  have hA : 0 < A := by dsimp [A]; positivity
  have hUC : 0 < UC := Real.rpow_pos_of_pos (by positivity) _
  let e := min eF (1/(200*(n : ℝ)^2))
  let U := min 1 (min UC (min UF UB))
  refine ⟨U,lt_min one_pos (lt_min hUC (lt_min hUF hUB)),e,lt_min heF (by positivity),
    (min_le_left _ _).trans heF16,min_le_right _ _,?_⟩
  intro c eps uIn top hc heps he huIn hu D hDom hd hDE hD0 v hv hp seam ce δ β p G r Ω f
  have he16 := he.trans ((min_le_left _ _).trans heF16)
  have heN : eps ≤ 1/(200*(n : ℝ)^2) := he.trans (min_le_right _ _)
  have hUV : |uIn| ≤ min UF UB := hu.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hu1 : |uIn| ≤ 1 := hu.trans (min_le_left _ _)
  have hs : seam < 0 := uEps_neg heps
  have hsU : |seam| ≤ |uIn| := by
    rw [abs_of_neg hs,abs_of_neg huIn]
    exact neg_le_neg hp.1
  have hX0 : 0 < |seam| := abs_pos.mpr hs.ne
  have hbSmall : A*|seam|^b ≤ 1 := riaBc_power_cutoff hA hb hX0.le
    (hsU.trans (hu.trans ((min_le_right _ _).trans (min_le_left _ _))))
  obtain ⟨hc0,hc1⟩ := rrP_sourceParameterBounds hn hc
  have hShift := rrP_parameterShifts hc0 hc1 heps.le he16
  have hα0 : 1/(n : ℝ) ≤ 2-c^2*(c^2+1) := by
    have hEq : 1/(n : ℝ) = 2*(1-c^2) := by rw [hc]; field_simp; ring
    rw [hEq]
    nlinarith only [mul_nonneg (sq_nonneg c) (sub_nonneg.mpr hc1.le)]
  have heα : 6*eps ≤ 1/(2*(n : ℝ)) := by
    have hden : (0 : ℝ) < 200*(n : ℝ)^2 := by positivity
    have hε := (le_div_iff₀ hden).mp heN
    apply (le_div_iff₀ (show 0 < 2*(n : ℝ) by positivity)).mpr
    have hh := mul_le_mul_of_nonneg_right hn4 (mul_nonneg heps.le hn0.le)
    nlinarith only [hε,hh,mul_nonneg heps.le hn0.le]
  have hβ : b ≤ β := by
    have h1 : 1/(2*(n : ℝ)) = 2*b := by dsimp [b]; ring
    have h2 : 1/(n : ℝ) = 4*b := by dsimp [b]; ring
    have ha : β = (2-alphaEps c eps)/2 := rfl
    have hsA := hShift.2.2.2.2.2.1
    linarith only [h1,h2,hα0,ha,hsA,hb]
  have hgMargin : b ≤ 2-c^2*(c^2+1)-β := by
    have h1 : 1/(2*(n : ℝ)) = 2*b := by dsimp [b]; ring
    have h2 : 1/(n : ℝ) = 4*b := by dsimp [b]; ring
    have ha : β = (2-alphaEps c eps)/2 := rfl
    linarith only [h1,h2,hα0,ha,heα,hShift.2.2.2.2.2.2.1]
  have hdMargin : b ≤ δ := by
    have hEq : 1-c^2 = 2*b := by dsimp [b]; rw [hc]; field_simp; ring
    have hd0 : 0 ≤ ce^2 := sq_nonneg _
    have hd1 : ce^2 ≤ c^2 := hShift.2.2.2.2.1
    dsimp only [δ]
    nlinarith only [mul_nonneg (show 0 ≤ 1-ce^2 by linarith only [hd1,hc1]) hd0,hEq,hd1,hb]
  have hβSmall : |seam|^β ≤ 1/4 := by
    have h := Real.rpow_le_rpow_of_exponent_ge hX0 (hsU.trans hu1) hβ
    have hA4 : 4 ≤ A := by dsimp [A]; linarith only [hF,hC]
    nlinarith only [mul_le_mul_of_nonneg_right hA4 (Real.rpow_nonneg hX0.le b),h,hbSmall]
  have hCtime : C*|seam|^(2-c^2*(c^2+1)) ≤ (1/4)*|seam|^β := by
    have hpw := Real.rpow_le_rpow_of_exponent_ge hX0 (hsU.trans hu1) hgMargin
    have hg : C*|seam|^(2-c^2*(c^2+1)-β) ≤ 1/4 := by
      have hh := mul_le_mul_of_nonneg_left hpw hC.le
      have hA4 : 4*C ≤ A := by dsimp [A]; linarith only [hF]
      nlinarith only [hh,mul_le_mul_of_nonneg_right hA4 (Real.rpow_nonneg hX0.le b),hbSmall]
    have heq : 2-c^2*(c^2+1) = (2-c^2*(c^2+1)-β)+β := by ring
    rw [heq,Real.rpow_add hX0,← mul_assoc]
    exact mul_le_mul_of_nonneg_right hg (Real.rpow_nonneg hX0.le _)
  have hFtime : 4*F*|seam|^δ ≤ 1/2 := by
    have hpw := Real.rpow_le_rpow_of_exponent_ge hX0 (hsU.trans hu1) hdMargin
    have hA8 : 8*F ≤ A := by dsimp [A]; linarith only [hC]
    nlinarith only [mul_le_mul_of_nonneg_left hpw hF.le,
      mul_le_mul_of_nonneg_right hA8 (Real.rpow_nonneg hX0.le b),hbSmall]
  have hparB : (c^2,curveCoeffEps c Λ 0) ∈ campaignParameters n Λ := by
    simpa only [cEps,sub_zero,one_mul] using
      r63b3srcClipped_epsParameters8 hn hΛ hc le_rfl (by norm_num : (0:ℝ) ≤ 1/16)
  have hsB := LocRi191.gtContU_solution_two D.solution
  rw [hDom] at hsB hd
  have hbackground (t : ℝ) (ht : t ∈ Icc seam top) :=
    (HB c (curveCoeffEps c Λ 0) uIn hparB huIn (hUV.trans (min_le_right _ _))
      D.OmegaSq D.radius D.phi hsB hd).1 (seam,t) (hDom ▸ D.cone t ht)
  have hOut (t : ℝ) (ht : t ∈ Icc seam top) :
      |partialV G r (seam,t)-1/2| ≤ (1/4)*|seam|^β := by
    change |partialV D.domainEps D.radiusEps (seam,t)-1/2| ≤ _
    rw [D.dRadius_eq ht,hDom]
    exact (hbackground t ht).2.2.2.2.2.2.2.1.trans hCtime
  have ht0 : top < 0 := (hD0 (D.coneEps top ⟨D.hab.le,le_rfl⟩)).2
  have hlogBare := (r63b1_boundaryValues D ht0 c v hv).2.2.1
  have hγScale : Real.log (Ω p/partialV G r p)-Real.log (gamma ce p) =
      (1-eps)^2*(Real.log (D.OmegaSq p/partialV D.domain D.radius p)-Real.log (gamma c p)) := by
    have hp0 : p ∈ GarfExact.D0 := hD0 (D.coneEps v hv)
    rw [LocexRi184.garfinkleGamma_eq ((1-eps)*c) hp0,
      LocexRi184.garfinkleGamma_eq c hp0] at hlogBare
    exact hlogBare
  have hScale : (1-eps)^2 ≤ 1 := by
    nlinarith only [heps.le,mul_nonneg heps.le (show 0 ≤ 1-eps by linarith only [he16])]
  have hGamma : |Real.log (Ω p/partialV G r p)-Real.log (gamma ce p)| ≤
      (1/4)*|seam|^β := by
    rw [hγScale,abs_mul,abs_of_nonneg (sq_nonneg _)]
    have hlog := (hbackground v hv).2.2.2.2.2.2.2.2.2.2.2.1
    rw [← hDom] at hlog
    exact (mul_le_mul_of_nonneg_right hScale (abs_nonneg _)).trans
      (by simpa only [one_mul] using hlog.trans hCtime)
  have hseg (t : ℝ) (ht : t ∈ Icc seam v) : (seam,t) ∈ G :=
    D.coneEps t ⟨ht.1,ht.2.trans hv.2⟩
  have hOut' (t : ℝ) (ht : t ∈ Icc seam v) :
      |partialV G r (seam,t)-1/2| ≤ |seam|^β :=
    (hOut t ⟨ht.1,ht.2.trans hv.2⟩).trans (by linarith [Real.rpow_nonneg hX0.le β])
  have hG := r63b3_preliminarySegment (LocRi191.gtContU_solution_two D.solutionEps) hDE
    (hD0 (D.coneEps v hv)) hβSmall hseg
    (hGamma.trans (by linarith [Real.rpow_nonneg hX0.le β])) hOut'
  have hQmax : max (partialV G r p) (1/8) = partialV G r p :=
    max_eq_left (by linarith only [hG.1])
  have hβpos := Real.rpow_pos_of_pos hX0 β
  refine ⟨hG.2.2.1,hG.2.2.2.2.2.2.2.2,?_,?_,?_⟩
  · by_cases heq : seam = v
    · rw [← heq]
      simp [clippedEnergy7]
    have huv := lt_of_le_of_ne hv.1 heq
    have hRpos : 0 < r p := by linarith only [hG.2.2.1,huv]
    have hz := (hDE.1 _ (D.coneEps seam ⟨le_rfl,D.hab.le⟩)).2.mpr rfl
    rw [(r63b3_clippedBootstrap_untruncate (Ω := Ω) (f := f) (δ := δ) (seam := seam)
      D.solutionEps.2.1 (D.solutionEps.2.2.2.1.of_le (by norm_num))
      huv hseg hz hG.2.2.1 hG.1).1]
    apply (div_le_iff₀ (mul_pos hRpos (Real.rpow_pos_of_pos hX0 δ))).2
    have hflux := HF c eps uIn top hc heps (he.trans (min_le_left _ _)) huIn
      (hUV.trans (min_le_left _ _)) D hDom (hDom.symm ▸ hd) hD0 p hp hv.2
    have hv' : seam ≤ v := hv.1
    change (∫ t in min v seam..v, (partialV G f (min v seam,t))^2) ≤
      F*((v-seam)*|seam|^(2*δ)) at hflux
    change clippedEnergy7 G f seam v seam ≤ (1/2)*(r p*|seam|^δ)
    simp only [min_eq_right hv'] at hflux
    simp only [clippedEnergy7,min_eq_right hv',intervalIntegral.integral_same,add_zero]
    have hdist : v-seam ≤ 4*r p := by linarith only [hG.2.2.1]
    have hFbound := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hdist
      (Real.rpow_nonneg hX0.le (2*δ))) hF.le
    have hr := mul_le_mul_of_nonneg_right hFtime (mul_nonneg hRpos.le (Real.rpow_nonneg hX0.le δ))
    rw [show 2*δ = δ+δ by ring,Real.rpow_add hX0] at hflux hFbound
    nlinarith only [hflux,hFbound,hr]
  · rw [hQmax]
    exact (div_le_iff₀ hβpos).2 (hGamma.trans (by linarith only [hβpos]))
  · exact (div_le_iff₀ hβpos).2 ((hOut v hv).trans (by linarith only [hβpos]))

end CriticalCollapse.RrChainA
