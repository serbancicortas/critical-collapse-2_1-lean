module

public import CriticalCollapse.Proofs.RrChainB.CurveLapseFirstWeight
public import CriticalCollapse.Proofs.RrChainB.CurveCutoff
public import CriticalCollapse.Proofs.Prio7.SourceFirstLapseRange
public import CriticalCollapse.Proofs.RrChainA.PrescribedRegionIUniqueness
public import CriticalCollapse.Proofs.RrChainA.ClippedFullSource

public import CriticalCollapse.Proofs.RrChainB.CurveLapseFirstSource
public import CriticalCollapse.Proofs.RrChainB.CurveSecondSource
public import CriticalCollapse.Proofs.RrChainB.CurveThirdSource
public import CriticalCollapse.Proofs.RrChainB.CurveDevelopmentAgreement

@[expose] public section
namespace CriticalCollapse.RrChainB
open Set DoubleNull NCData Elem Rrx294 MiscBGB RrChainA Ri211 RiEps GammaCe Rij276

/-- Graph node RR-64-A (L), RR-64A-CLOSE §2.4. The first three
signed lapse rows and their unsigned anomaly bounds hold on one
prescribed development, with the common cone fixing the anomalies. -/
theorem rr64A_sourceCurveLapseRows {n : ℕ} {L : ℝ} (hn : 4 ≤ n) (hL : L < 0) :
    let d := (2*(n:ℝ)-1)/(2*(n:ℝ))
    let uA := ((2:ℝ)^(33/20:ℝ)*curveCoeffEps (Real.sqrt d) L 0)^(-4/7:ℝ)
    ∃ C₁ > 0, ∃ C₂ > 0, ∃ C₃ > 0, ∃ U > 0, ∃ e > 0,
    ∀ c : ℝ, c^2 = d →
    ∀ uIn ∈ Ico (-(min U uA)) (0:ℝ),
    ∀ eps ∈ Ioo (0:ℝ) (min e (eps1 uIn)),
      let a := uEps eps
      let G := regionIEps uIn a c L eps
      let ce := cEps c eps
      ∃ D : NonCollapsingSolutionData a (epsilonSeam c L eps) eps L,
        D.domain = regionK (c^2) (curveCoeffEps c L 0) uIn ∧ D.domainEps = G ∧
        HasCenterData D.domain (phiCenterLog c) D.OmegaSq D.radius D.phi ∧
        HasCenterData G (phiCenterLog ce) D.OmegaEpsSq D.radiusEps D.phiEps ∧
        (∀ v, (a,v) ∈ G →
          D.radiusEps (a,v) = bgSourceRadius hn hL uIn (a,v) ∧
          D.phiEps (a,v) = (1-eps)*((c/b0c n)*bgSourceScalar hn hL uIn (a,v))) ∧
        let ell := logLapseError D.OmegaEpsSq ce
        let h₁ := fun v => eps*(2-eps)*
          (partialV D.domain (partialV D.domain D.radius) (a,v)/partialV D.domain D.radius (a,v))
        let h₂ := fun v => eps*(2-eps)*
          (partialV D.domain (partialV D.domain (partialV D.domain D.radius)) (a,v)/
            partialV D.domain D.radius (a,v)-
            (partialV D.domain (partialV D.domain D.radius) (a,v)/
              partialV D.domain D.radius (a,v))^2)
        let h₃ := derivWithin h₂ (Icc a (epsilonSeam c L eps))
        ∀ u ∈ Icc uIn a,
          let p := (u,vCurveEps c L eps u)
          let X := |u|
          let Y := |p.2|
          let x := ce^2
          let α := x*(x+1)
          let μ := 5/2-x/2-x^2
          let w := min (D.radiusEps p*X^(x+1/2)*Y^(-x-1/2))
            (X^(3/2+(x+1)/2-α)*Y^(-1/2:ℝ))
          p ∈ G ∧
          |partialV G ell p-(if a < p.2 then h₁ p.2 else 0)| ≤ C₁*w ∧
          |partialV G ell p-(if a < p.2 then h₁ p.2 else 0)| ≤ C₁*Y^(-1:ℝ)*X^μ ∧
          |partialV G ell p| ≤ C₁*w+(if a < p.2 then |h₁ p.2| else 0) ∧
          |partialV G (partialV G ell) p+L/2-(if a < p.2 then h₂ p.2 else 0)| ≤
            C₂*(X/Y)^(x+1) ∧
          |partialV G (partialV G ell) p+L/2| ≤
            C₂*(X/Y)^(x+1)+(if a < p.2 then |h₂ p.2| else 0) ∧
          |partialV G (partialV G (partialV G ell)) p-(if a < p.2 then h₃ p.2 else 0)| ≤
            C₃*(X^(x+1)*Y^(-x-2)) ∧
          |partialV G (partialV G (partialV G ell)) p| ≤
            C₃*(X^(x+1)*Y^(-x-2))+(if a < p.2 then |h₃ p.2| else 0) := by
  intro d uA
  obtain ⟨C₁,hC₁,U₁,hU₁,e₁,he₁,H₁⟩ := rr64A_sourceCurveFirstLapse hn hL
  obtain ⟨C₂,hC₂,U₂,hU₂,e₂,he₂,H₂⟩ := rr64A_sourceCurveSecondRows hn hL
  obtain ⟨C₃,hC₃,U₃,hU₃,e₃,he₃,H₃⟩ := rr64A_sourceCurveThirdRows hn hL
  let U := min U₁ (min U₂ U₃)
  let e := min e₁ (min e₂ e₃)
  refine ⟨C₁,hC₁,C₂,hC₂,C₃,hC₃,U,lt_min hU₁ (lt_min hU₂ hU₃),
    e,lt_min he₁ (lt_min he₂ he₃),?_⟩
  intro c hc uIn hu eps he a G ce
  have hCut {W : ℝ} (hUW : U ≤ W) : uIn ∈ Ico (-(min W uA)) 0 :=
    ⟨(neg_le_neg (min_le_min_right _ hUW)).trans hu.1,hu.2⟩
  have hEps {E : ℝ} (hEE : e ≤ E) : eps ∈ Ioo 0 (min E (eps1 uIn)) :=
    ⟨he.1,he.2.trans_le (min_le_min_right _ hEE)⟩
  obtain ⟨D,hDB,hDG,hDC,hData,hTrace,hOne⟩ :=
    H₁ c hc uIn (hCut (min_le_left _ _)) eps (hEps (min_le_left _ _))
  obtain ⟨D₂,_,hDG₂,_,hData₂,hTrace₂,hTwo⟩ :=
    H₂ c hc uIn (hCut ((min_le_right _ _).trans (min_le_left _ _))) eps
      (hEps ((min_le_right _ _).trans (min_le_left _ _)))
  obtain ⟨D₃,_,hDG₃,_,hData₃,hTrace₃,hThree⟩ :=
    H₃ c hc uIn (hCut ((min_le_right _ _).trans (min_le_right _ _))) eps
      (hEps ((min_le_right _ _).trans (min_le_right _ _)))
  let I := Icc a (epsilonSeam c L eps)
  have ha := uEps_neg he.1
  have hAxis : (a,a) ∈ G := by
    change (uEps eps,a) ∈ regionIEps uIn a c L eps
    rw [← hDG]
    exact D.coneEps a ⟨le_rfl,D.hab.le⟩
  have hIn : uIn ≤ a := hAxis.1
  have hCone v (hv : v ∈ I) : (a,v) ∈ G := ⟨hIn,le_rfl,hv.1,hv.2⟩
  have hAgree₂ := rr64A_prescribedCurveAgreement hL ha hIn hDG₂ hDG
    (hDG₂.symm ▸ hData₂) (hDG.symm ▸ hData)
    (fun v hv => (hTrace₂ v (hCone v hv)).1.trans (hTrace v (hCone v hv)).1.symm)
    (fun v hv => (hTrace₂ v (hCone v hv)).2.trans (hTrace v (hCone v hv)).2.symm)
  have hAgree₃ := rr64A_prescribedCurveAgreement hL ha hIn hDG₃ hDG
    (hDG₃.symm ▸ hData₃) (hDG.symm ▸ hData)
    (fun v hv => (hTrace₃ v (hCone v hv)).1.trans (hTrace v (hCone v hv)).1.symm)
    (fun v hv => (hTrace₃ v (hCone v hv)).2.trans (hTrace v (hCone v hv)).2.symm)
  let anomaly (S : NonCollapsingSolutionData a (epsilonSeam c L eps) eps L) (v : ℝ) :=
    eps*(2-eps)*
      (partialV S.domain (partialV S.domain (partialV S.domain S.radius)) (a,v)/
        partialV S.domain S.radius (a,v)-
        (partialV S.domain (partialV S.domain S.radius) (a,v)/
          partialV S.domain S.radius (a,v))^2)
  have hAnomaly {S : NonCollapsingSolutionData a (epsilonSeam c L eps) eps L}
      (H : ∀ v ∈ I, partialV S.domain S.radius (a,v) = partialV D.domain D.radius (a,v) ∧
        partialV S.domain (partialV S.domain S.radius) (a,v) =
          partialV D.domain (partialV D.domain D.radius) (a,v) ∧
        partialV S.domain (partialV S.domain (partialV S.domain S.radius)) (a,v) =
          partialV D.domain (partialV D.domain (partialV D.domain D.radius)) (a,v)) :
      EqOn (anomaly S) (anomaly D) I := by
    intro v hv
    obtain ⟨h₁,h₂,h₃⟩ := H v hv
    simp only [anomaly,h₁,h₂,h₃]
  have hA₂ := hAnomaly hAgree₂.2.2.2
  have hA₃ := hAnomaly hAgree₃.2.2.2
  have hEll {Ω' : ℝ × ℝ → ℝ} (hO : EqOn Ω' D.OmegaEpsSq G) :
      EqOn (logLapseError Ω' ce) (logLapseError D.OmegaEpsSq ce) G :=
    fun p hp => by simp only [logLapseError,hO hp]
  have hEll₂ := hEll hAgree₂.1
  have hEll₃ := hEll hAgree₃.1
  have hV {f g : ℝ × ℝ → ℝ} (hfg : EqOn f g G) :
      EqOn (partialV G f) (partialV G g) G := fun p hp => partialV_congr hfg hp
  refine ⟨D,hDB,hDG,hDC,hData,hTrace,?_⟩
  intro ell h₁ h₂ h₃ u huC p X Y x α μ w
  obtain ⟨hp,h11,h12,h1u⟩ := hOne u huC
  obtain ⟨_,_,h22,h2u⟩ := hTwo u huC
  obtain ⟨_,_,h33,h3u⟩ := hThree u huC
  have hTop : p.2 ≤ epsilonSeam c L eps := by
    have hAbs : |a| ≤ |u| := by
      rw [abs_of_neg ha,abs_of_neg (huC.2.trans_lt ha)]
      exact neg_le_neg huC.2
    have hExp : 0 ≤ 1+alphaEps c eps/(cEps c eps)^2 := by
      unfold alphaEps
      positivity
    have hPow := Real.rpow_le_rpow (abs_nonneg a) hAbs hExp
    change vCurveEps c L eps u ≤ vCurveEps c L eps a
    unfold vCurveEps
    exact mul_le_mul_of_nonpos_left hPow (mul_nonpos_of_nonpos_of_nonneg
      (neg_nonpos.mpr (Real.rpow_nonneg (by norm_num) _)) (Real.rpow_nonneg (abs_nonneg L) _))
  have hAn₂ : (if a < p.2 then anomaly D₂ p.2 else 0) =
      (if a < p.2 then h₂ p.2 else 0) := by
    split_ifs with h
    · exact hA₂ ⟨h.le,hTop⟩
    · rfl
  have hAn₂a : (if a < p.2 then |anomaly D₂ p.2| else 0) =
      (if a < p.2 then |h₂ p.2| else 0) := by
    split_ifs with h
    · exact congrArg abs (hA₂ ⟨h.le,hTop⟩)
    · rfl
  have hAn₃ : (if a < p.2 then derivWithin (anomaly D₃) I p.2 else 0) =
      (if a < p.2 then h₃ p.2 else 0) := by
    split_ifs with h
    · exact derivWithin_congr hA₃ (hA₃ ⟨h.le,hTop⟩)
    · rfl
  have hAn₃a : (if a < p.2 then |derivWithin (anomaly D₃) I p.2| else 0) =
      (if a < p.2 then |h₃ p.2| else 0) := by
    split_ifs with h
    · exact congrArg abs (derivWithin_congr hA₃ (hA₃ ⟨h.le,hTop⟩))
    · rfl
  have hJet₂ := hV (hV hEll₂) hp
  have hJet₃ := hV (hV (hV hEll₃)) hp
  change |partialV G (partialV G (logLapseError D₂.OmegaEpsSq ce)) p+L/2-
    (if a < p.2 then anomaly D₂ p.2 else 0)| ≤ C₂*(X/Y)^(x+1) at h22
  change |partialV G (partialV G (logLapseError D₂.OmegaEpsSq ce)) p+L/2| ≤
    C₂*(X/Y)^(x+1)+(if a < p.2 then |anomaly D₂ p.2| else 0) at h2u
  change |partialV G (partialV G (partialV G (logLapseError D₃.OmegaEpsSq ce))) p-
    (if a < p.2 then derivWithin (anomaly D₃) I p.2 else 0)| ≤
    C₃*(X^(x+1)*Y^(-x-2)) at h33
  change |partialV G (partialV G (partialV G (logLapseError D₃.OmegaEpsSq ce))) p| ≤
    C₃*(X^(x+1)*Y^(-x-2))+(if a < p.2 then |derivWithin (anomaly D₃) I p.2| else 0) at h3u
  rw [hJet₂,hAn₂] at h22
  rw [hJet₂,hAn₂a] at h2u
  rw [hJet₃,hAn₃] at h33
  rw [hJet₃,hAn₃a] at h3u
  exact ⟨hp,h11,h12,h1u,h22,h2u,h33,h3u⟩

end CriticalCollapse.RrChainB
