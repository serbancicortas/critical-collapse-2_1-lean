module

public import CriticalCollapse.Proofs.Prio7.SourceDeltaContract
public import CriticalCollapse.Proofs.Prio7.ClosedIncomingOrder
public import CriticalCollapse.Proofs.Gt36.BondiFields
public import CriticalCollapse.Proofs.RiiOwnerA.ContinuationCenterData

@[expose] public section

namespace CriticalCollapse.Cond

open Set Filter DoubleNull Elem GammaCe Gt36 NCData Ri211 RiEps RrChainA Rrx294
open scoped Topology

set_option autoImplicit false

/-- The source epsilon restriction also rules out the endpoint `uIn = -1`. -/
theorem rrF1RI_beforeEpsilonEnd {uIn eps : ℝ} (hu₁ : -1 ≤ uIn) (hu : uIn < 0)
    (he : 0 < eps) (heIn : eps < eps1 uIn) : uIn < uEps eps := by
  have hu' : -1 < uIn := by
    rcases hu₁.eq_or_lt with h | h
    · rw [← h] at heIn
      have hzero : eps1 (-1) = 0 := by norm_num [eps1]
      exact (he.not_ge (heIn.trans_eq hzero).le).elim
    · exact h
  exact ((bn01_between_iff hu hu' he).2 heIn).1

theorem regionI_subset_closure_interior {uIn a c Λ eps : ℝ}
    (hu : uIn < a) (ha : a < 0) (hΛ : Λ < 0) (hc : cEps c eps ≠ 0)
    (hTop : a < vCurveEps c Λ eps a) :
    regionIEps uIn a c Λ eps ⊆ closure (interior (regionIEps uIn a c Λ eps)) := by
  let F := vCurveEps c Λ eps
  have hF : Continuous F := by
    unfold F vCurveEps
    apply continuous_const.mul (continuous_abs.rpow_const fun _ => Or.inr ?_)
    unfold alphaEps
    positivity
  obtain ⟨v, hav, hv⟩ := exists_between hTop
  have hNear : {u : ℝ | v < F u} ∈ 𝓝 a :=
    (isOpen_lt continuous_const hF).mem_nhds hv
  have hcl : a ∈ closure (Ioo uIn a) := by
    rw [closure_Ioo hu.ne]
    exact ⟨hu.le, le_rfl⟩
  have : NeBot (𝓝[Ioo uIn a] a) := mem_closure_iff_nhdsWithin_neBot.mp hcl
  have hEv : ∀ᶠ u in 𝓝[Ioo uIn a] a, v < F u ∧ u ∈ Ioo uIn a := by
    filter_upwards [mem_nhdsWithin_of_mem_nhds hNear,eventually_mem_nhdsWithin] with u hvu hu'
    exact ⟨hvu,hu'⟩
  obtain ⟨u,hvF,hu'⟩ := hEv.exists
  let O : Set (ℝ × ℝ) := {p | uIn < p.1 ∧ p.1 < a ∧ p.1 < p.2 ∧ p.2 < F p.1}
  have hO : IsOpen O := (isOpen_lt continuous_const continuous_fst).inter
    ((isOpen_lt continuous_fst continuous_const).inter
      ((isOpen_lt continuous_fst continuous_snd).inter
        (isOpen_lt continuous_snd (hF.comp continuous_fst))))
  have hsub : O ⊆ regionIEps uIn a c Λ eps :=
    fun _ hp => ⟨hp.1.le,hp.2.1.le,hp.2.2.1.le,hp.2.2.2.le⟩
  have hInt : (interior (regionIEps uIn a c Λ eps)).Nonempty :=
    ⟨(u,v), hO.subset_interior_iff.mpr hsub ⟨hu'.1,hu'.2,hu'.2.trans hav,hvF⟩⟩
  have hconv := Prio7.r63b4_convexEpsilonRegion (uIn := uIn) ha hΛ hc
  rw [hconv.closure_interior_eq_closure_of_nonempty_interior hInt]
  exact subset_closure

/-- I-7, the commuted gamma-form equation and vanishing cone data on the
wider background. The admissible cutoffs are the numerical RR-P bounds. -/
theorem rrF1RI_commutedOnAdmissibleRange {n : ℕ} {c Λ U e : ℝ}
    (hn : 4 ≤ n) (hΛ : Λ < 0) (hc : c^2 = (2*(n : ℝ)-1)/(2*(n : ℝ)))
    (hU : U ≤ 1) (he16 : e ≤ 1/16) (heP4 : e ≤ 1/(16*(1+|Real.log (|Λ|)/Real.log 4|))) :
    ∀ uIn ∈ Ico (-U) 0, ∀ eps ∈ Ioo (0 : ℝ) (min e (eps1 uIn)),
    let a := uEps eps
    let z := epsilonSeam c Λ eps
    let G := regionIEps uIn a c Λ eps
    ∀ W : NonCollapsingSolutionData a z eps Λ,
      W.domain = regionK (c^2) (curveCoeffEps c Λ 0/4) uIn → W.domainEps = G →
      HasCenterData W.domain (phiCenterLog c) W.OmegaSq W.radius W.phi →
    ∀ Ω r φ : ℝ × ℝ → ℝ,
      HasCenterData G (phiCenterLog (cEps c eps)) Ω r φ →
      EqOn Ω W.OmegaEpsSq G → EqOn r W.radiusEps G → EqOn φ W.phiEps G →
      let V := partialV G
      let ge := bondiGamma G Ω r
      let g := bondiGamma G W.OmegaSq W.radius
      let dr := radiusDifference W.radius r
      let dφ := scalarDifference W.phi φ eps
      let dℓ := logarithmicGammaDifference g ge eps
      (∀ p ∈ G, partialU G (V (V dr)) p =
        (Λ/2)*((V ge p*r p*V r p+ge p*(V r p)^2+ge p*r p*V (V r) p)-
          (V g p*W.radius p*V W.radius p+g p*(V W.radius p)^2+
            g p*W.radius p*V (V W.radius) p))) ∧
      ∀ v ∈ Icc a z,
        dφ (a,v) = 0 ∧ V dφ (a,v) = 0 ∧ dr (a,v) = 0 ∧ V dr (a,v) = 0 ∧ dℓ (a,v) = 0 := by
  intro uIn hu eps he a z G W hdom hDE hdB Ω r φ hdE hΩ hr hφ V ge g dr dφ dℓ
  obtain ⟨hc₀,hc₁⟩ := rrP_sourceParameterBounds hn hc
  have hu1 : -1 ≤ uIn := (neg_le_neg hU).trans hu.1
  have hei := he.2.trans_le (min_le_right _ _)
  have huTop := rrF1RI_beforeEpsilonEnd hu1 hu.2 he.1 hei
  have heCut := (he.2.trans_le (min_le_left _ _)).le
  have he₁ := heCut.trans he16
  have hshift := rrP_parameterShifts hc₀ hc₁ he.1.le he₁
  have hce : cEps c eps ≠ 0 := sq_pos_iff.mp (by linarith only [hshift.2.2.2.1])
  have hclosure := regionI_subset_closure_interior huTop (uEps_neg he.1) hΛ hce W.hab
  have hsub : W.domainEps ⊆ W.domain := by
    rw [hdom,hDE]
    exact rrP_enlargedRegionInclusion hΛ hc₀ hc₁ he.1 he₁ hu1 (heCut.trans heP4)
  have hdW : HasCenterData W.domainEps (phiCenterLog (cEps c eps))
      W.OmegaEpsSq W.radiusEps W.phiEps := by
    rw [hDE]
    exact RiiOwnerA.riiBc_centerData_congr hΩ.symm hr.symm hφ.symm hdE
  have hv := Prio7.rrF1D_originalAdmissibleRange hn hΛ hc hU he16 heP4
    uIn hu eps he W hdom hDE _ _ hdB hdW
  have hs := Model2.isDoubleNullSolution_mono W.solution hsub W.solutionEps.2.1
  have hcomm (p : ℝ × ℝ) (hp : p ∈ G) := Prio7.rrF1D_commutedRadiusGammaOnly hs W.solutionEps
    (fun q hq => (hv q hq).1.ne') (fun q hq => (hv q hq).2.1.ne')
    (hDE.symm ▸ hp) (hDE.symm ▸ hclosure hp)
  have hZero := Prio7.rrF1D_zeroConeData W hsub
  have hR : EqOn (V r) (V W.radiusEps) G := fun _ hp => partialV_congr hr hp
  have hGe : EqOn ge (bondiGamma G W.OmegaEpsSq W.radiusEps) G := by
    intro p hp
    change Ω p / V r p = W.OmegaEpsSq p / V W.radiusEps p
    rw [hΩ hp, hR hp]
  have hDr : EqOn dr (radiusDifference W.radius W.radiusEps) G :=
    fun p hp => congrArg (· - W.radius p) (hr hp)
  have hDφ : EqOn dφ (scalarDifference W.phi W.phiEps eps) G :=
    fun p hp => congrArg (· - (1-eps)*W.phi p) (hφ hp)
  have hDr₂ : EqOn (V (V dr)) (V (V (radiusDifference W.radius W.radiusEps))) G :=
    fun _ hp => partialV_congr (fun _ hq => partialV_congr hDr hq) hp
  refine ⟨?_,?_⟩
  · intro p hp
    dsimp only [V] at hR hDr₂ ⊢
    rw [partialU_congr hDr₂ hp, partialV_congr hGe hp, hGe hp, hr hp, hR hp, partialV_congr hR hp]
    dsimp only [g]
    delta bondiGamma
    simpa only [hDE] using hcomm p hp
  · intro v hv
    have hp : (a,v) ∈ G := hDE ▸ W.coneEps v hv
    change _ ∧ _ ∧ _ ∧ _ ∧ logarithmicGammaDifference g ge eps (a,v) = 0
    dsimp only [V]
    have hLog : logarithmicGammaDifference g ge eps (a,v) =
        logarithmicGammaDifference g (bondiGamma G W.OmegaEpsSq W.radiusEps) eps (a,v) := by
      unfold logarithmicGammaDifference
      rw [hGe hp]
    rw [hDφ hp, partialV_congr hDφ hp, hDr hp, partialV_congr hDr hp, hLog]
    dsimp only [g]
    delta bondiGamma
    simpa only [hDE] using hZero v hv

end CriticalCollapse.Cond
