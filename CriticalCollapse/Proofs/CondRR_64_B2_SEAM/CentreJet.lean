module

public import CriticalCollapse.Proofs.Skel.RR_64_B2_SEAM
public import CriticalCollapse.Proofs.P66ExtA.SourceSlices
public import CriticalCollapse.Proofs.Ria279.C3RadiusIdentity
public import CriticalCollapse.Proofs.Ode3.BNC0902CenterJets

@[expose] public section

namespace CriticalCollapse.Cond

open Set Filter DoubleNull Elem GammaCe NCData Ri211 Rrx294
open scoped Topology

set_option autoImplicit false

/-- The outgoing background radius jet can be read on the perturbed cone:
the two radii agree there, and the prescribed perturbed centre forces
the third radius derivative to be `|Λ|/4`. -/
theorem rr64b2Seam_thirdRadiusFromPerturbedCentre {c Λ eps uIn : ℝ}
    (hΛ : Λ < 0) (he : 0 < eps)
    (source : NonCollapsingSolutionData (uEps eps) (epsilonSeam c Λ eps) eps Λ) :
    let t := uEps eps
    let G := regionIEps uIn t c Λ eps
    ∀ {Ω r φ : ℝ × ℝ → ℝ},
      source.domainEps = G → HasCenterData G (phiCenterLog (cEps c eps)) Ω r φ →
      EqOn Ω source.OmegaEpsSq G → EqOn r source.radiusEps G → EqOn φ source.phiEps G →
      ((partialV source.domain)^[3] source.radius) (t,t) = |Λ|/4 := by
  intro t G Ω r φ hG hC hΩ hr hφ
  let X := epsilonSeam c Λ eps
  let I := Icc t X
  have hI : UniqueDiffOn ℝ I := uniqueDiffOn_Icc source.hab
  have htI : t ∈ I := ⟨le_rfl, source.hab.le⟩
  have ht : (t,t) ∈ G := hG ▸ source.coneEps t htI
  have hS : IsDoubleNullSolution 3 Λ G source.OmegaEpsSq source.radiusEps source.phiEps := by
    rw [← hG]
    exact source.solutionEps
  have hIn : uIn < t := by
    have hu : uIn ≤ t := ht.1
    by_contra! h
    have hut : uIn = t := hu.antisymm h
    have hconst : EqOn Prod.fst (fun _ : ℝ × ℝ => t) G :=
      fun p hp => hp.2.1.antisymm (hut ▸ hp.1)
    let L := ContinuousLinearMap.fst ℝ ℝ ℝ
    have hF : HasFDerivWithinAt Prod.fst L G (t,t) := L.hasFDerivAt.hasFDerivWithinAt
    have hZ : HasFDerivWithinAt Prod.fst (0 : (ℝ × ℝ) →L[ℝ] ℝ) G (t,t) :=
      (hasFDerivWithinAt_const t (t,t) G).congr hconst rfl
    have hEq := (hF.fderivWithin (hS.2.1 _ ht)).symm.trans
      (hZ.fderivWithin (hS.2.1 _ ht))
    have hOne := DFunLike.congr_fun hEq (1,0)
    norm_num [L] at hOne
  have htneg : t < 0 := uEps_neg he
  have hCurve : ContinuousAt (vCurveEps c Λ eps) t := by
    unfold vCurveEps
    exact continuousAt_const.mul (continuous_abs.continuousAt.rpow continuousAt_const
      (Or.inl (abs_pos.mpr htneg.ne).ne'))
  have huNear : ∀ᶠ s in 𝓝 t, uIn < s := Ioi_mem_nhds hIn
  have hNear : {s : ℝ | uIn < s ∧ s < vCurveEps c Λ eps s} ∈ 𝓝 t :=
    huNear.and (continuousAt_id.eventually_lt hCurve source.hab)
  have hDiag : UniqueDiffWithinAt ℝ {s : ℝ | (s,s) ∈ G} t :=
    ((uniqueDiffWithinAt_Iic t).inter hNear).mono fun s hs =>
      ⟨hs.2.1.le, hs.1, le_rfl, hs.2.2.le⟩
  let Ωe := source.OmegaEpsSq
  let re := source.radiusEps
  let φe := source.phiEps
  let L := fun p => Real.log (Ωe p)
  have hLog : ContDiffOn ℝ 2 L G := (hS.2.2.1.of_le (by norm_num)).log
    (fun p hp => (hS.2.2.2.2.2.1 p hp).ne')
  have hZero (s : ℝ) (hs : (s,s) ∈ G) : partialV G L (s,s) = 0 := by
    have hData := hC.2 (s,s) hs rfl
    have hVal : Ωe (s,s) = 1 := (hΩ hs).symm.trans hData.2.2.2.2.1
    have hDer : partialV G Ωe (s,s) = 0 :=
      (partialV_congr hΩ hs).symm.trans hData.2.2.2.2.2.2
    change partialV G (fun p => Real.log (Ωe p)) (s,s) = 0
    rw [GT03.partialV_log (hS.2.1 _ hs) (hS.2.2.1.differentiableOn (by norm_num) _ hs)
      (hS.2.2.2.2.2.1 _ hs).ne']
    change (Ωe (s,s))⁻¹ * partialV G Ωe (s,s) = 0
    rw [hVal, hDer]
    norm_num
  have hTan := Ode3.partialU_add_partialV_eq_zero_of_const_on_diagonal (c := 0)
    (differentiableWithinAt_partialV hLog hS.2.1 ht) hZero hDiag (hS.2.1 _ ht) ht
  have hData := hC.2 (t,t) ht rfl
  have hVal : Ωe (t,t) = 1 := (hΩ ht).symm.trans hData.2.2.2.2.1
  have hr0 : re (t,t) = 0 := (hr ht).symm.trans ((hC.1 (t,t) ht).2.mpr rfl)
  have hr1 : partialV G re (t,t) = 1/2 :=
    (partialV_congr hr ht).symm.trans hData.1
  have hφUV : partialU G φe (t,t) = partialV G φe (t,t) :=
    (partialU_congr hφ ht).symm.trans
      (hData.2.2.1.trans (hData.2.2.2.1.symm.trans (partialV_congr hφ ht)))
  have hWave := (hS.2.2.2.2.2.2 (t,t) ht).2.2.1
  have hLog₂ : partialV G (partialV G L) (t,t) =
      |Λ|/2+partialU G φe (t,t)*partialV G φe (t,t) := by
    change _ = _ at hWave
    rw [show source.OmegaEpsSq (t,t) = 1 from hVal] at hWave
    rw [abs_of_neg hΛ]
    dsimp only [L, φe, Ωe] at hTan ⊢
    linarith only [hTan, hWave]
  have hRay := Ria279.ribC3r_rayDerivative (LocRi191.gtContU_solution_two hS) ht
  change partialV G (partialV G (partialV G re)) (t,t) = _ at hRay
  change _ = -partialV G re (t,t)*(partialV G φe (t,t))^2 -
      2*re (t,t)*partialV G φe (t,t)*partialV G (partialV G φe) (t,t) +
      partialV G (partialV G re) (t,t)*partialV G L (t,t) +
      partialV G re (t,t)*partialV G (partialV G L) (t,t) at hRay
  rw [hr0, hr1, hZero t ht, hLog₂, hφUV] at hRay
  have hThird : ((partialV G)^[3] re) (t,t) = |Λ|/4 := by
    change partialV G (partialV G (partialV G re)) (t,t) = _
    linarith only [hRay]
  have pullBackground := P66ExtA.sourceSlice_partialV_jets source.solution.2.1 hI source.cone
    (source.solution.2.2.2.1.of_le (by norm_num) : ContDiffOn ℝ 3 source.radius source.domain)
    3 le_rfl t htI
  have coneEps : MapsTo (fun v => (t,v)) I G := fun v hv => hG ▸ source.coneEps v hv
  have pullEps := P66ExtA.sourceSlice_partialV_jets hS.2.1 hI coneEps
    (hS.2.2.2.1.of_le (by norm_num) : ContDiffOn ℝ 3 re G) 3 le_rfl t htI
  exact pullBackground.symm.trans
    ((iteratedDerivWithin_congr (fun v hv => (source.radius_data v hv).symm) htI).trans
      (pullEps.trans hThird))

end CriticalCollapse.Cond
