module

public import CriticalCollapse.Proofs.RrChainB.FConstructed
public import CriticalCollapse.Proofs.BnChainA.RegionISourceIdentification
public import CriticalCollapse.Proofs.RrChainA.PrescribedRegionIUniqueness

@[expose] public section

namespace CriticalCollapse.EpsChainB

open Set B0 BnChainA DoubleNull Elem GammaCe Gt36 MiscBGB NCData Ri211 RrChainB

/-- Graph node P:region-i-epsilon-proposition#c-in-convergence,
source L.2552–2556. Every classical realization of the prescribed
Region I cone and centre data has the same incoming C2 convergence
estimate. The background operator here uses the enlarged Region I
image. -/
theorem regionI_incomingConvergence_of_prescribedRegion {n : ℕ} {Λ eta : ℝ}
    (hn : 4 ≤ n) (hΛ : Λ < 0) (heta : eta ∈ Ioc (0:ℝ) 1) :
    ∃ U > 0, ∃ e > 0, ∀ uIn ∈ Ico (-U) (0:ℝ), ∃ M > 0,
    ∀ Ω r φ : ℝ × ℝ → ℝ,
      IsDoubleNullSolution 3 Λ (b0D uIn) Ω r φ →
      HasCenterData (b0D uIn) (phiCenterLog (b0c n)) Ω r φ →
    ∀ eps ∈ Ioo (0:ℝ) (min e (eps1 uIn)),
      let c := b0c n
      let a := uEps eps
      let b := vCurveEps c Λ eps a
      let D := regionK (c^2) (curveCoeffEps c Λ 0/4) uIn
      let E := regionIEps uIn a c Λ eps
      ∀ Ωe re φe : ℝ × ℝ → ℝ,
        IsDoubleNullSolution 3 Λ E Ωe re φe →
        HasCenterData E (phiCenterLog (cEps c eps)) Ωe re φe →
        (∀ v ∈ Icc a b, re (a,v) = r (a,v) ∧ φe (a,v) = (1-eps)*φ (a,v)) →
        let B := bondiMap r '' D
        let BE := bondiMap re '' E
        let f := φ ∘ Function.invFunOn (bondiMap r) D
        let fE := φe ∘ Function.invFunOn (bondiMap re) E
        ∀ ρ : ℝ, (uIn,ρ) ∈ BE → (uIn,ρ) ∈ B ∧
          ∀ i : ℕ, i ≤ 2 →
            |((partialV BE)^[i] fE) (uIn,ρ)-((partialV B)^[i] f) (uIn,ρ)| ≤ M*eps := by
  obtain ⟨_,_,U₀,hU₀,e,he,H⟩ := rr63F_constructedSourceContract hn hΛ heta
  let U := min U₀ (bgSourceCutoff hn hΛ)
  refine ⟨U,lt_min hU₀ (bgSourceCutoff_pos hn hΛ),e,he,?_⟩
  intro uIn hu
  have hu₀ : uIn ∈ Ico (-U₀) 0 := ⟨(neg_le_neg (min_le_left _ _)).trans hu.1,hu.2⟩
  have huB : uIn ∈ Ico (-(bgSourceCutoff hn hΛ)) 0 :=
    ⟨(neg_le_neg (min_le_right _ _)).trans hu.1,hu.2⟩
  obtain ⟨M,hM,H⟩ := H uIn hu₀
  refine ⟨M,hM,?_⟩
  intro Ω r φ hSol hCentre eps heps c a b D E
  obtain ⟨S,hD,hE,hΩc,hrc,hφc,hCenterB,hCenterE,_,hBound⟩ :=
    H c (b0c_sq_eq n hn) eps heps
  change S.domain = D at hD
  change S.domainEps = E at hE
  have hK : 0 < curveCoeffEps c Λ 0/4 :=
    div_pos (RrChainA.rrP_curveCoefficient_pos hΛ) (by norm_num)
  have hSub : D ⊆ b0D uIn := by
    intro p hp
    refine ⟨hp.1,hp.2.2.1,hp.2.2.2.trans_lt (neg_lt_zero.mpr ?_)⟩
    exact mul_pos hK (Real.rpow_pos_of_pos (abs_pos.mpr hp.2.1.ne) _)
  have hAgreement := bnasm_regionI_background_agreement hn hΛ huB hSol hCentre
  have hr : EqOn S.radius r D := fun p hp => (hrc (hD ▸ hp)).trans (hAgreement p (hSub hp)).2.1.symm
  have hφ : EqOn S.phi φ D := by
    intro p hp
    have hh := hφc (hD ▸ hp)
    have hScale : c / b0c n = 1 := div_self (b0Par_c_pos n hn).ne'
    have hφref : S.phi p = bgSourceScalar hn hΛ uIn p := by
      simpa only [hScale,one_mul] using hh
    exact hφref.trans (hAgreement p (hSub hp)).2.2.symm
  intro Ωe re φe hSolE hCentreE hTrace B BE f fE ρ hρ
  have hRegional : IsDoubleNullSolution 3 Λ E S.OmegaEpsSq S.radiusEps S.phiEps := hE ▸ S.solutionEps
  have hCone v (hv : v ∈ Icc a b) :
      S.radiusEps (a,v) = re (a,v) ∧ S.phiEps (a,v) = φe (a,v) := by
    have hp : (a,v) ∈ D := hD ▸ S.cone v hv
    exact ⟨((S.radius_data v hv).trans (hr hp)).trans (hTrace v hv).1.symm,
      ((S.scalar_data v hv).trans (congrArg ((1-eps)*·) (hφ hp))).trans (hTrace v hv).2.symm⟩
  have hAxis : (a,a) ∈ E := hE ▸ S.coneEps a ⟨le_rfl,S.hab.le⟩
  have hPos v (hv : v ∈ Icc a b) : 0 < partialV E S.radiusEps (a,v) := by
    rw [← hE,S.dRadius_eq hv]
    exact S.dRadius_pos v hv
  have hRegionalCentre : HasCenterData E (phiCenterLog (cEps c eps)) S.OmegaEpsSq S.radiusEps S.phiEps :=
    hE ▸ hCenterE
  have hSame := RrChainA.r63b4_prescribedRegionI_eq hΛ (uEps_neg heps.1) hAxis.1
    S.hab hSolE hRegional hCentreE hRegionalCentre
      (fun v hv => (hCone v hv).1.symm) (fun v hv => (hCone v hv).2.symm) hPos
  have hMap : EqOn (bondiMap re) (bondiMap S.radiusEps) E :=
    fun p hp => Prod.ext rfl (hSame p hp).2.1
  have hImageE : BE = bondiMap S.radiusEps '' E := hMap.image_eq
  have hProfileE : EqOn fE (S.phiEps ∘ Function.invFunOn (bondiMap S.radiusEps) E) BE := by
    intro q hq
    have hFiber : (fun p => p ∈ E ∧ bondiMap re p = q) =
        (fun p => p ∈ E ∧ bondiMap S.radiusEps p = q) := by
      funext p
      apply propext
      constructor
      · intro hp
        exact ⟨hp.1,(hMap hp.1).symm.trans hp.2⟩
      · intro hp
        exact ⟨hp.1,(hMap hp.1).trans hp.2⟩
    have hi : Function.invFunOn (bondiMap re) E q =
        Function.invFunOn (bondiMap S.radiusEps) E q := by
      classical
      exact congrArg (fun P : (ℝ × ℝ) → Prop =>
        if h : ∃ p, P p then Classical.choose h else Classical.choice inferInstance) hFiber
    have hp : Function.invFunOn (bondiMap re) E q ∈ E :=
      (surjOn_image (bondiMap re) E).mapsTo_invFunOn hq
    change φe (Function.invFunOn (bondiMap re) E q) =
      S.phiEps (Function.invFunOn (bondiMap S.radiusEps) E q)
    rw [← hi]
    exact (hSame _ hp).2.2
  have hSolD : IsDoubleNullSolution 3 Λ D S.OmegaSq S.radius S.phi := hD ▸ S.solution
  have hLower := Prio7.rr63B_backgroundOutgoingLower hK hΛ.le hSolD (hD ▸ hCenterB)
  have hInv := rr63Dc2Cons_backgroundInverseC3 (show 0 ≤ c^2+2 by positivity) hK
    hSolD.2.1 (hSolD.2.2.2.1.of_le (by norm_num))
    (fun q hq => (by norm_num : (0:ℝ) < 1/2).trans_le (hLower q hq))
  obtain ⟨hImage,hProfile⟩ := rr63F_fixedBackgroundProfile hr hφ hInv.1
  simp only [hD,hE] at hBound
  obtain ⟨hMem,hJet⟩ := hBound ρ (hImageE ▸ hρ)
  rw [hImage] at hMem hJet hProfile
  refine ⟨hMem,?_⟩
  have hEq (i : ℕ) :
      EqOn ((partialV B)^[i] (S.phi ∘ Function.invFunOn (bondiMap S.radius) D))
        ((partialV B)^[i] f) B := by
    induction i with
    | zero => exact hProfile
    | succ i ih =>
      rw [Function.iterate_succ_apply',Function.iterate_succ_apply']
      exact fun p hp => partialV_congr ih hp
  have hEqE (i : ℕ) :
      EqOn ((partialV BE)^[i] fE)
        ((partialV BE)^[i] (S.phiEps ∘ Function.invFunOn (bondiMap S.radiusEps) E)) BE := by
    induction i with
    | zero => exact hProfileE
    | succ i ih =>
      rw [Function.iterate_succ_apply',Function.iterate_succ_apply']
      exact fun p hp => partialV_congr ih hp
  intro i hi
  rw [← hEq i hMem,hEqE i hρ,hImageE]
  exact hJet i hi

end CriticalCollapse.EpsChainB
