module

public import CriticalCollapse.Proofs.EpsChainB.FirstStripMatchingBackground

@[expose] public section

namespace CriticalCollapse.EpsChainB

open Set B0 CentreExt Elem GammaCe Gcc258 Geom NCData Ri211 Rrx294 RrChainA

/-- RR-64-A and RIIE1-E. The background carrier of the matching data lies
in the standing physical background triangle. Their three fields agree
on that carrier, and the perturbed carrier agrees with the prescribed
Region I fields all the way to the matching curve. -/
theorem firstStrip_matchingFieldsAgreement {n : ℕ} {Λ uIn eps : ℝ}
    (hΛ : Λ < 0) (hE : 0 < eps) (hNeg : epsilonSeam (b0c n) Λ eps < 0)
    {Ω r φ Ωe re φe : ℝ × ℝ → ℝ}
    (hBg : IsDoubleNullSolution 3 Λ (b0D uIn) Ω r φ)
    (hBgCentre : HasCenterData (b0D uIn) (phiCenterLog (b0c n)) Ω r φ)
    (D : NonCollapsingSolutionData (uEps eps) (epsilonSeam (b0c n) Λ eps) eps Λ)
    (hD : D.domain = regionK ((b0c n)^2) (curveCoeffEps (b0c n) Λ 0/4) uIn)
    (hDC : HasCenterData D.domain (phiCenterLog (b0c n)) D.OmegaSq D.radius D.phi)
    (hDE : D.domainEps = regionIEps uIn (uEps eps) (b0c n) Λ eps)
    (hDEC : HasCenterData D.domainEps (phiCenterLog (cEps (b0c n) eps))
      D.OmegaEpsSq D.radiusEps D.phiEps)
    (hSol : IsDoubleNullSolution 3 Λ D.domainEps Ωe re φe)
    (hCentre : HasCenterData D.domainEps (phiCenterLog (cEps (b0c n) eps)) Ωe re φe)
    (hTrace : ∀ v ∈ Icc (uEps eps) (epsilonSeam (b0c n) Λ eps),
      re (uEps eps,v) = r (uEps eps,v) ∧
        φe (uEps eps,v) = (1-eps)*φ (uEps eps,v)) :
    D.domain ⊆ b0D uIn ∧
    EqOn D.OmegaSq Ω D.domain ∧ EqOn D.radius r D.domain ∧
    EqOn D.phi φ D.domain ∧
    EqOn D.OmegaEpsSq Ωe D.domainEps ∧ EqOn D.radiusEps re D.domainEps ∧
    EqOn D.phiEps φe D.domainEps := by
  have hK : 0 < curveCoeffEps (b0c n) Λ 0/4 :=
    div_pos (rrP_curveCoefficient_pos hΛ) (by norm_num)
  have hSub : D.domain ⊆ b0D uIn := by
    intro p hp
    rw [hD] at hp
    have htop : p.2 ≤ -(curveCoeffEps (b0c n) Λ 0/4*|p.1|^((b0c n)^2+2)) := hp.2.2.2
    exact ⟨hp.1,hp.2.2.1,htop.trans_lt (neg_lt_zero.mpr
      (mul_pos hK (Real.rpow_pos_of_pos (abs_pos.mpr hp.2.1.ne) _)))⟩
  have posRadius {S : Set (ℝ × ℝ)} {O R P : ℝ × ℝ → ℝ}
      (h : HasCenterData S (phiCenterLog (b0c n)) O R P)
      (p : ℝ × ℝ) (hp : p ∈ S) (hlt : p.1 < p.2) : 0 < R p :=
    lt_of_le_of_ne (h.1 p hp).1 (fun hzero => hlt.ne ((h.1 p hp).2.mp hzero.symm))
  have centre {S : Set (ℝ × ℝ)} {O R P : ℝ × ℝ → ℝ}
      (h : HasCenterData S (phiCenterLog (b0c n)) O R P)
      (t : ℝ) (ht : (t,t) ∈ S) :
      R (t,t) = 0 ∧ partialV S R (t,t) = 1/2 ∧ O (t,t) = 1 ∧
        P (t,t) = phiCenterLog (b0c n) t := by
    have hj := h.2 (t,t) ht rfl
    exact ⟨(h.1 (t,t) ht).2.mpr rfl,hj.1,hj.2.2.2.2.1,hj.2.1⟩
  have hBgEq (p : ℝ × ℝ) (hp : p ∈ D.domain) :
      D.OmegaSq p = Ω p ∧ D.radius p = r p ∧ D.phi p = φ p := by
    have hTri : centreTriangle p.1 p.2 ⊆ D.domain := by
      rw [hD]
      exact riaEs_region_triangle (sq_nonneg _) hK (hD ▸ hp)
    have hTriBg : centreTriangle p.1 p.2 ⊆ b0D uIn := hTri.trans hSub
    exact gtContC_compareAt hΛ D.solution hBg (hSub hp).2.1 hTri hTriBg
      (posRadius hDC) (posRadius hBgCentre)
      (fun t ht => centre hDC t (hTri ⟨ht.1,le_rfl,ht.2⟩))
      (fun t ht => centre hBgCentre t (hTriBg ⟨ht.1,le_rfl,ht.2⟩))
  have hIn : uIn ≤ uEps eps := by
    have hp := D.coneEps (uEps eps) ⟨le_rfl,D.hab.le⟩
    rw [hDE] at hp
    exact hp.1
  have hTraceD := firstStrip_matchingBackgroundTrace hΛ hNeg D hD hDC hBg hBgCentre
  have hSolD := D.solutionEps
  have hCentreD := hDEC
  rw [hDE] at hSol hCentre hSolD hCentreD
  have hEpsEq := r63b4_prescribedRegionI_eq hΛ (uEps_neg hE) hIn D.hab
    hSol hSolD hCentre hCentreD
    (fun v hv => (hTrace v hv).1.trans (hTraceD v hv).1.symm)
    (fun v hv => (hTrace v hv).2.trans (hTraceD v hv).2.1.symm)
    (fun v hv => by
      rw [← hDE,D.dRadius_eq hv]
      exact D.dRadius_pos v hv)
  refine ⟨hSub,fun p hp => (hBgEq p hp).1,fun p hp => (hBgEq p hp).2.1,
    fun p hp => (hBgEq p hp).2.2,?_⟩
  rw [hDE]
  exact ⟨fun p hp => (hEpsEq p hp).1.symm,fun p hp => (hEpsEq p hp).2.1.symm,
    fun p hp => (hEpsEq p hp).2.2.symm⟩

end CriticalCollapse.EpsChainB
