module

public import CriticalCollapse.Proofs.RrChainC.StripPrescribedFirstStrip
public import CriticalCollapse.Proofs.RrChainD.OutgoingTraceUniqueness
public import CriticalCollapse.Proofs.Rm267.RootM

@[expose] public section
namespace CriticalCollapse.RrChainC

open Set Geom LocRi191

/-- STRIP2-Z0 (STRIP2-CLOSE §2.10). The short first-strip developments
agree through the incoming ray of strip 2 when their prescribed cone
radius, scalar and center trace agree. Outgoing lapse agreement follows
from Raychaudhuri and the unit center lapse. -/
theorem strip2Z0_incomingAgreement {Λ a t v : ℝ} {center : ℝ → ℝ}
    {Ω r φ Ω' r' φ' : ℝ × ℝ → ℝ}
    (hΛ : Λ < 0) (hat : a < t) (htv : t < v) :
    let D := kM a t v
    IsDoubleNullSolution 3 Λ D Ω r φ →
    HasCenterData D center Ω r φ →
    IsDoubleNullSolution 3 Λ D Ω' r' φ' →
    HasCenterData D center Ω' r' φ' →
    (∀ w ∈ Icc t v, r (t,w) = r' (t,w)) →
    (∀ w ∈ Icc t v, φ (t,w) = φ' (t,w)) →
    (∀ w ∈ Icc t v, 0 < partialV D r' (t,w)) →
    EqOn Ω Ω' D ∧ EqOn r r' D ∧ EqOn φ φ' D := by
  intro D hSol hC hSol' hC' hR hP hRv
  have hMem w (hw : w ∈ Icc t v) : (t,w) ∈ D := ⟨hat.le,le_rfl,hw.1,hw.2⟩
  have hTip := hMem t ⟨le_rfl,htv.le⟩
  have hStart : Ω (t,t) = Ω' (t,t) :=
    (hC.2 (t,t) hTip rfl).2.2.2.2.1.trans (hC'.2 (t,t) hTip rfl).2.2.2.2.1.symm
  have hO := RrChainD.strip2G_outgoingLapse_unique htv hSol hSol'
    hMem hMem hR hP hRv hStart
  let XL := fun w => (r' (t,w),Real.log (Ω' (t,w)),φ' (t,w))
  have hCone w (hw : w ∈ Icc t v) :
      r' (t,w) = (XL w).1 ∧ Ω' (t,w) = Real.exp (XL w).2.1 ∧
        φ' (t,w) = (XL w).2.2 :=
    ⟨rfl,(Real.exp_log (hSol'.2.2.2.2.2.1 _ (hMem w hw))).symm,rfl⟩
  have hCone' w (hw : w ∈ Icc t v) :
      r (t,w) = (XL w).1 ∧ Ω (t,w) = Real.exp (XL w).2.1 ∧
        φ (t,w) = (XL w).2.2 :=
    ⟨(hR w hw).trans (hCone w hw).1,(hO w hw).trans (hCone w hw).2.1,
      (hP w hw).trans (hCone w hw).2.2⟩
  let e := strip2B_firstStripDevelopment hat htv hSol hC hCone'
  let d := strip2B_firstStripDevelopment hat htv hSol' hC' hCone
  obtain ⟨hΩ,hr,hφ⟩ := gtContU_mixed_overlap hΛ e d
  exact ⟨fun p hp => hΩ ⟨hp,hp⟩,fun p hp => hr ⟨hp,hp⟩,fun p hp => hφ ⟨hp,hp⟩⟩

end CriticalCollapse.RrChainC
