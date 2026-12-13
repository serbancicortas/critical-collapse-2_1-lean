module

public import CriticalCollapse.Proofs.BnChainB.FixedCommonCentre
public import CriticalCollapse.Proofs.BnChainC.CompactCornerCone
public import CriticalCollapse.Proofs.BnChainB.PrescribedBackwardAtD6

@[expose] public section
set_option autoImplicit false

namespace CriticalCollapse.BnChainC
open Set Function B0 BnChainA BnChainB DoubleNull Geom

/-- Graph node BNC09-Rp-ID. On the closed
outgoing cone the two successive chart changes carry the same physical
values as the one inverse chart change. -/
theorem bnc09_prescribed_rechart_trace {n : ℕ} (hn : 1 ≤ n)
    {uIn t Vcut V0 s vStar : ℝ}
    (hut : uIn < t) (hs : s < 0) (hst : t ≤ s) (hv : vStar < 0) (hvt : t ≤ vStar)
    (hcut : 0 ≤ Vcut) (hcut₀ : Vcut ≤ V0)
    {Γ : ℝ → ℝ} {Ω r φ : ℝ × ℝ → ℝ} :
    let J₀ := Icc (b0VGamma n uIn) V0
    let J := Icc (b0VGamma n uIn) Vcut
    let I := Icc (b0VGamma n t) Vcut
    let H₁ := bnc01CommonCoordinate n s
    let H₂ := bnc01CommonCoordinate n vStar
    let F₁ := invFunOn H₁ J₀
    let F₂ := invFunOn H₂ J
    let S₁ := Icc uIn (H₁ V0)
    let S₂ := Icc uIn (H₂ Vcut)
    let χ₁ := Γ ∘ F₁
    let χ₂ := H₁ ∘ F₂
    let ΩH := paperChartLapse S₁ χ₁ Ω
    let rH := paperChartField χ₁ r
    let φH := paperChartField χ₁ φ
    (∀ x ∈ I, 0 < paperChartLapse J₀ Γ Ω (t,x)) →
    ∀ v ∈ Icc t (H₂ Vcut),
      paperChartLapse S₂ χ₂ ΩH (t,v) =
        derivWithin F₂ (Icc t (H₂ Vcut)) v * paperChartLapse J₀ Γ Ω (t,F₂ v) ∧
      paperChartField χ₂ rH (t,v) = r (t,Γ (F₂ v)) ∧
      paperChartField χ₂ φH (t,v) = φ (t,Γ (F₂ v)) := by
  intro J₀ J I H₁ H₂ F₁ F₂ S₁ S₂ χ₁ χ₂ ΩH rH φH hPositive v hmem
  have htNeg : t < 0 := hst.trans_lt hs
  have huNeg := hut.trans htNeg
  have hJ₀ : b0VGamma n uIn < V0 :=
    (b0Vchart_neg huNeg).trans_le (hcut.trans hcut₀)
  have hJ : b0VGamma n uIn < Vcut := (b0Vchart_neg huNeg).trans_le hcut
  have hm₁ := (bnc01_common_smooth hn hs).2.1
  have hm₂ := (bnc01_common_smooth hn hv).2.1
  have h₁ := (bnc01_common_compact_charts hn hs hJ₀).1
  have h₂ := (bnc01_common_compact_charts hn hv hJ).1
  change IsIncrDiffeoOn 4 H₁ F₁ J₀ (Icc (H₁ (b0VGamma n uIn)) (H₁ V0)) at h₁
  change IsIncrDiffeoOn 4 H₂ F₂ J (Icc (H₂ (b0VGamma n uIn)) (H₂ Vcut)) at h₂
  rw [show H₁ (b0VGamma n uIn) = uIn from bnc01_common_centre hn hs (hut.le.trans hst)] at h₁
  rw [show H₂ (b0VGamma n uIn) = uIn from bnc01_common_centre hn hv (hut.le.trans hvt)] at h₂
  have htTop : t < H₂ Vcut := by
    rw [← (show H₂ (b0VGamma n t) = t from bnc01_common_centre hn hv hvt)]
    exact hm₂ ((b0Vchart_neg htNeg).trans_le hcut)
  have hvs : v ∈ S₂ := ⟨hut.le.trans hmem.1,hmem.2⟩
  have hx := h₂.mapsTo_inv hvs
  have hx₀ : F₂ v ∈ J₀ := Icc_subset_Icc_right hcut₀ hx
  have hxI : F₂ v ∈ I := by
    refine ⟨hm₂.le_iff_le.mp ?_,hx.2⟩
    change H₂ (b0VGamma n t) ≤ H₂ (F₂ v)
    rw [show H₂ (b0VGamma n t)=t from bnc01_common_centre hn hv hvt,h₂.rightInvOn hvs]
    exact hmem.1
  have hMaps₁ : MapsTo F₁ S₁ J₀ := h₁.mapsTo_inv
  have hMaps₂ : MapsTo F₂ S₂ J := h₂.mapsTo_inv
  have hF₁ : F₁ (H₁ (F₂ v)) = F₂ v := h₁.leftInvOn hx₀
  have hDΓ : DifferentiableWithinAt ℝ Γ J₀ (F₂ v) := by
    apply differentiableWithinAt_of_derivWithin_ne_zero
    intro he
    have hp := hPositive (F₂ v) hxI
    change 0 < Ω (t,Γ (F₂ v)) * derivWithin Γ J₀ (F₂ v) at hp
    rw [he,mul_zero] at hp
    exact (lt_irrefl 0) hp
  have hDerivative₁ : derivWithin χ₁ S₁ (H₁ (F₂ v)) =
      derivWithin Γ J₀ (F₂ v) * derivWithin F₁ S₁ (H₁ (F₂ v)) := by
    unfold χ₁
    rw [derivWithin_comp _ (hF₁.symm ▸ hDΓ)
      (h₁.contDiffOn_inv.differentiableOn (by norm_num) _ (h₁.mapsTo hx₀))
      hMaps₁,hF₁]
  have hDerivative₂ : derivWithin χ₂ S₂ v =
      derivWithin H₁ J₀ (F₂ v) * derivWithin F₂ S₂ v :=
    derivWithin_comp _ (h₁.contDiffOn.differentiableOn (by norm_num) _ hx₀)
      (h₂.contDiffOn_inv.differentiableOn (by norm_num) _ hvs)
      (fun _ h => Icc_subset_Icc_right hcut₀ (hMaps₂ h))
  have hReciprocal : derivWithin F₁ S₁ (H₁ (F₂ v)) * derivWithin H₁ J₀ (F₂ v) = 1 := by
    have hcomp := derivWithin_comp (F₂ v)
      (h₁.contDiffOn_inv.differentiableOn (by norm_num) _ (h₁.mapsTo hx₀))
      (h₁.contDiffOn.differentiableOn (by norm_num) _ hx₀)
      h₁.mapsTo
    rw [← hcomp]
    change derivWithin (fun x => F₁ (H₁ x)) J₀ (F₂ v) = 1
    rw [derivWithin_congr h₁.leftInvOn (h₁.leftInvOn hx₀)]
    exact (hasDerivWithinAt_id (F₂ v) J₀).derivWithin (uniqueDiffOn_Icc hJ₀ _ hx₀)
  have hsub : Icc t (H₂ Vcut) ⊆ S₂ := fun _ hx => ⟨hut.le.trans hx.1,hx.2⟩
  have hDerivativeSmall : derivWithin F₂ (Icc t (H₂ Vcut)) v = derivWithin F₂ S₂ v :=
    derivWithin_subset hsub (uniqueDiffOn_Icc htTop v hmem)
      (h₂.contDiffOn_inv.differentiableOn (by norm_num) v hvs)
  have heq : χ₁ (χ₂ v) = Γ (F₂ v) := congrArg Γ hF₁
  refine ⟨?_,congrArg (fun x => r (t,x)) heq,congrArg (fun x => φ (t,x)) heq⟩
  change Ω (t,χ₁ (χ₂ v)) * derivWithin χ₁ S₁ (χ₂ v) * derivWithin χ₂ S₂ v =
    derivWithin F₂ (Icc t (H₂ Vcut)) v * (Ω (t,Γ (F₂ v)) * derivWithin Γ J₀ (F₂ v))
  rw [heq,hDerivativeSmall,hDerivative₂,show χ₂ v=H₁ (F₂ v) from rfl,hDerivative₁]
  rw [show Ω (t,Γ (F₂ v)) *
      (derivWithin Γ J₀ (F₂ v) * derivWithin F₁ S₁ (H₁ (F₂ v))) *
      (derivWithin H₁ J₀ (F₂ v) * derivWithin F₂ S₂ v) =
        derivWithin F₂ S₂ v * (Ω (t,Γ (F₂ v)) * derivWithin Γ J₀ (F₂ v)) *
          (derivWithin F₁ S₁ (H₁ (F₂ v)) * derivWithin H₁ J₀ (F₂ v)) by ring,
      hReciprocal,mul_one]

end CriticalCollapse.BnChainC
