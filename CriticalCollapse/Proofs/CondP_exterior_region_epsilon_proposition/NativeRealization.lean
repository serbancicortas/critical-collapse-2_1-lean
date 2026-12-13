module

public import CriticalCollapse.Proofs.CondP_exterior_region_epsilon_proposition.NativeMixed
public import CriticalCollapse.Proofs.CondP_exterior_region_epsilon_proposition.NativeWidth
public import CriticalCollapse.Proofs.CondP_exterior_region_epsilon_proposition.NativePullback
public import CriticalCollapse.Proofs.P66ExtA.FullNativeRegularity

@[expose] public section

namespace CriticalCollapse.Cond

open Set B0 BnChainA DoubleNull Elem Geom LocRi191 P66ExtA

/-- Compare the physical exterior fields of two maximal realizations using
the finite construction's two-sided outgoing chart and its native restriction. -/
theorem exteriorNative_realization
    {n : ℕ} {Λ a t S V₀ : ℝ} (hΛ : Λ < 0) (hat : a < t) (ht : t < 0)
    (hV₀ : 0 < V₀) (hLS : b0VGamma n t < S) (hS : S < 0)
    (hSC : S ≤ b0VC n Λ t)
    {K₁ K₂ F T A : ℝ → ℝ}
    (hK₁ : IsIncrDiffeoOn 4 K₁ (Function.invFunOn K₁ (Icc (b0VGamma n t) V₀))
      (Icc (b0VGamma n t) V₀) (Icc t (K₁ V₀)))
    (hK₂ : IsIncrDiffeoOn 4 K₂ (Function.invFunOn K₂ (Icc (b0VGamma n t) V₀))
      (Icc (b0VGamma n t) V₀) (Icc t (K₂ V₀)))
    (hPrefix₁ : EqOn K₁ (GammaCe.inverseOutgoingChart n) (Icc (b0VGamma n t) (b0VC n Λ t)))
    (hPrefix₂ : EqOn K₂ (GammaCe.inverseOutgoingChart n) (Icc (b0VGamma n t) (b0VC n Λ t)))
    (hF : IsIncrDiffeoOn 4 F (Function.invFunOn F (Icc S V₀)) (Icc S V₀) (Icc (F S) (F V₀)))
    (hF0 : F 0 = 0) (hEq : EqOn T F (Icc 0 V₀))
    {Ω₁ r₁ φ₁ Ω₂ r₂ φ₂ : ℝ × ℝ → ℝ}
    (d : BackwardDevelopment 3 Λ (kM a t (K₁ V₀)) (dataM a t (K₁ V₀)) centerLine A Ω₁ r₁ φ₁)
    (e : BackwardDevelopment 3 Λ (kM a t (K₂ V₀)) (dataM a t (K₂ V₀)) centerLine A Ω₂ r₂ φ₂)
    (hd : d.domain = kM a t (K₁ V₀)) (he : IsMaximalBackwardDevelopment e)
    (hData : ∀ v ∈ Icc (b0VGamma n t) V₀,
      d.radius (t,K₁ v) = e.radius (t,K₂ v) ∧ d.scalar (t,K₁ v) = e.scalar (t,K₂ v))
    {rb : ℝ × ℝ → ℝ}
    (hrb : DifferentiableOn ℝ rb (b0P n a V₀))
    (hSlope : 0 < partialV (b0P n a V₀) rb (t,V₀))
    (hTrace : EqOn (fun v => d.radius (t,K₁ v)) (fun v => rb (t,v)) (Icc 0 V₀)) :
    let W := T V₀
    let Q := exteriorRectangle a t W
    let H := K₂ ∘ Function.invFunOn T (Icc 0 V₀)
    let H₁ := K₁ ∘ Function.invFunOn F (Icc S V₀)
    IsIncrDiffeoOn 4 T (Function.invFunOn T (Icc 0 V₀)) (Icc 0 V₀) (Icc 0 W) ∧
    e.domain = kM a t (K₂ V₀) ∧ t < K₂ 0 ∧
    EqOn (outgoingChartLapse (Icc 0 W) H e.lapse) (outgoingChartLapse (Icc 0 W) H₁ d.lapse) Q ∧
    EqOn (outgoingChartField H e.radius) (outgoingChartField H₁ d.radius) Q ∧
    EqOn (outgoingChartField H e.scalar) (outgoingChartField H₁ d.scalar) Q := by
  intro W Q H H₁
  let L := b0VGamma n t
  have hL : L < 0 := hLS.trans hS
  have hPosV : Icc (0 : ℝ) V₀ ⊆ Icc L V₀ := Icc_subset_Icc_left hL.le
  have hLtop : L ∈ Icc L V₀ := ⟨le_rfl,hL.le.trans hV₀.le⟩
  have hFirst {K Ki : ℝ → ℝ}
      (hk : IsIncrDiffeoOn 4 K Ki (Icc L V₀) (Icc t (K V₀))) : K L = t := by
    have htt : t ≤ K V₀ := (hk.mapsTo hLtop).1.trans (hk.mapsTo hLtop).2
    have hi := hk.mapsTo_inv (show t ∈ Icc t (K V₀) from ⟨le_rfl,htt⟩)
    exact le_antisymm (by
      rw [← hk.rightInvOn (show t ∈ Icc t (K V₀) from ⟨le_rfl,htt⟩)]
      exact hk.strictMonoOn.monotoneOn hLtop hi hi.1) (hk.mapsTo hLtop).1
  have ht₁ := hFirst hK₁
  have ht₂ := hFirst hK₂
  have htV : t < K₁ V₀ := ht₁ ▸ hK₁.strictMonoOn hLtop ⟨hLtop.2,le_rfl⟩ (hL.trans hV₀)
  have htK₀ : t < K₂ 0 := ht₂ ▸ hK₂.strictMonoOn hLtop ⟨hL.le,hV₀.le⟩ hL
  have hMap : MapsTo (fun v => (t,v)) (Icc 0 V₀) (b0P n a V₀) :=
    fun _ hv => ⟨hat.le,ht,hL.le.trans hv.1,hv.2⟩
  have hDev : MapsTo (fun x => (t,x)) (Icc t (K₁ V₀)) d.domain := by
    intro x hx
    rw [hd]
    exact ⟨hat.le,le_rfl,hx.1,hx.2⟩
  have hEnd : V₀ ∈ Icc (0 : ℝ) V₀ := ⟨hV₀.le,le_rfl⟩
  have hr := GammaCe.trace_hasDerivWithinAt hMap (hrb _ (hMap hEnd))
  have hdr := GammaCe.trace_hasDerivWithinAt hDev
    (d.solution.2.2.2.1.differentiableOn (by decide) _ (hDev ⟨htV.le,le_rfl⟩))
  have hdk := (hK₁.hasDerivWithinAt (by decide) (hPosV hEnd)).mono hPosV
  have hProd := (hdr.comp V₀ hdk (hK₁.mapsTo.mono_left hPosV)).congr hTrace.symm (hTrace hEnd).symm
  have hIdentity := (uniqueDiffOn_Icc hV₀ V₀ hEnd).eq_deriv _ hr hProd
  have hdSlope : 0 < partialV d.domain d.radius (t,K₁ V₀) :=
    pos_of_mul_pos_left (hIdentity ▸ hSlope) (hK₁.derivWithin_pos (by decide) (hPosV hEnd)).le
  obtain ⟨heFull,agree⟩ := exteriorNative_identifyMixed hΛ hat hLS (hS.le.trans hV₀.le)
    hK₁ hK₂ ht₁ (fun v hv => (hPrefix₁ ⟨hv.1,hv.2.trans hSC⟩).trans
      (hPrefix₂ ⟨hv.1,hv.2.trans hSC⟩).symm) d e hd he hData hdSlope
  obtain ⟨hW,hT,hInv⟩ := exteriorNative_restrictChart hS.le hV₀ hF0 hF hEq
  rw [← hW] at hT hInv
  obtain ⟨eΩ,er,eφ⟩ := exteriorNative_pullbackAgreement hL.le hK₂ hK₁ hT (fun u hu v hv => by
    obtain ⟨a₁,a₂,a₃⟩ := agree u hu v hv
    exact ⟨a₁.symm,a₂.symm,a₃.symm⟩)
  have eH : EqOn (K₁ ∘ Function.invFunOn T (Icc 0 V₀)) H₁ (Icc 0 W) :=
    fun _ hw => congrArg K₁ (hInv hw)
  refine ⟨hT,heFull,htK₀,eΩ.trans ?_,er.trans ?_,eφ.trans ?_⟩
  · intro p hp
    change d.lapse (p.1,(K₁ ∘ Function.invFunOn T (Icc 0 V₀)) p.2) *
      derivWithin (K₁ ∘ Function.invFunOn T (Icc 0 V₀)) (Icc 0 W) p.2 = _
    rw [derivWithin_congr eH (eH hp.2),eH hp.2]
    rfl
  · exact fun p hp => congrArg (fun x => d.radius (p.1,x)) (eH hp.2)
  · exact fun p hp => congrArg (fun x => d.scalar (p.1,x)) (eH hp.2)

/-- The two-sided exterior chart of the attained development supplies the
closed rectangular carrier for the zero-label transport. -/
theorem exteriorNative_twoSidedSolution
    {Λ a t S V₀ : ℝ} (hat : a < t) (hSV : S ≤ V₀) {K F A : ℝ → ℝ}
    (hF : IsIncrDiffeoOn 4 F (Function.invFunOn F (Icc S V₀)) (Icc S V₀) (Icc (F S) (F V₀)))
    (hK : IsIncrDiffeoOn 4 K (Function.invFunOn K (Icc S V₀)) (Icc S V₀) (Icc (K S) (K V₀)))
    (hWidth : F S < F V₀) (htK : t ≤ K S)
    {O R G : ℝ × ℝ → ℝ}
    (d : BackwardDevelopment 3 Λ (kM a t (K V₀)) (dataM a t (K V₀)) centerLine A O R G)
    (hd : d.domain = kM a t (K V₀)) :
    let H := K ∘ Function.invFunOn F (Icc S V₀)
    IsDoubleNullSolution 3 Λ (kR a t (F S) (F V₀))
      (outgoingChartLapse (Icc (F S) (F V₀)) H d.lapse)
      (outgoingChartField H d.radius) (outgoingChartField H d.scalar) := by
  intro H
  have hHS : H (F S) = K S := congrArg K (hF.leftInvOn ⟨le_rfl,hSV⟩)
  have hHV : H (F V₀) = K V₀ := congrArg K (hF.leftInvOn ⟨hSV,le_rfl⟩)
  have hIso : IsIncrDiffeoOn 4 H (F ∘ Function.invFunOn K (Icc S V₀))
      (Icc (F S) (F V₀)) (Icc (H (F S)) (H (F V₀))) := by
    rw [hHS,hHV]
    exact exteriorOutgoingChart_compose hF hK
  have pull {top : ℝ}
      (e : BackwardDevelopment 3 Λ (kM a t top) (dataM a t top) centerLine A O R G)
      (hTop : H (F V₀) = top) (hFull : e.domain = kM a t top) :
      IsDoubleNullSolution 3 Λ (kR a t (F S) (F V₀))
        (outgoingChartLapse (Icc (F S) (F V₀)) H e.lapse)
        (outgoingChartField H e.radius) (outgoingChartField H e.scalar) := by
    subst top
    exact exteriorFullChart_solution_of_native hat hWidth hIso (hHS.symm ▸ htK) e hFull
  exact pull d hHV hd

/-- Transfer the sharp zero-label rows through the equality of the native
and attained fields on the positive rectangle. -/
theorem exteriorNative_restrictZeroEdge
    {a t α η ε B : ℝ} {Q P D : Set (ℝ × ℝ)}
    {r φ R F rb φb : ℝ × ℝ → ℝ}
    (hSub : Q ⊆ P) (hQ : UniqueDiffOn ℝ Q)
    (hr : DifferentiableOn ℝ R P) (hf : DifferentiableOn ℝ F P)
    (er : EqOn r R Q) (ef : EqOn φ F Q)
    (hLine : ∀ u ∈ Icc a t, (u,0) ∈ Q)
    (hEdge : ∀ u ∈ Icc a t,
      |Gt36.bondiGammabar P R (u,0)-Gt36.bondiGammabar D rb (u,0)| ≤ B*ε*|u|^(2-η) ∧
      |partialU P F (u,0)-(1-ε)*partialU D φb (u,0)| ≤ B*ε*|u|^(1-α-η)) :
    ∀ u ∈ Icc a t,
      |Gt36.bondiGammabar Q r (u,0)-Gt36.bondiGammabar D rb (u,0)| ≤ B*ε*|u|^(2-η) ∧
      |partialU Q φ (u,0)-(1-ε)*partialU D φb (u,0)| ≤ B*ε*|u|^(1-α-η) := by
  intro u hu
  have hp := hLine u hu
  have e₁ := (Calc.partialU_congr er hp).trans (Model2.partialU_subset hSub hQ hp (hr _ (hSub hp)))
  have e₂ := (Calc.partialU_congr ef hp).trans (Model2.partialU_subset hSub hQ hp (hf _ (hSub hp)))
  unfold Gt36.bondiGammabar
  rw [e₁,e₂]
  exact hEdge u hu

end CriticalCollapse.Cond
