module

public import CriticalCollapse.Proofs.CondP_region_i_epsilon_proposition.BackgroundBondi
public import CriticalCollapse.Proofs.CondP_region_i_epsilon_proposition.Geometry
public import CriticalCollapse.Proofs.Gt36.BondiInverse

@[expose] public section

namespace CriticalCollapse.Cond

open Set DoubleNull Filter
open scoped Function Topology

/-- Radial differentiation on a Bondi image pulls back to division by the outgoing radius slope. -/
theorem frozenChart_step {D : Set (ℝ × ℝ)} {r F f : ℝ × ℝ → ℝ}
    (hD : UniqueDiffOn ℝ D) (hr : DifferentiableOn ℝ r D)
    (hv : ∀ p ∈ D, partialV D r p ≠ 0)
    (hF : DifferentiableOn ℝ F (Gt36.bondiMap r '' D))
    (he : EqOn (F ∘ Gt36.bondiMap r) f D) :
    EqOn (partialV (Gt36.bondiMap r '' D) F ∘ Gt36.bondiMap r) (bondiDr1 D r f) D := by
  intro p hp
  have H := (Gt36.gt36_conversion_identities hD hp (hr p hp)
    (hF _ (mem_image_of_mem _ hp)) (hv p hp)).1
  exact H.trans (congrArg (· / partialV D r p) (partialV_congr he hp))

/-- The image retains unique derivatives, including at the boundary. -/
theorem frozenChart_uniqueDiff {D : Set (ℝ × ℝ)} {r : ℝ × ℝ → ℝ}
    (hD : UniqueDiffOn ℝ D) (hr : DifferentiableOn ℝ r D)
    (hv : ∀ p ∈ D, 0 < partialV D r p) :
    UniqueDiffOn ℝ (Gt36.bondiMap r '' D) := by
  classical
  let e : (ℝ × ℝ) → (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ) := fun p =>
    if h : partialV D r p ≠ 0 then Gt36.bondiDifferentialEquiv (partialU D r p) (partialV D r p) h
    else ContinuousLinearEquiv.refl ℝ _
  have he (p : ℝ × ℝ) (hp : p ∈ D) :
      HasFDerivWithinAt (Gt36.bondiMap r) (e p : _ →L[ℝ] _) D p := by
    dsimp only [e]
    rw [dite_eq_left (hv p hp).ne']
    have hd := (hasFDerivWithinAt_fst (𝕜 := ℝ) (p := p) (s := D)).prodMk
      (hr p hp).hasFDerivWithinAt
    change HasFDerivWithinAt (Gt36.bondiMap r) ((ContinuousLinearMap.fst ℝ ℝ ℝ).prod
      (fderivWithin ℝ r D p)) D p at hd
    rw [Calc.fderivWithin_eq_partials] at hd
    exact hd
  exact hD.image he (fun p _ => (e p).surjective.denseRange)

/-- Orders zero through two for a twice differentiable Bondi field. -/
theorem frozenChart_radialTwo {D : Set (ℝ × ℝ)} {r F f : ℝ × ℝ → ℝ}
    (hD : UniqueDiffOn ℝ D) (hr : DifferentiableOn ℝ r D)
    (hv : ∀ p ∈ D, 0 < partialV D r p)
    (hF : ContDiffOn ℝ 2 F (Gt36.bondiMap r '' D))
    (he : EqOn (F ∘ Gt36.bondiMap r) f D) :
    let A := Gt36.bondiMap r
    let B := A '' D
    EqOn (F ∘ A) f D ∧
    EqOn (partialV B F ∘ A) (bondiDr1 D r f) D ∧
    EqOn (partialV B (partialV B F) ∘ A) (bondiDr2 D r f) D := by
  have hB := frozenChart_uniqueDiff hD hr hv
  have nz p hp := (hv p hp).ne'
  have h₁ := frozenChart_step hD hr nz (hF.differentiableOn (by norm_num)) he
  have hF₁ := contDiffOn_partialV (n := 1) hF hB
  exact ⟨he, h₁, frozenChart_step hD hr nz (hF₁.differentiableOn (by norm_num)) h₁⟩

/-- Orders zero through three in the two radial derivative conventions. -/
theorem frozenChart_radial {D : Set (ℝ × ℝ)} {r F f : ℝ × ℝ → ℝ}
    (hD : UniqueDiffOn ℝ D) (hr : DifferentiableOn ℝ r D)
    (hv : ∀ p ∈ D, 0 < partialV D r p)
    (hF : ContDiffOn ℝ 3 F (Gt36.bondiMap r '' D))
    (he : EqOn (F ∘ Gt36.bondiMap r) f D) :
    let A := Gt36.bondiMap r
    let B := A '' D
    EqOn (F ∘ A) f D ∧
    EqOn (partialV B F ∘ A) (bondiDr1 D r f) D ∧
    EqOn (partialV B (partialV B F) ∘ A) (bondiDr2 D r f) D ∧
    EqOn (partialV B (partialV B (partialV B F)) ∘ A) (bondiDr3 D r f) D := by
  have hB := frozenChart_uniqueDiff hD hr hv
  have nz p hp := (hv p hp).ne'
  have h₁ := frozenChart_step hD hr nz (hF.differentiableOn (by norm_num)) he
  have hF₁ := contDiffOn_partialV (n := 2) hF hB
  have h₂ := frozenChart_step hD hr nz (hF₁.differentiableOn (by norm_num)) h₁
  have hF₂ := contDiffOn_partialV (n := 1) hF₁ hB
  have h₃ := frozenChart_step hD hr nz (hF₂.differentiableOn (by norm_num)) h₂
  exact ⟨he, h₁, h₂, h₃⟩

/-- The Bondi expression for the null derivative is the inverse-chart pullback of the double-null derivative. -/
theorem frozenChart_null {D : Set (ℝ × ℝ)} {r f : ℝ × ℝ → ℝ}
    (hD : UniqueDiffOn ℝ D) (hr : DifferentiableOn ℝ r D)
    (hi : InjOn (Gt36.bondiMap r) D)
    (hF : DifferentiableOn ℝ (f ∘ Function.invFunOn (Gt36.bondiMap r) D)
      (Gt36.bondiMap r '' D)) :
    let A := Gt36.bondiMap r
    let B := A '' D
    let inv := Function.invFunOn A D
    let N := fun q => BondiConv2.bondiN B (Gt36.bondiGammabar D r (inv q)) (f ∘ inv) q
    EqOn N (partialU D f ∘ inv) B := by
  intro A B inv N
  rintro q ⟨p, hp, rfl⟩
  have hleft := hi.leftInvOn_invFunOn hp
  have he : EqOn (fun q => f (inv (A q))) f D :=
    fun p hp => congrArg f (hi.leftInvOn_invFunOn hp)
  change BondiConv2.bondiN B (Gt36.bondiGammabar D r (inv (A p))) (f ∘ inv) (A p) =
    partialU D f (inv (A p))
  rw [show inv (A p) = p from hleft]
  exact (BondiConv2.bondiNConversion hD hp (hr p hp)
    (hF _ (mem_image_of_mem _ hp))).trans (partialU_congr he hp)

/-- The background inverse is obtained by cutting off the strip locally at a negative time. -/
theorem frozenRegionI_chart {c Λ uIn : ℝ} {r : ℝ × ℝ → ℝ}
    (hD : UniqueDiffOn ℝ (regionI c Λ uIn))
    (hr : ContDiffOn ℝ 3 r (regionI c Λ uIn))
    (hv : ∀ p ∈ regionI c Λ uIn, 0 < partialV (regionI c Λ uIn) r p) :
    let D := regionI c Λ uIn
    let A := Gt36.bondiMap r
    InjOn A D ∧ ContDiffOn ℝ 3 (Function.invFunOn A D) (A '' D) := by
  classical
  intro D A
  let inv := Function.invFunOn A D
  have hsections (u : ℝ) : ({v : ℝ | (u,v) ∈ D}).OrdConnected := by
    by_cases hu : uIn ≤ u ∧ u < 0
    · have he : {v : ℝ | (u,v) ∈ D} = Icc u (vCurve c Λ u) := by
        ext v
        simp [D, regionI, vCurve, hu.1, hu.2]
      rw [he]
      exact ordConnected_Icc
    · have he : {v : ℝ | (u,v) ∈ D} = ∅ := by
        ext v
        simp only [D, regionI, mem_ofPred_eq, mem_empty_iff_false, iff_false]
        tauto
      rw [he]
      exact ordConnected_empty
  have hdr := hr.differentiableOn (by norm_num)
  have hi : InjOn A D := Gt36.gt36_injOn hsections hdr hv
  have hA : ContDiffOn ℝ 3 A D := contDiffOn_fst.prodMk hr
  let e : (ℝ × ℝ) → (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ) := fun p =>
    if h : partialV D r p ≠ 0 then Gt36.bondiDifferentialEquiv (partialU D r p) (partialV D r p) h
    else ContinuousLinearEquiv.refl ℝ _
  have he (p : ℝ × ℝ) (hp : p ∈ D) : HasFDerivWithinAt A (e p : _ →L[ℝ] _) D p := by
    dsimp only [e]
    rw [dite_eq_left (hv p hp).ne']
    have hd := (hasFDerivWithinAt_fst (𝕜 := ℝ) (p := p) (s := D)).prodMk
      (hdr p hp).hasFDerivWithinAt
    change HasFDerivWithinAt A ((ContinuousLinearMap.fst ℝ ℝ ℝ).prod
      (fderivWithin ℝ r D p)) D p at hd
    rw [Calc.fderivWithin_eq_partials] at hd
    exact hd
  refine ⟨hi, Gt36.gt36_inverse_contDiffOn hD hA e he ?_
    (surjOn_image A D).mapsTo_invFunOn (surjOn_image A D).rightInvOn_invFunOn⟩
  rintro q ⟨p, hp, rfl⟩
  let t := p.1 / 2
  have hpt : p.1 < t := by dsimp [t]; linarith only [hp.2.1]
  have ht : t < 0 := by dsimp [t]; linarith only [hp.2.1]
  let E := D ∩ {z | z.1 ≤ t}
  have hED : E ⊆ D := inter_subset_left
  have hPC : p ∈ E := ⟨hp, hpt.le⟩
  have hc : Continuous (vCurve c Λ) := by
    unfold vCurve
    have hx : 0 ≤ 1 + alphaC c / c^2 := by unfold alphaC; positivity
    exact (continuous_const.mul (continuous_abs.rpow_const (fun _ => Or.inr hx))).neg
  have hClosed : IsClosed E := by
    convert (((isClosed_le continuous_const continuous_fst).inter
      (isClosed_le continuous_fst continuous_const)).inter
      ((isClosed_le continuous_fst continuous_snd).inter
        (isClosed_le continuous_snd (hc.comp continuous_fst)))) using 1
    ext z
    simp only [E, D, regionI, mem_ofPred_eq, mem_inter_iff, Function.comp_apply]
    constructor
    · rintro ⟨⟨h₁, _, h₂, h₃⟩, h₄⟩
      exact ⟨⟨h₁, h₄⟩, h₂, h₃⟩
    · rintro ⟨⟨h₁, h₄⟩, h₂, h₃⟩
      exact ⟨⟨h₁, h₄.trans_lt ht, h₂, h₃⟩, h₄⟩
  have hCompact : IsCompact E :=
    (isCompact_Icc (a := (uIn,uIn)) (b := (t,0))).of_isClosed_subset hClosed
      (fun z hz => ⟨⟨hz.1.1, hz.1.1.trans hz.1.2.2.1⟩,
        ⟨hz.2, hz.1.2.2.2.trans (by change -(_ * _ * _) ≤ (0 : ℝ); exact neg_nonpos.mpr (by positivity))⟩⟩)
  have hj := Gt36.gt36_continuousOn_invFunOn hCompact (hA.continuousOn.mono hED) (hi.mono hED)
  have hEq : EqOn inv (Function.invFunOn A E) (A '' E) := by
    rintro q ⟨z, hz, rfl⟩
    exact (hi.leftInvOn_invFunOn (hED hz)).trans ((hi.mono hED).leftInvOn_invFunOn hz).symm
  have hLocal : A '' E ∈ 𝓝[A '' D] (A p) := by
    have hn : {z : ℝ × ℝ | z.1 < t} ∈ 𝓝 (A p) :=
      (isOpen_lt continuous_fst continuous_const).mem_nhds hpt
    filter_upwards [mem_nhdsWithin_of_mem_nhds hn, self_mem_nhdsWithin] with z hz hzD
    obtain ⟨x, hx, rfl⟩ := hzD
    exact mem_image_of_mem A ⟨hx, hz.le⟩
  exact ((hj _ (mem_image_of_mem A hPC)).congr_of_mem hEq
    (mem_image_of_mem A hPC)).mono_of_mem_nhdsWithin hLocal

end CriticalCollapse.Cond
