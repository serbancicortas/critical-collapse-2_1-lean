module

public import CriticalCollapse.Proofs.CondP_region_i_epsilon_proposition_bondi_differences.ChartGeometry
public import CriticalCollapse.Proofs.Gt36.BondiInverse

@[expose] public section

namespace CriticalCollapse.Cond

open Set Filter Topology

/-- Inverse regularity on the original background image. Compactness is
used locally by cutting off at a negative outgoing value of u. -/
theorem background_inverse_contDiffOn {d K uIn : ℝ} (hK : 0 ≤ K)
    (hd : 0 ≤ d + 2)
    {r : ℝ × ℝ → ℝ}
    (hD : UniqueDiffOn ℝ (Ri211.regionK d K uIn))
    (hr : ContDiffOn ℝ 3 r (Ri211.regionK d K uIn))
    (hv : ∀ p ∈ Ri211.regionK d K uIn, 0 < partialV (Ri211.regionK d K uIn) r p) :
    let D := Ri211.regionK d K uIn
    let chart := Gt36.bondiMap r
    let inv := Function.invFunOn chart D
    InjOn chart D ∧ ContDiffOn ℝ 3 inv (chart '' D) := by
  classical
  intro D chart inv
  have hdr := hr.differentiableOn (by norm_num)
  have hi : InjOn chart D := Gt36.gt36_injOn backgroundRegion_vertical hdr hv
  have hm : ContDiffOn ℝ 3 chart D := contDiffOn_fst.prodMk hr
  let e : (ℝ × ℝ) → (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ) := fun p =>
    if h : partialV D r p ≠ 0 then
      Gt36.bondiDifferentialEquiv (partialU D r p) (partialV D r p) h
    else ContinuousLinearEquiv.refl ℝ (ℝ × ℝ)
  have he : ∀ p ∈ D, HasFDerivWithinAt chart (e p : _ →L[ℝ] _) D p := by
    intro p hp
    dsimp only [e]
    rw [dite_eq_left (hv p hp).ne']
    change HasFDerivWithinAt (Gt36.bondiMap r)
      (Gt36.bondiDifferential (partialU D r p) (partialV D r p)) D p
    have h := (hasFDerivWithinAt_fst (𝕜 := ℝ) (p := p) (s := D)).prodMk
      (hdr p hp).hasFDerivWithinAt
    change HasFDerivWithinAt (Gt36.bondiMap r) ((ContinuousLinearMap.fst ℝ ℝ ℝ).prod
      (fderivWithin ℝ r D p)) D p at h
    rw [Calc.fderivWithin_eq_partials] at h
    exact h
  refine ⟨hi, Gt36.gt36_inverse_contDiffOn hD hm e he ?_
    (surjOn_image chart D).mapsTo_invFunOn (surjOn_image chart D).rightInvOn_invFunOn⟩
  rintro q ⟨p, hp, rfl⟩
  let t := p.1/2
  have hpt : p.1 < t := by dsimp [t]; linarith only [hp.2.1]
  have ht : t < 0 := by dsimp [t]; linarith only [hp.2.1]
  let E := D ∩ {z | z.1 ≤ t}
  have hED : E ⊆ D := inter_subset_left
  have hPE : p ∈ E := ⟨hp, hpt.le⟩
  have hUpper : Continuous (fun u : ℝ => -(K * |u|^(d+2))) :=
    (continuous_const.mul (continuous_abs.rpow_const (fun _ => Or.inr hd))).neg
  have hClosed : IsClosed E := by
    convert (((isClosed_le continuous_const continuous_fst).inter
      (isClosed_le continuous_fst continuous_const)).inter
      ((isClosed_le continuous_fst continuous_snd).inter
        (isClosed_le continuous_snd (hUpper.comp continuous_fst)))) using 1
    ext z
    simp only [E, D, Ri211.regionK, mem_ofPred_eq, mem_inter_iff, Function.comp_apply]
    constructor
    · rintro ⟨⟨h₁, _, h₂, h₃⟩, h₄⟩
      exact ⟨⟨h₁, h₄⟩, h₂, h₃⟩
    · rintro ⟨⟨h₁, h₄⟩, h₂, h₃⟩
      exact ⟨⟨h₁, h₄.trans_lt ht, h₂, h₃⟩, h₄⟩
  have hCompact : IsCompact E :=
    (isCompact_Icc (a := (uIn,uIn)) (b := (t,0))).of_isClosed_subset hClosed
      (fun z hz => ⟨⟨hz.1.1, hz.1.1.trans hz.1.2.2.1⟩,
        ⟨hz.2, hz.1.2.2.2.trans (neg_nonpos.mpr (mul_nonneg hK (Real.rpow_nonneg (abs_nonneg _) _)))⟩⟩)
  have hInv := Gt36.gt36_continuousOn_invFunOn hCompact (hm.continuousOn.mono hED) (hi.mono hED)
  have hEq : EqOn inv (Function.invFunOn chart E) (chart '' E) := by
    rintro q ⟨z, hz, rfl⟩
    exact (hi.leftInvOn_invFunOn (hED hz)).trans ((hi.mono hED).leftInvOn_invFunOn hz).symm
  have hLocal : chart '' E ∈ 𝓝[chart '' D] (chart p) := by
    have hNear : {z : ℝ × ℝ | z.1 < t} ∈ 𝓝 (chart p) :=
      (isOpen_lt continuous_fst continuous_const).mem_nhds hpt
    filter_upwards [mem_nhdsWithin_of_mem_nhds hNear, self_mem_nhdsWithin] with z hz hzD
    obtain ⟨x, hx, rfl⟩ := hzD
    exact mem_image_of_mem chart ⟨hx, hz.le⟩
  exact ((hInv _ (mem_image_of_mem chart hPE)).congr_of_mem hEq
    (mem_image_of_mem chart hPE)).mono_of_mem_nhdsWithin hLocal

end CriticalCollapse.Cond
