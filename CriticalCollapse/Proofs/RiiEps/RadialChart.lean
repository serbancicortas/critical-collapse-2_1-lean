module

public import CriticalCollapse.Proofs.Gt36.InverseWithin
public import CriticalCollapse.Proofs.RiiEps.BackgroundShift

@[expose] public section

namespace CriticalCollapse.RiiEps
open Set

/-- Graph nodes RIIE1-BGREG and RIIE2-M (source L.896–898): a positive
radius derivative on a fixed compact cone interval constructs its actual
one-sided C3 inverse and the C3 Bondi scalar, including both endpoints. -/
theorem radial_compact_chart {a b : ℝ} {R F : ℝ → ℝ}
    (hab : a < b) (hR : ContDiffOn ℝ 3 R (Icc a b))
    (hF : ContDiffOn ℝ 3 F (Icc a b))
    (hpos : ∀ v ∈ Icc a b, 0 < derivWithin R (Icc a b) v) :
    R a < R b ∧ MapsTo R (Icc a b) (Icc (R a) (R b)) ∧
    ContDiffOn ℝ 3 (Function.invFunOn R (Icc a b)) (Icc (R a) (R b)) ∧
    ContDiffOn ℝ 3 (F ∘ Function.invFunOn R (Icc a b)) (Icc (R a) (R b)) ∧
    EqOn ((F ∘ Function.invFunOn R (Icc a b)) ∘ R) F (Icc a b) := by
  have hI := uniqueDiffOn_Icc hab
  have hdiff := hR.differentiableOn (by norm_num : (3 : WithTop ℕ∞) ≠ 0)
  have hmono : StrictMonoOn R (Icc a b) :=
    strictMonoOn_of_hasDerivWithinAt_pos (convex_Icc a b) hR.continuousOn
      (fun v hv => ((hdiff v (interior_subset hv)).hasDerivWithinAt).mono interior_subset)
      (fun v hv => hpos v (interior_subset hv))
  have hinj := hmono.injOn
  have hsurj := surjOn_image R (Icc a b)
  have himage := hR.continuousOn.image_Icc_of_monotoneOn hab.le hmono.monotoneOn
  let e : ℝ → ℝ ≃L[ℝ] ℝ := fun v =>
    if h : derivWithin R (Icc a b) v ≠ 0 then
      ContinuousLinearEquiv.equivOfInverse
        (derivWithin R (Icc a b) v • ContinuousLinearMap.id ℝ ℝ)
        ((derivWithin R (Icc a b) v)⁻¹ • ContinuousLinearMap.id ℝ ℝ)
        (by intro t; change (derivWithin R (Icc a b) v)⁻¹*(derivWithin R (Icc a b) v*t)=t
            rw [← mul_assoc,inv_mul_cancel₀ h,one_mul])
        (by intro t; change derivWithin R (Icc a b) v*((derivWithin R (Icc a b) v)⁻¹*t)=t
            rw [← mul_assoc,mul_inv_cancel₀ h,one_mul])
    else ContinuousLinearEquiv.refl ℝ ℝ
  have he : ∀ v ∈ Icc a b, HasFDerivWithinAt R (e v : ℝ →L[ℝ] ℝ) (Icc a b) v := by
    intro v hv
    dsimp only [e]
    rw [dite_eq_left (hpos v hv).ne']
    change HasFDerivWithinAt R (derivWithin R (Icc a b) v • ContinuousLinearMap.id ℝ ℝ) (Icc a b) v
    convert (hdiff v hv).hasDerivWithinAt.hasFDerivWithinAt using 1 <;>
      ext t <;> simp [smul_eq_mul,mul_comm]
  have hinverse0 := Gt36.gt36_inverse_contDiffOn (m := 2) hI hR e he
    (Gt36.gt36_continuousOn_invFunOn isCompact_Icc hR.continuousOn hinj)
    hsurj.mapsTo_invFunOn hsurj.rightInvOn_invFunOn
  have hinverse : ContDiffOn ℝ 3 (Function.invFunOn R (Icc a b)) (R '' Icc a b) := by
    convert hinverse0 using 1 <;> norm_num
  have hscalar := hF.comp hinverse hsurj.mapsTo_invFunOn
  have hleft := hinj.leftInvOn_invFunOn
  refine ⟨hmono ⟨le_rfl,hab.le⟩ ⟨hab.le,le_rfl⟩ hab,?_,?_,?_,?_⟩
  · simpa only [← himage] using mapsTo_image R (Icc a b)
  · simpa only [himage] using hinverse
  · simpa only [himage] using hscalar
  · intro v hv
    simp only [Function.comp_apply,hleft hv]

/-- Graph node RIIE1-BGREG (review C-BG): the fixed background extension
and its positive radius derivative supply bounded C3 Bondi jets and matching
one-sided jets at any physical seam in that interval. -/
theorem riiE1BGREG_of_inputs {a b c : ℝ} {R F : ℝ → ℝ}
    (hab : a < b) (hc : c ∈ Icc a b)
    (hB0BG : ContDiffOn ℝ 3 R (Icc a b) ∧ ContDiffOn ℝ 3 F (Icc a b))
    (hU9BG : ∀ v ∈ Icc a b, 0 < derivWithin R (Icc a b) v) :
    let J := Icc (R a) (R b)
    let f := F ∘ Function.invFunOn R (Icc a b)
    ContDiffOn ℝ 3 f J ∧
    (∃ B > 0, ∀ i : ℕ, i ≤ 3 → ∀ rho ∈ J, |iteratedDerivWithin i f J rho| ≤ B) ∧
    (∀ i : ℕ, i ≤ 3 →
      Filter.Tendsto (iteratedDerivWithin i f J) (nhdsWithin (R c) (Icc (R a) (R c)))
        (nhds (iteratedDerivWithin i f J (R c))) ∧
      Filter.Tendsto (iteratedDerivWithin i f J) (nhdsWithin (R c) (Icc (R c) (R b)))
        (nhds (iteratedDerivWithin i f J (R c)))) := by
  obtain ⟨hrab,hmap,_,hf,_⟩ := radial_compact_chart hab hB0BG.1 hB0BG.2 hU9BG
  exact ⟨hf,background_jet_bound hrab hf,background_matching_jets hrab (hmap hc) hf⟩

/-- Graph node RIIE1-BGREG (review C-BG): a fixed interior coordinate
interval gives one positive radius margin on both sides, independent of all
moving epsilon endpoints contained in it. -/
theorem fixed_background_radius_margin {a l r b : ℝ} {R : ℝ → ℝ}
    (hal : a < l) (hlr : l ≤ r) (hrb : r < b)
    (hR : ContDiffOn ℝ 3 R (Icc a b))
    (hpos : ∀ v ∈ Icc a b, 0 < derivWithin R (Icc a b) v) :
    ∃ d > 0, ∀ v ∈ Icc l r, R a+d ≤ R v ∧ R v ≤ R b-d := by
  have hab : a < b := hal.trans_le (hlr.trans hrb.le)
  have hdiff := hR.differentiableOn (by norm_num : (3 : WithTop ℕ∞) ≠ 0)
  have hmono : StrictMonoOn R (Icc a b) :=
    strictMonoOn_of_hasDerivWithinAt_pos (convex_Icc a b) hR.continuousOn
      (fun v hv => ((hdiff v (interior_subset hv)).hasDerivWithinAt).mono interior_subset)
      (fun v hv => hpos v (interior_subset hv))
  have hl : l ∈ Icc a b := ⟨hal.le,hlr.trans hrb.le⟩
  have hr : r ∈ Icc a b := ⟨hal.le.trans hlr,hrb.le⟩
  have ha : a ∈ Icc a b := ⟨le_rfl,hab.le⟩
  have hb : b ∈ Icc a b := ⟨hab.le,le_rfl⟩
  have hlo : 0 < R l-R a := sub_pos.mpr (hmono ha hl hal)
  have hhi : 0 < R b-R r := sub_pos.mpr (hmono hr hb hrb)
  refine ⟨min (R l-R a) (R b-R r),lt_min hlo hhi,?_⟩
  intro v hv
  have hvs : v ∈ Icc a b := ⟨hal.le.trans hv.1,hv.2.trans hrb.le⟩
  have hlow := hmono.monotoneOn hl hvs hv.1
  have hhigh := hmono.monotoneOn hvs hr hv.2
  constructor
  · linarith [min_le_left (R l-R a) (R b-R r)]
  · linarith [min_le_right (R l-R a) (R b-R r)]

end CriticalCollapse.RiiEps
