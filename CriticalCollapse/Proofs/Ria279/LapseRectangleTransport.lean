module

public import CriticalCollapse.Proofs.Ria279.LapseRectangle

@[expose] public section
namespace CriticalCollapse.Ria279
open Set Filter Topology MeasureTheory DoubleNull

/-- Graph node RIB-LAPSE2, (2.2.1) (RI-GAPS-B L173–179):
the differentiated incoming transport identity on a contained rectangle.
Only L and its incoming derivative Q need be C1 on the domain. -/
theorem ribLapse2_rectangle_transport {D : Set (ℝ × ℝ)}
    {L Q : ℝ × ℝ → ℝ} {a b c d t : ℝ} (hab : a ≤ b) (hct : c < t) (htd : t < d)
    (hD : UniqueDiffOn ℝ D) (hL : ContDiffOn ℝ 1 L D) (hQ : ContDiffOn ℝ 1 Q D)
    (hrect : Icc a b ×ˢ Icc c d ⊆ D) (he : EqOn (partialU D L) Q D) :
    partialV D L (b,t)-partialV D L (a,t) = ∫ s in a..b, partialV D Q (s,t) := by
  have eq (x : ℝ) (hx : x ∈ Ioo c d) :
      (∫ s in a..b, Q (s,x)) = L (b,x)-L (a,x) := by
    have hseg (s : ℝ) (hs : s ∈ Icc a b) : (s,x) ∈ D := hrect ⟨hs,⟨hx.1.le,hx.2.le⟩⟩
    have hd (s : ℝ) (hs : s ∈ Ioo a b) : HasDerivAt (fun y => L (y,x)) (Q (s,x)) s := by
      have hl : HasDerivWithinAt (fun y : ℝ => (y,x)) ((1:ℝ),0) (Icc a b) s :=
        (hasDerivWithinAt_id s _).prodMk (hasDerivWithinAt_const s _ x)
      have hh := (hL.differentiableOn (by norm_num) _ (hseg s ⟨hs.1.le,hs.2.le⟩)).hasFDerivWithinAt.comp_hasDerivWithinAt s hl hseg
      have hh' := hh.hasDerivAt (Icc_mem_nhds hs.1 hs.2)
      change HasDerivAt (fun y => L (y,x)) (partialU D L (s,x)) s at hh'
      rw [he (hseg s ⟨hs.1.le,hs.2.le⟩)] at hh'
      exact hh'
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab
      (hL.continuousOn.comp (by fun_prop) hseg) hd
      ((hQ.continuousOn.comp (by fun_prop) hseg).intervalIntegrable_of_Icc hab)
  have vl (s : ℝ) (hs : s ∈ Icc a b) :
      HasDerivAt (fun x => L (s,x)) (partialV D L (s,t)) t := by
    have hl : HasDerivWithinAt (fun y : ℝ => (s,y)) ((0:ℝ),1) (Icc c d) t :=
      (hasDerivWithinAt_const t _ s).prodMk (hasDerivWithinAt_id t _)
    exact ((hL.differentiableOn (by norm_num) _ (hrect ⟨hs,⟨hct.le,htd.le⟩⟩)).hasFDerivWithinAt.comp_hasDerivWithinAt
      t hl (fun y hy => hrect ⟨hs,hy⟩)).hasDerivAt (Icc_mem_nhds hct htd)
  have hi := ribLapse2_rectangle_integral_derivative hab hct htd hD hQ hrect
  have hj := (vl b ⟨hab,le_rfl⟩).sub (vl a ⟨le_rfl,hab⟩)
  have heq : (fun x => ∫ s in a..b, Q (s,x)) =ᶠ[𝓝 t] (fun x => L (b,x)-L (a,x)) := by
    filter_upwards [Ioo_mem_nhds hct htd] with x hx
    exact eq x hx
  exact hj.unique (hi.congr_of_eventuallyEq heq.symm)

end CriticalCollapse.Ria279
