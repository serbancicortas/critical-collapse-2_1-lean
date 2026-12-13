module

public import CriticalCollapse.Proofs.Calc.PartialCalc
public import CriticalCollapse.Proofs.Model2.Restrict

@[expose] public section
namespace CriticalCollapse.Remainder
open Set

/-- EXTE-CLOSE §3.2, C0-ru: equality of characteristic traces identifies
incoming frozen derivatives on either side of the seam. The ambient
intervals and transverse domains may differ; both endpoints are included. -/
theorem seam_incoming_derivative {a b v : ℝ} {I J I' J' : Set ℝ}
    {f g : ℝ × ℝ → ℝ} (hab : a < b)
    (hI : Icc a b ⊆ I) (hI' : Icc a b ⊆ I') (hv : v ∈ J) (hv' : v ∈ J')
    (hf : ContDiffOn ℝ 1 f (I ×ˢ J))
    (hg : ContDiffOn ℝ 1 g (I' ×ˢ J'))
    (hfg : ∀ u ∈ Icc a b, f (u,v) = g (u,v)) :
    ∀ u ∈ Icc a b,
      partialU (I ×ˢ J) f (u,v) = partialU (I' ×ˢ J') g (u,v) := by
  intro u hu
  have hd := (Calc.hasDerivWithinAt_slice_partialU (p := (u,v)) hv
    (hf.differentiableOn one_ne_zero _ ⟨hI hu,hv⟩)).mono hI
  have hd' := (Calc.hasDerivWithinAt_slice_partialU (p := (u,v)) hv'
    (hg.differentiableOn one_ne_zero _ ⟨hI' hu,hv'⟩)).mono hI'
  have he : HasDerivWithinAt (fun z => f (z,v))
      (partialU (I' ×ˢ J') g (u,v)) (Icc a b) u :=
    hd'.congr_of_mem (fun z hz => hfg z hz) hu
  exact (hd.derivWithin (uniqueDiffOn_Icc hab u hu)).symm.trans
    (he.derivWithin (uniqueDiffOn_Icc hab u hu))

end CriticalCollapse.Remainder
