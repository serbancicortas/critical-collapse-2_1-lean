module

public import CriticalCollapse.Proofs.Mgp282.S7NForms
public import CriticalCollapse.Proofs.Ext.SchwarzPeano

@[expose] public section
namespace CriticalCollapse.Mgp282
open Set

/-- Graph node MG-S7-REG (MASS-GAP L354–357): on an interior radial
section, a classical within-domain field has its frozen radial partial
as its ordinary section derivative. -/
lemma hasDerivAt_radial_section {U : Set (ℝ × ℝ)} {f : ℝ × ℝ → ℝ} {q : ℝ × ℝ}
    (hf : DifferentiableWithinAt ℝ f U q) (hq : q ∈ interior U) :
    HasDerivAt (fun t => f (q.1,t)) (partialV U f q) q.2 := by
  have hn := mem_interior_iff_mem_nhds.mp hq
  have hd := (hf.hasFDerivWithinAt.hasFDerivAt hn).comp_hasDerivAt q.2
    ((hasDerivAt_const q.2 q.1).prodMk (hasDerivAt_id q.2))
  convert! hd using 1

/-- Graph node MG-S7-REG (MASS-GAP L354–357): on an interior time
section, the frozen time partial is the ordinary section derivative. -/
lemma hasDerivAt_time_section {U : Set (ℝ × ℝ)} {f : ℝ × ℝ → ℝ} {q : ℝ × ℝ}
    (hf : DifferentiableWithinAt ℝ f U q) (hq : q ∈ interior U) :
    HasDerivAt (fun t => f (t,q.2)) (partialU U f q) q.1 := by
  have hn := mem_interior_iff_mem_nhds.mp hq
  have hd := (hf.hasFDerivWithinAt.hasFDerivAt hn).comp_hasDerivAt q.1
    ((hasDerivAt_id q.1).prodMk (hasDerivAt_const q.1 q.2))
  convert! hd using 1

/-- Graph node MG-S7-REG (MASS-GAP L354–357): Schwarz–Peano gives the
radial section derivative of ∂_u w from the continuous mixed derivative
∂_u∂_r w. No pure third time derivative, or global C² premise on w, is used. -/
lemma radial_time_section_schwarz {U : Set (ℝ × ℝ)} {w : ℝ × ℝ → ℝ}
    (hw : DifferentiableOn ℝ w U) (hwr : DifferentiableOn ℝ (partialV U w) U)
    (hwu : ContinuousOn (partialU U (partialV U w)) U)
    {q : ℝ × ℝ} (hq : q ∈ interior U) :
    HasDerivAt (fun t => partialU U w (q.1,t)) (partialU U (partialV U w) q) q.2 := by
  let V : Set (ℝ × ℝ) := Prod.swap ⁻¹' interior U
  have hV : IsOpen V := isOpen_interior.preimage continuous_swap
  have hd := Ext.schwarzPeano_open hV
    (f := fun p => w p.swap)
    (fx := fun p => partialV U w p.swap)
    (fy := fun p => partialU U w p.swap)
    (fyx := fun p => partialU U (partialV U w) p.swap)
    (fun p hp => by simpa only [Prod.swap] using
      hasDerivAt_radial_section (hw p.swap (interior_subset hp)) hp)
    (fun p hp => by simpa only [Prod.swap] using
      hasDerivAt_time_section (hw p.swap (interior_subset hp)) hp)
    (fun p hp => by simpa only [Prod.swap] using
      hasDerivAt_time_section (hwr p.swap (interior_subset hp)) hp)
    (p := q.swap) (by simpa only [V, mem_preimage, Prod.swap_swap] using hq)
    (by
      have hc := (hwu q (interior_subset hq)).continuousAt (mem_interior_iff_mem_nhds.mp hq)
      simpa only [Function.comp_def, Prod.swap_swap] using hc.comp (x := q.swap) continuous_swap.continuousAt)
  simpa only [Prod.swap] using hd

end CriticalCollapse.Mgp282
