module

public import CriticalCollapse.Proofs.RiEps.ScalarCommutation
public import CriticalCollapse.Proofs.Ext.SchwarzPeano

@[expose] public section
namespace CriticalCollapse.RiEps
open Set Filter DoubleNull
open scoped Topology

/-- Graph node RIE-HU ( §2): a frozen partial
on the interior is the ordinary derivative of the coordinate slice. -/
theorem interior_partialU_slice
    {D : Set (ℝ × ℝ)} {f : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (hf : DifferentiableWithinAt ℝ f D p) (hp : p ∈ interior D) :
    HasDerivAt (fun t => f (t,p.2)) (partialU D f p) p.1 := by
  have H := (hf.hasFDerivWithinAt.hasFDerivAt (mem_interior_iff_mem_nhds.mp hp)).comp_hasDerivAt p.1
    ((hasDerivAt_id p.1).prodMk (hasDerivAt_const p.1 p.2))
  convert! H using 1

/-- Graph node RIE-HU ( §2): the analogous
ordinary derivative of the outgoing slice, retaining the frozen carrier. -/
theorem interior_partialV_slice
    {D : Set (ℝ × ℝ)} {f : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (hf : DifferentiableWithinAt ℝ f D p) (hp : p ∈ interior D) :
    HasDerivAt (fun t => f (p.1,t)) (partialV D f p) p.2 := by
  have H := (hf.hasFDerivWithinAt.hasFDerivAt (mem_interior_iff_mem_nhds.mp hp)).comp_hasDerivAt p.2
    ((hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id p.2))
  convert! H using 1

/-- Graph node RIE-HU ( §2, finite-order gain):
C3 of f and local C2 of its mixed equation imply the outgoing slice
derivative of the highest pure-u jet. Schwarz-Peano supplies the fourth
mixed derivative; no fourth pure derivative of f is assumed. -/
theorem thirdU_slice_of_mixed_regular
    {D : Set (ℝ × ℝ)} {f : ℝ × ℝ → ℝ}
    (hD : UniqueDiffOn ℝ D) (hclosure : D ⊆ closure (interior D))
    (hf : ContDiffOn ℝ 3 f D)
    (hm : ∀ q ∈ interior D,
      ContDiffWithinAt ℝ 2 (partialU D (partialV D f)) D q)
    {p : ℝ × ℝ} (hp : p ∈ interior D) :
    HasDerivAt (fun t => partialU D (partialU D (partialU D f)) (p.1,t))
      (partialU D (partialU D (partialU D (partialV D f))) p) p.2 := by
  let W := partialU D (partialU D f)
  let M := partialU D (partialV D f)
  have hfU : ContDiffOn ℝ 2 (partialU D f) D := contDiffOn_partialU hf hD
  have hW : ContDiffOn ℝ 1 W D := contDiffOn_partialU hfU hD
  have he : EqOn (partialV D W) (partialU D M) D := by
    intro q hq
    have hs : EqOn (partialV D (partialU D f)) (partialU D (partialV D f)) D :=
      fun z hz => (partialU_partialV_comm (hf.of_le (by norm_num)) hD hz (hclosure hz)).symm
    exact (partialU_partialV_comm hfU hD hq (hclosure hq)).symm.trans (partialU_congr hs hq)
  have hWV (q : ℝ × ℝ) (hq : q ∈ interior D) :
      ContDiffWithinAt ℝ 1 (partialV D W) D q := by
    have H := (hm q hq).fderivWithin_right_apply (m := 1) (k := fun _ : ℝ × ℝ => (1,0))
      contDiffWithinAt_const hD (by norm_num) (interior_subset hq)
    exact H.congr (fun z hz => he hz) (he (interior_subset hq))
  have hEq : EqOn (partialU D (partialV D W)) (partialU D (partialU D M)) D :=
    fun q hq => partialU_congr he hq
  let V : Set (ℝ × ℝ) := Prod.swap ⁻¹' interior D
  have hV : IsOpen V := isOpen_interior.preimage continuous_swap
  have H := Ext.schwarzPeano_open hV
    (f := fun q => W q.swap)
    (fx := fun q => partialV D W q.swap)
    (fy := fun q => partialU D W q.swap)
    (fyx := fun q => partialU D (partialV D W) q.swap)
    (fun q hq => by simpa only [Prod.swap] using
      interior_partialV_slice ((hW.differentiableOn (by norm_num)) q.swap (interior_subset hq)) hq)
    (fun q hq => by simpa only [Prod.swap] using
      interior_partialU_slice ((hW.differentiableOn (by norm_num)) q.swap (interior_subset hq)) hq)
    (fun q hq => by simpa only [Prod.swap] using
      interior_partialU_slice ((hWV q.swap hq).differentiableWithinAt (by norm_num)) hq)
    (p := p.swap) (by simpa only [V,mem_preimage,Prod.swap_swap] using hp)
    (by
      have hc := ((hWV p hp).fderivWithin_right_apply (m := 0) (k := fun _ : ℝ × ℝ => (1,0))
        contDiffWithinAt_const hD (by norm_num) (interior_subset hp)).continuousWithinAt.continuousAt
        (mem_interior_iff_mem_nhds.mp hp)
      simpa only [Function.comp_def,Prod.swap_swap,partialU] using hc.comp (x := p.swap) continuous_swap.continuousAt)
  change HasDerivAt (fun t => partialU D W (p.1,t)) (partialU D (partialV D W) p) p.2 at H
  rw [hEq (interior_subset hp)] at H
  exact H

/-- Graph node RIE-HU ( §2, scalar equation):
the mixed scalar jet is locally C2 at positive radius, from a C3
solution. This is equation regularity, not an extra regularity premise. -/
theorem scalarMixed_contDiffWithinAt
    {D : Set (ℝ × ℝ)} {r phi : ℝ × ℝ → ℝ}
    (hD : UniqueDiffOn ℝ D) (hr : ContDiffOn ℝ 3 r D) (hf : ContDiffOn ℝ 3 phi D)
    (heq : ∀ q ∈ D, 2*r q*partialU D (partialV D phi) q+
      partialU D r q*partialV D phi q+partialV D r q*partialU D phi q = 0)
    {p : ℝ × ℝ} (hp : p ∈ D) (hrp : r p ≠ 0) :
    ContDiffWithinAt ℝ 2 (partialU D (partialV D phi)) D p := by
  have hru : ContDiffOn ℝ 2 (partialU D r) D := contDiffOn_partialU hr hD
  have hrv : ContDiffOn ℝ 2 (partialV D r) D := contDiffOn_partialV hr hD
  have hfu : ContDiffOn ℝ 2 (partialU D phi) D := contDiffOn_partialU hf hD
  have hfv : ContDiffOn ℝ 2 (partialV D phi) D := contDiffOn_partialV hf hD
  have H : ContDiffWithinAt ℝ 2 (fun q =>
      -(partialU D r q*partialV D phi q+partialV D r q*partialU D phi q)/(2*r q)) D p :=
    (((hru p hp).mul (hfv p hp)).add ((hrv p hp).mul (hfu p hp))).neg.div
      (contDiffWithinAt_const.mul ((hr.of_le (by norm_num)) p hp)) (mul_ne_zero (by norm_num) hrp)
  apply H.congr_of_eventuallyEq_of_mem _ hp
  have hn := ((hr.continuousOn p hp).eventually_ne hrp)
  filter_upwards [self_mem_nhdsWithin,hn] with q hq hqr
  apply (eq_div_iff (mul_ne_zero (by norm_num) hqr)).2
  nlinarith only [heq q hq]

end CriticalCollapse.RiEps
