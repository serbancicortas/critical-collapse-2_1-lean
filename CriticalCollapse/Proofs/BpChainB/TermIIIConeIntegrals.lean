module

public import CriticalCollapse.Proofs.BpChainB.TermIIIConeProducts
public import CriticalCollapse.Proofs.BpChainB.IncomingMajorants

@[expose] public section
namespace CriticalCollapse.BpChainB
open Set MeasureTheory

/-- BP-PERT-b#terms,: all four incoming
Ji integrations, in the normalized variables of the four cone-product
lemmas. m and n are the linear refined coefficients at fixed height; N*F
is the corresponding product of squared lambda/height powers. These are
analytic source estimates, not a graph-node theorem under partial inputs. -/
theorem termIII_incoming_cone_integrals {u0 u L A S Q m n N F : ℝ}
    {w gamma x q : ℝ → ℝ}
    (hu : u ∈ Ico u0 0) (hL : 0 < L) (hA : 0 ≤ A) (hF : 0 ≤ F)
    (hwc : ContinuousOn w (Icc u0 u))
    (hgc : ContinuousOn gamma (Icc u0 u))
    (hxc : ContinuousOn x (Icc u0 u))
    (hw : ∀ t ∈ Icc u0 u, 0 ≤ w t ∧ w t ≤ 1)
    (hg : ∀ t ∈ Icc u0 u, 0 ≤ gamma t)
    (hq : ∀ t ∈ Icc u0 u, 0 ≤ q t ∧ q t ≤ Q)
    (hF1 : ∀ t ∈ Icc u0 u, w t*gamma t ≤ 2*A)
    (hF3 : ∀ t ∈ Icc u0 u, w t ≤ t^2/|u0|^2)
    (hF7 : ∀ t ∈ Icc u0 u, w t*(x t)^2 ≤ (512*A/L^2)*|t|⁻¹*S^2)
    (hP2 : ∀ t ∈ Icc u0 u, N ≤ (w t)^2*|t| *q t*gamma t)
    (hF4 : (∫ t in u0..u, t^2*gamma t) = (16/L)*S) :
    (∫ t in u0..u, |t|⁻¹*(2*m*gamma t*(w t)^2*x t)^2) ≤
      8192*m^2*A^3/(L^2*|u0|)*S^2 ∧
    (∫ t in u0..u, 160000*N*F/|t| *(gamma t)^2*(w t)^2) ≤
      1280000*A^3*|u0| *Q*F ∧
    (∫ t in u0..u, |t|⁻¹*(2*n*w t*(|t| *gamma t)^(3/2 : ℝ))^2) ≤
      256*A^2*n^2/L*S ∧
    (∫ t in u0..u, 40000*N*F*|t| *(gamma t)^2) ≤
      2560000*A^2*Q*F/L*S := by
  have hU : 0 < |u0| := abs_pos.mpr (hu.1.trans_lt hu.2).ne
  have hr : ∀ t ∈ Icc u0 u, 0 < |t| :=
    fun t ht => abs_pos.mpr (ht.2.trans_lt hu.2).ne
  have hrc : ContinuousOn (fun t : ℝ => |t|) (Icc u0 u) := continuousOn_id.abs
  have hic := hrc.inv₀ (fun t ht => (hr t ht).ne')
  have hQ : 0 ≤ Q := (hq u0 ⟨le_rfl,hu.1⟩).1.trans (hq u0 ⟨le_rfl,hu.1⟩).2
  have hprod := fun t ht => termIII_quadratic_cone_squares (hr t ht) hA (hw t ht).1 (hw t ht).2
    (hg t ht) (hq t ht).1 (hq t ht).2 hF (hF1 t ht) (hP2 t ht)
  refine ⟨?_,?_,?_,?_⟩
  · have hc : ContinuousOn (fun t => |t|⁻¹*(2*m*gamma t*(w t)^2*x t)^2) (Icc u0 u) :=
      hic.mul ((((hgc.const_mul _).mul (hwc.pow 2)).mul hxc).pow 2)
    have hi := incoming_constant_majorant hu
      (show 0 ≤ 8192*m^2*A^3/(L^2*|u0|^2)*S^2 by positivity) hc (fun t ht => ?_)
    · convert hi using 1
      field_simp
    · have hF3' : w t ≤ |t|^2/|u0|^2 := by simpa only [sq_abs] using hF3 t ht
      exact termIII_first_cone_square (hr t ht) hU hL hA (hw t ht).1 (hg t ht)
        (hF1 t ht) hF3' (hF7 t ht)
  · have hc : ContinuousOn (fun t => 160000*N*F/|t| *(gamma t)^2*(w t)^2) (Icc u0 u) :=
      ((continuousOn_const.div hrc (fun t ht => (hr t ht).ne')).mul (hgc.pow 2)).mul (hwc.pow 2)
    have hi := incoming_constant_majorant hu
      (show 0 ≤ 1280000*A^3*Q*F by positivity) hc (fun t ht => (hprod t ht).1)
    convert hi using 1 <;> ring
  · have hc : ContinuousOn (fun t => |t|⁻¹*(2*n*w t*(|t| *gamma t)^(3/2 : ℝ))^2) (Icc u0 u) :=
      hic.mul (((hwc.const_mul _).mul ((hrc.mul hgc).rpow_const (by norm_num))).pow 2)
    have hi := incoming_F4_majorant hu.1 hc hgc (C := 16*A^2*n^2) (fun t ht => ?_) hF4
    · convert hi using 1 <;> ring
    · have hh := termIII_third_cone_square (n := n) (hr t ht) hA (hw t ht).1 (hg t ht) (hF1 t ht)
      simpa only [sq_abs,mul_assoc] using hh
  · have hc : ContinuousOn (fun t => 40000*N*F*|t| *(gamma t)^2) (Icc u0 u) :=
      (hrc.const_mul _).mul (hgc.pow 2)
    have hi := incoming_F4_majorant hu.1 hc hgc (C := 160000*A^2*Q*F) (fun t ht => ?_) hF4
    · convert hi using 1 <;> ring
    · simpa only [sq_abs,mul_assoc] using (hprod t ht).2

end CriticalCollapse.BpChainB
