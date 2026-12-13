module

public import CriticalCollapse.Proofs.Cext206.HolderOne
public import CriticalCollapse.Proofs.Cext206.GaugeSlopes
public import CriticalCollapse.Proofs.Inv.InverseC3

@[expose] public section
namespace CriticalCollapse.Cext206
open Set DoubleNull ZClass
open scoped ENNReal

/-- Graph node CTX-GC(d), inverse third-jet regularity
: the inverse of the actual C³ gauge has finite
β-Hölder third derivative whenever the original gauge does, for
0≤β≤1. Its lower derivatives are only used within the source intervals. -/
theorem ctxGc_inverse_third_holder {f fi : ℝ → ℝ} {a b c d β : ℝ}
    (h : IsIncrDiffeoOn 3 f fi (Icc a b) (Icc c d))
    (_hab : a < b) (hcd : c < d) (hβ : 0 ≤ β ∧ β ≤ 1)
    (hF : holderSemi1 β (Icc a b) (iteratedDerivWithin 3 f (Icc a b)) < ⊤) :
    holderSemi1 β (Icc c d) (iteratedDerivWithin 3 fi (Icc c d)) < ⊤ := by
  let I := Icc a b
  let J := Icc c d
  let q := iteratedDerivWithin 3 f I ∘ fi
  let p := derivWithin f I ∘ fi
  let s := iteratedDerivWithin 2 f I ∘ fi
  have hfi1 : ContDiffOn ℝ 1 fi J := h.contDiffOn_inv.of_le (by norm_num)
  have hdf : ContDiffOn ℝ 2 (derivWithin f I) I := h.contDiffOn.derivWithin h.uniqueDiffOn (by norm_num)
  have hp : ContDiffOn ℝ 1 p J :=
    (hdf.of_le (by norm_num)).comp hfi1 h.mapsTo_inv
  have hs : ContDiffOn ℝ 1 s J :=
    ((contDiffOn_nat_succ_iff_contDiffOn_one_iteratedDerivWithin h.uniqueDiffOn).mp h.contDiffOn).2.comp
      hfi1 h.mapsTo_inv
  have hp0 : ∀ x ∈ J, p x ≠ 0 := fun x hx => (h.derivWithin_pos (by norm_num) (h.mapsTo_inv hx)).ne'
  have hP : ContDiffOn ℝ 1 (fun x => -(p x)⁻¹^4) J := (hp.inv hp0).pow 4 |>.neg
  have hS : ContDiffOn ℝ 1 (fun x => 3*s x^2*(p x)⁻¹^5) J :=
    (contDiffOn_const.mul (hs.pow 2)).mul ((hp.inv hp0).pow 5)
  obtain ⟨C,hC,hslopes⟩ := Gauge3.ctxGc_compact_slopes h.symm
  have hq : holderSemi1 β J q < ⊤ := ctxGc_holder_comp_finite hβ.1 (inv_nonneg.mpr hC.le)
    h.mapsTo_inv (Gauge3.ctxGc_G_lipschitz h.symm (fun x hx => (hslopes x hx).2)) hF
  have hqc : ContinuousOn q J :=
    (h.contDiffOn.continuousOn_iteratedDerivWithin (by norm_num) h.uniqueDiffOn).comp
      hfi1.continuousOn h.mapsTo_inv
  have hprod := ctxGc_holder_mul_finite isCompact_Icc hqc hP.continuousOn hq
    (ctxGc_c1_holder_finite hcd hβ.2 hP)
  have hsum := ctxGc_holder_add_finite hprod (ctxGc_c1_holder_finite hcd hβ.2 hS)
  have he : EqOn (iteratedDerivWithin 3 fi J)
      (fun x => q x*(-(p x)⁻¹^4)+3*s x^2*(p x)⁻¹^5) J := by
    intro x hx
    have hf := (Inv.gtCtInvp_inverseDerivativeFormulas h (fi x) (h.mapsTo_inv hx)).2
    rw [h.rightInvOn hx] at hf
    dsimp [q,p,s,Function.comp_def]
    rw [hf]
    ring
  have hcongr : holderSemi1 β J (iteratedDerivWithin 3 fi J) =
      holderSemi1 β J (fun x => q x*(-(p x)⁻¹^4)+3*s x^2*(p x)⁻¹^5) := by
    unfold holderSemi1
    apply iSup_congr
    intro x
    apply iSup_congr
    intro hx
    apply iSup_congr
    intro y
    apply iSup_congr
    intro hy
    rw [he hx,he hy]
  rw [hcongr]
  exact hsum

end CriticalCollapse.Cext206
