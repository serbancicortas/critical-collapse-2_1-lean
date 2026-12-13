module

public import CriticalCollapse.Proofs.CextO2.HolderBridge
public import CriticalCollapse.Proofs.CtxHol2.HolderWords
public import CriticalCollapse.Proofs.ZClass.Z1Z2
public import CriticalCollapse.Proofs.GC3.C3xGC3

@[expose] public section
namespace CriticalCollapse.Cxt273
open Set CentreExt DoubleNull Loc4b ZClass
open scoped ENNReal

/-- Graph node C3-UPG#far-rectangle, coordinate transfer
: finite null-coordinate Holder top jets give finite
rho-t-coordinate Holder top jets on the same actual closed carrier. -/
theorem holderSize_pullback_finite {Q : Set (ℝ × ℝ)} {j : ℕ} {β : ℝ} {f : ℝ × ℝ → ℝ}
    (hQ : UniqueDiffOn ℝ Q) (hf : ContDiffOn ℝ j f Q) (hβ : 0 ≤ β ∧ β ≤ 1)
    (hh : c3xHolderDerivativeSize j β Q f < ⊤) :
    c3xHolderDerivativeSize j β (rhoTDomain Q) (pullbackRhoT f) < ⊤ := by
  let C := (c3xHolderDerivativeSize j β Q f).toReal
  have hpairs : ∀ d : Fin j → Bool, ∀ p ∈ Q, ∀ q ∈ Q,
      |((List.ofFn d).foldr (fun b g => pd Q b g) f) p-
        ((List.ofFn d).foldr (fun b g => pd Q b g) f) q| ≤ C*zDist p q^β := by
    intro d p hp q hq
    have hs : holderSemi β Q ((List.ofFn d).foldr (fun b g => pd Q b g) f) ≤
        c3xHolderDerivativeSize j β Q f := le_iSup (fun e : Fin j → Bool => holderSemi β Q ((List.ofFn e).foldr (fun b g => pd Q b g) f)) d
    exact (abs_sub_le_holderSemi (hs.trans_lt hh).ne hp hq).trans
      (mul_le_mul_of_nonneg_right (ENNReal.toReal_mono hh.ne hs) (Real.rpow_nonneg (zDist_nonneg _ _) _))
  exact (CtxHol.ctxHol_holderSize_of_null_pairs hQ j hf ENNReal.toReal_nonneg hβ.1 hβ.2 hpairs).trans_lt
    ENNReal.ofReal_lt_top

/-- Graph node C3-UPG#cover, far weighted term:
on a compact carrier, finite alpha Holder top jets imply finite combined
weighted alpha/beta top jets. The radial weight and diameter are bounded
by compactness, as in the source far-rectangle clause. -/
theorem weightedSize_of_holder_finite {Q : Set (ℝ × ℝ)} {j : ℕ} {α : ℝ} {f : ℝ × ℝ → ℝ}
    (hcpt : IsCompact Q)
    (hh : c3xHolderDerivativeSize j α Q f < ⊤) : c3xWeightedDerivativeSize j α Q f < ⊤ := by
  obtain ⟨d,hd⟩ := GC3.exists_zDist_le_of_compact hcpt
  unfold c3xWeightedDerivativeSize
  apply lt_top_iff_ne_top.mpr
  apply iSup_ne_top
  intro w
  have hw : holderSemi α Q ((List.ofFn w).foldr (fun b g => pd Q b g) f) < ⊤ :=
    (le_iSup (fun v : Fin j → Bool => holderSemi α Q ((List.ofFn v).foldr (fun b g => pd Q b g) f)) w).trans_lt hh
  have hh' := CextO2.zSemi_le_holderSemi (α := α) (f := (List.ofFn w).foldr (fun b g => pd Q b g) f)
    (fun x hx y hy => (hd x hx y hy).1)
    (fun x hx => (le_abs_self _).trans (hd x hx x hx).2)
  exact ne_of_lt (hh'.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hw))

end CriticalCollapse.Cxt273
