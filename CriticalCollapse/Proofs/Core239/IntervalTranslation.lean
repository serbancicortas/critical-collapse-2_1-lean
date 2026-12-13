module

public import CriticalCollapse.Proofs.Core239.Constants

@[expose] public section
namespace CriticalCollapse.Core239
open Set YClass GtCt14 Flat
open scoped Pointwise ENNReal

/-- Graph node CTX-VC, arbitrary vertex:
translation identifies the source closed data intervals. -/
theorem interval_shift (s δ : ℝ) : s +ᵥ Icc (0 : ℝ) δ = Icc s (s + δ) := by
  change (fun x : ℝ => s + x) '' Icc 0 δ = _
  rw [image_const_add_Icc, add_zero]

/-- Graph node CTX-VC, arbitrary vertex:
every within-domain one-dimensional jet commutes with translation. -/
theorem interval_deriv_shift (s δ : ℝ) (F : ℝ → ℝ) (j : ℕ) (x : ℝ) :
    iteratedDerivWithin j (fun t => F (s + t)) (Icc 0 δ) x =
      iteratedDerivWithin j F (Icc s (s + δ)) (s + x) := by
  rw [iteratedDerivWithin_comp_const_add, interval_shift]

/-- Graph node CTX-VC, arbitrary vertex:
the source C² norm, and therefore its lower-order threshold, is
unchanged by translation of the vertex. -/
theorem fC2Norm_shift (s δ : ℝ) (F : ℝ → ℝ) :
    fC2Norm 0 δ (fun t => F (s + t)) = fC2Norm s δ F := by
  unfold fC2Norm
  congr 1
  unfold flatIntervalCmNorm flatIntervalOrderSemi
  simp only [zero_add]
  apply le_antisymm
  · refine iSup_le fun j => iSup_le fun x => iSup_le fun hx => ?_
    refine le_iSup_of_le j (le_iSup_of_le (s + x) (le_iSup_of_le ?_ ?_))
    · exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
    · rw [interval_deriv_shift]
  · refine iSup_le fun j => iSup_le fun x => iSup_le fun hx => ?_
    refine le_iSup_of_le j (le_iSup_of_le (x - s) (le_iSup_of_le ?_ ?_))
    · exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
    · rw [interval_deriv_shift, add_sub_cancel]

/-- Graph node CTX-VC, arbitrary vertex:
the normalized C²,β datum supplies the native interval C² and finite
Holder hypotheses, with exactly its original norm bound. -/
theorem intervalData_of_shift {β s δ : ℝ} {F : ℝ → ℝ}
    (hF : MemC2Holder β δ (fun t => F (s + t))) :
    ContDiffOn ℝ 2 F (Icc s (s + δ)) ∧
    ZClass.holderSemi1 β (Icc s (s + δ)) (iteratedDerivWithin 2 F (Icc s (s + δ))) ≤
      ENNReal.ofReal (holderSemi β δ (iteratedDerivWithin 2 (fun t => F (s + t)) (Icc 0 δ))) ∧
    fC2Norm s δ F ≤ ckNorm 2 δ (fun t => F (s + t)) := by
  have hback : MapsTo (fun x : ℝ => x - s) (Icc s (s + δ)) (Icc 0 δ) := by
    intro x hx
    exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hc := hF.1.comp (contDiffOn_id.sub contDiffOn_const) hback
  have hn : ContDiffOn ℝ 2 F (Icc s (s + δ)) := by
    convert hc using 1
    ext x
    simp
  refine ⟨hn, ?_, ?_⟩
  · unfold ZClass.holderSemi1
    refine iSup_le fun x => iSup_le fun hx => iSup_le fun y => iSup_le fun hy => iSup_le fun hxy => ?_
    apply ENNReal.ofReal_le_ofReal
    have hx' : x - s ∈ Icc (0 : ℝ) δ := hback hx
    have hy' : y - s ∈ Icc (0 : ℝ) δ := hback hy
    have hh := le_csSup hF.2 ⟨x - s, hx', y - s, hy', by exact sub_left_injective.ne hxy, rfl⟩
    simpa only [interval_deriv_shift, add_sub_cancel, sub_sub_sub_cancel_right, holderSemi] using! hh
  · rw [← fC2Norm_shift]
    exact Inv216.fC2Norm_le_ckNorm hF.1

end CriticalCollapse.Core239
