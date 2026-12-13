module

public import CriticalCollapse.Proofs.RrChainB.Chart
public import CriticalCollapse.Proofs.Model2.DiffeoOf

@[expose] public section
namespace CriticalCollapse.RrChainB
open Set DoubleNull

/-- Graph node RR-F1-CH-DEF (RR-F1-DOWNSTREAM §3.4): the actual
integral chart gains one derivative on its closed source interval. This
also applies to each smooth side of the source seam. -/
theorem rrF1ChDef_Ck {H : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (m : ℕ) (hH : ContDiffOn ℝ m H (Icc a b)) :
    ContDiffOn ℝ (m+1 : ℕ) (renormalizedV H b) (Icc a b) := by
  rw [show ((m+1 : ℕ) : WithTop ℕ∞) = (m : WithTop ℕ∞)+1 by norm_cast,
    contDiffOn_succ_iff_derivWithin (uniqueDiffOn_Icc hab)]
  refine ⟨?_,by simp,?_⟩
  · intro x hx
    exact (rrF1ChDef_hasDerivWithinAt hH.continuousOn hx).differentiableWithinAt
  · apply hH.exp.congr
    intro x hx
    exact (rrF1ChDef_hasDerivWithinAt hH.continuousOn hx).derivWithin
      (uniqueDiffOn_Icc hab x hx)

/-- Graph node RR-F1-CH-DEF (RR-F1-DOWNSTREAM §3.4): the chart is
an increasing diffeomorphism onto its exact closed radial-coordinate
interval, with an actual inverse, including both endpoints. -/
theorem rrF1ChDef_diffeomorphism {H : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (m : ℕ) (hH : ContDiffOn ℝ m H (Icc a b)) :
    IsIncrDiffeoOn (m+1) (renormalizedV H b)
      (Function.invFunOn (renormalizedV H b) (Icc a b))
      (Icc a b) (Icc (renormalizedV H b a) b) := by
  have hd := Model2.isIncrDiffeoOn_of_contDiffOn_derivWithin_pos ordConnected_Icc
    (show (Icc a b).Nontrivial from ⟨a,⟨le_rfl,hab.le⟩,b,⟨hab.le,le_rfl⟩,hab.ne⟩)
    (rrF1ChDef_Ck hab m hH) (by omega)
    (fun x hx => by
      rw [(rrF1ChDef_hasDerivWithinAt hH.continuousOn hx).derivWithin
        (uniqueDiffOn_Icc hab x hx)]
      exact Real.exp_pos _)
  have himage := (rrF1ChDef_Ck hab m hH).continuousOn.image_Icc_of_monotoneOn
    hab.le hd.strictMonoOn.monotoneOn
  rw [rrF1ChDef_normalization] at himage
  rwa [himage] at hd

/-- Graph node RR-F1-CH-DEF (RR-F1-DOWNSTREAM §3.4(a),(e)): the
inverse's actual endpoint derivative is exp(-H) evaluated at the inverse
point. No inverse-function regularity assumption is introduced. -/
theorem rrF1ChDef_inverseDerivative {H : ℝ → ℝ} {a b y : ℝ} (hab : a < b)
    (hH : ContinuousOn H (Icc a b)) (hy : y ∈ Icc (renormalizedV H b a) b) :
    let fi := Function.invFunOn (renormalizedV H b) (Icc a b)
    derivWithin fi (Icc (renormalizedV H b a) b) y = Real.exp (-H (fi y)) := by
  intro fi
  have hH0 : ContDiffOn ℝ 0 H (Icc a b) := by simpa using hH
  have hd := rrF1ChDef_diffeomorphism hab 0 hH0
  rw [hd.derivWithin_inv_eq (by norm_num) hy,
    (rrF1ChDef_hasDerivWithinAt hH (hd.mapsTo_inv hy)).derivWithin
      (uniqueDiffOn_Icc hab _ (hd.mapsTo_inv hy)),Real.exp_neg]

/-- Graph node RR-F1-CH-DEF (RR-F1-DOWNSTREAM (3.2)): the full
third-order conversion holds for the source field composed with the
constructed inverse chart; its C3 regularity and pullback identity are
proved, rather than assumed for an independently supplied target field. -/
theorem rrF1ChDef_actualThird {H f : ℝ → ℝ} {a b V : ℝ}
    (hab : a < b) (hH : ContDiffOn ℝ 2 H (Icc a b))
    (hf : ContDiffOn ℝ 3 f (Icc a b)) (hV : V ∈ Icc a b) :
    let fi := Function.invFunOn (renormalizedV H b) (Icc a b)
    let J := Icc (renormalizedV H b a) b
    iteratedDerivWithin 3 (f ∘ fi) J (renormalizedV H b V) =
      Real.exp (-3*H V)*(derivWithin (derivWithin (derivWithin f (Icc a b)) (Icc a b)) (Icc a b) V-
        3*derivWithin H (Icc a b) V*derivWithin (derivWithin f (Icc a b)) (Icc a b) V+
        (2*(derivWithin H (Icc a b) V)^2-
          derivWithin (derivWithin H (Icc a b)) (Icc a b) V)*derivWithin f (Icc a b) V) := by
  intro fi J
  have hd := rrF1ChDef_diffeomorphism hab 2 hH
  have hfhat : ContDiffOn ℝ 3 (f ∘ fi) J := hf.comp hd.contDiffOn_inv hd.mapsTo_inv
  have hdata : ∀ x ∈ Icc a b, (f ∘ fi) (renormalizedV H b x) = f x := by
    intro x hx
    exact congrArg f (hd.leftInvOn hx)
  simpa only [show (3 : ℕ) = 2+1 by rfl,show (2 : ℕ) = 1+1 by rfl,
    iteratedDerivWithin_succ,iteratedDerivWithin_zero] using
    rrF1ChDef_pullbackThird hab hH hf hd.uniqueDiffOn' hfhat hV hd.mapsTo hdata

end CriticalCollapse.RrChainB
