module

public import Mathlib
public import CriticalCollapse.Proofs.BondiConv2.Radial

@[expose] public section
namespace CriticalCollapse.RrChainB
open Set MeasureTheory

/-- RR-F1-DOWNSTREAM §3.4: the outgoing coordinate with prescribed
Jacobian exp(H) and normalization Vhat(Vend)=Vend. -/
noncomputable def renormalizedV (H : ℝ → ℝ) (Vend V : ℝ) : ℝ :=
  Vend + ∫ t in Vend..V, Real.exp (H t)

/-- RR-F1-DOWNSTREAM (3.2): the outgoing derivative pulled back to the
original interval is exp(-H) times its within-interval derivative. -/
noncomputable def hatDerivative (H : ℝ → ℝ) (S : Set ℝ) (f : ℝ → ℝ) (V : ℝ) : ℝ :=
  Real.exp (-H V)*derivWithin f S V

/-- Graph node RR-F1-CH-DEF (RR-F1-DOWNSTREAM §3.4): the source
normalization is satisfied by the integral-defined chart. -/
theorem rrF1ChDef_normalization (H : ℝ → ℝ) (Vend : ℝ) :
    renormalizedV H Vend Vend = Vend := by simp [renormalizedV]

/-- Graph node RR-F1-CH-DEF (RR-F1-DOWNSTREAM §3.4(a)): the actual
integral-defined chart has its prescribed Jacobian on the closed interval. -/
theorem rrF1ChDef_hasDerivWithinAt {H : ℝ → ℝ} {a b V : ℝ}
    (hH : ContinuousOn H (Icc a b)) (hV : V ∈ Icc a b) :
    HasDerivWithinAt (renormalizedV H b) (Real.exp (H V)) (Icc a b) V := by
  have hc : ContinuousOn (fun t => Real.exp (H t)) (Icc a b) := Real.continuous_exp.comp_continuousOn hH
  have hi : IntervalIntegrable (fun t => Real.exp (H t)) volume b V := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_ge hV.2]
    exact hc.mono (Icc_subset_Icc hV.1 le_rfl)
  let : Fact (V ∈ Icc a b) := ⟨hV⟩
  exact (intervalIntegral.integral_hasDerivWithinAt_right hi
    (hc.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc V) (hc V hV)).const_add b

/-- Graph node RR-F1-CH-DEF (RR-F1-DOWNSTREAM §3.4(a)): a logarithmic
anomaly bound gives the source Jacobian interval with absolute constants. -/
theorem rrF1ChDef_jacobianBounds {x : ℝ} (hx : |x| ≤ Real.log 2) :
    (1/2 : ℝ) ≤ Real.exp x ∧ Real.exp x ≤ 2 := by
  have hi := (abs_le.mp hx).1
  have hs := (abs_le.mp hx).2
  constructor
  · have H := Real.exp_le_exp.mpr hi
    simpa [Real.exp_neg,Real.exp_log (by norm_num : (0 : ℝ) < 2)] using H
  · rw [← Real.exp_log (by norm_num : (0 : ℝ) < 2)]
    exact Real.exp_le_exp.mpr hs

/-- Graph node RR-F1-CH-DEF (RR-F1-DOWNSTREAM §3.4(a)): integration of
the Jacobian bounds preserves |Vhat| comparable to |V| on the first strip,
with the source normalization at the negative upper endpoint. -/
theorem rrF1ChDef_comparability {H : ℝ → ℝ} {a b V : ℝ}
    (hb : b ≤ 0) (hV : V ∈ Icc a b) (hH : ContinuousOn H (Icc a b))
    (hsmall : ∀ t ∈ Icc a b, |H t| ≤ Real.log 2) :
    (1/2 : ℝ)*|V| ≤ |renormalizedV H b V| ∧
      |renormalizedV H b V| ≤ 2*|V| := by
  have hc : ContinuousOn (fun t => Real.exp (H t)) (Icc V b) :=
    (Real.continuous_exp.comp_continuousOn hH).mono (Icc_subset_Icc hV.1 le_rfl)
  have hi : IntervalIntegrable (fun t => Real.exp (H t)) volume V b :=
    hc.intervalIntegrable_of_Icc hV.2
  have hlo := intervalIntegral.integral_mono_on hV.2
    (intervalIntegrable_const (c := (1/2 : ℝ))) hi
    (fun t ht => (rrF1ChDef_jacobianBounds (hsmall t ⟨hV.1.trans ht.1,ht.2⟩)).1)
  have hhi := intervalIntegral.integral_mono_on hV.2 hi
    (intervalIntegrable_const (c := (2 : ℝ)))
    (fun t ht => (rrF1ChDef_jacobianBounds (hsmall t ⟨hV.1.trans ht.1,ht.2⟩)).2)
  simp only [intervalIntegral.integral_const,smul_eq_mul] at hlo hhi
  have he : renormalizedV H b V = b-∫ t in V..b, Real.exp (H t) := by
    rw [renormalizedV,intervalIntegral.integral_symm]
    ring
  have hn : renormalizedV H b V ≤ 0 := by rw [he]; linarith only [hlo,hV.2,hb]
  rw [abs_of_nonpos hn,abs_of_nonpos (hV.2.trans hb),he]
  constructor <;> linarith only [hlo,hhi,hb]

/-- Graph node RR-F1-CH-DEF (RR-F1-DOWNSTREAM §3.4(c),(d)): the
lapse transformation has the exact logarithmic subtraction and leaves
the quotient gamma invariant, including vanishing radius derivatives. -/
theorem rrF1ChDef_lapse {O P H : ℝ} (hO : 0 < O) :
    Real.log (O*Real.exp (-H)) = Real.log O-H ∧
      (O*Real.exp (-H))/(Real.exp (-H)*P) = O/P := by
  constructor
  · rw [Real.log_mul hO.ne' (Real.exp_pos _).ne',Real.log_exp]
    ring
  · field_simp

/-- Graph node RR-F1-CH-DEF (RR-F1-DOWNSTREAM (3.2)): two repeated
outgoing derivatives give the exact renormalized second derivative. -/
theorem rrF1ChDef_second {S : Set ℝ} {H f : ℝ → ℝ}
    (hS : UniqueDiffOn ℝ S) (hH : ContDiffOn ℝ 1 H S) (hf : ContDiffOn ℝ 2 f S)
    {V : ℝ} (hV : V ∈ S) :
    hatDerivative H S (hatDerivative H S f) V =
      Real.exp (-2*H V)*(derivWithin (derivWithin f S) S V-
        derivWithin H S V*derivWithin f S V) := by
  have dH := hH.differentiableOn (by norm_num) V hV
  have df := (hf.derivWithin hS (by norm_num) : ContDiffOn ℝ 1 (derivWithin f S) S)
    |>.differentiableOn (by norm_num) V hV
  unfold hatDerivative
  rw [derivWithin_fun_mul (c := fun x => Real.exp (-H x)) (d := derivWithin f S) dH.neg.exp df,
    derivWithin_exp (f := fun x => -H x) dH.neg (hS V hV),
    derivWithin.fun_neg]
  have he : Real.exp (-2*H V) = Real.exp (-H V)*Real.exp (-H V) := by
    rw [← Real.exp_add]
    congr 1
    ring
  rw [he]
  ring

/-- Graph node RR-F1-CH-DEF (RR-F1-DOWNSTREAM §3.4(b)): C1 regularity
of H gives a C2 outgoing chart on the closed interval, including its seam. -/
theorem rrF1ChDef_C2 {H : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hH : ContDiffOn ℝ 1 H (Icc a b)) :
    ContDiffOn ℝ 2 (renormalizedV H b) (Icc a b) := by
  rw [show (2 : WithTop ℕ∞) = 1+1 by rfl]
  apply (contDiffOn_succ_iff_derivWithin (uniqueDiffOn_Icc hab)).2
  refine ⟨?_,by simp,?_⟩
  · intro V hV
    exact (rrF1ChDef_hasDerivWithinAt hH.continuousOn hV).differentiableWithinAt
  · apply (hH.exp).congr
    intro V hV
    exact ((rrF1ChDef_hasDerivWithinAt hH.continuousOn hV).derivWithin
      (uniqueDiffOn_Icc hab V hV))

/-- Graph node RR-F1-CH-DEF (RR-F1-DOWNSTREAM (3.2)): all terms of
the third outgoing derivative are retained, including both square and
second-derivative anomaly terms. This is within-domain calculus on one
smooth side of the seam. -/
theorem rrF1ChDef_third {S : Set ℝ} {H f : ℝ → ℝ}
    (hS : UniqueDiffOn ℝ S) (hH : ContDiffOn ℝ 2 H S) (hf : ContDiffOn ℝ 3 f S)
    {V : ℝ} (hV : V ∈ S) :
    hatDerivative H S (hatDerivative H S (hatDerivative H S f)) V =
      Real.exp (-3*H V)*(derivWithin (derivWithin (derivWithin f S) S) S V-
        3*derivWithin H S V*derivWithin (derivWithin f S) S V+
        (2*(derivWithin H S V)^2-derivWithin (derivWithin H S) S V)*derivWithin f S V) := by
  have eqn : EqOn (hatDerivative H S (hatDerivative H S f))
      (fun x => Real.exp (-2*H x)*(derivWithin (derivWithin f S) S x-
        derivWithin H S x*derivWithin f S x)) S := by
    intro x hx
    exact rrF1ChDef_second hS (hH.of_le (by norm_num)) (hf.of_le (by norm_num)) hx
  have dH := hH.differentiableOn (by norm_num) V hV
  have dH1 := (hH.derivWithin hS (by norm_num) : ContDiffOn ℝ 1 (derivWithin H S) S)
    |>.differentiableOn (by norm_num) V hV
  have df1 := (hf.derivWithin hS (by norm_num) : ContDiffOn ℝ 2 (derivWithin f S) S)
    |>.differentiableOn (by norm_num) V hV
  have hdf1 : ContDiffOn ℝ 2 (derivWithin f S) S := hf.derivWithin hS (by norm_num)
  have hdf2 : ContDiffOn ℝ 1 (derivWithin (derivWithin f S) S) S :=
    hdf1.derivWithin hS (by norm_num)
  have df2 := hdf2.differentiableOn (by norm_num) V hV
  change Real.exp (-H V)*derivWithin (hatDerivative H S (hatDerivative H S f)) S V = _
  rw [derivWithin_congr eqn (eqn hV),
    derivWithin_fun_mul (c := fun x => Real.exp (-2*H x))
      (d := fun x => derivWithin (derivWithin f S) S x-derivWithin H S x*derivWithin f S x)
      (dH.const_mul (-2)).exp (df2.sub (dH1.mul df1)),
    derivWithin_exp (f := fun x => -2*H x) (dH.const_mul (-2)) (hS V hV),
    derivWithin_const_mul (-2) dH,
    derivWithin_fun_sub (f := derivWithin (derivWithin f S) S)
      (g := fun x => derivWithin H S x*derivWithin f S x) df2 (dH1.mul df1),
    derivWithin_fun_mul dH1 df1]
  have he : Real.exp (-3*H V) = Real.exp (-H V)*Real.exp (-2*H V) := by
    rw [← Real.exp_add]
    congr 1
    ring
  rw [he]
  ring

/-- Graph node RR-F1-CH-DEF (RR-F1-DOWNSTREAM (3.2)): the weighted
source derivative is the actual derivative in the integral-defined new
chart. The equality of chart representations is the source pullback
relation, and derivatives retain their original source/image domains. -/
theorem rrF1ChDef_pullbackFirst {H f fhat : ℝ → ℝ} {a b V : ℝ} {J : Set ℝ}
    (hab : a < b) (hH : ContinuousOn H (Icc a b)) (hV : V ∈ Icc a b)
    (hmap : MapsTo (renormalizedV H b) (Icc a b) J)
    (hfhat : DifferentiableWithinAt ℝ fhat J (renormalizedV H b V))
    (hdata : ∀ x ∈ Icc a b, fhat (renormalizedV H b x) = f x) :
    derivWithin fhat J (renormalizedV H b V) = hatDerivative H (Icc a b) f V := by
  have hc := rrF1ChDef_hasDerivWithinAt hH hV
  have hv := hc.derivWithin (uniqueDiffOn_Icc hab V hV)
  have heq : EqOn (fhat ∘ renormalizedV H b) f (Icc a b) := hdata
  have hcomp := derivWithin_congr heq (hdata V hV)
  have H := BondiConv2.radialFirst hfhat hc.differentiableWithinAt hmap
    (show derivWithin (renormalizedV H b) (Icc a b) V ≠ 0 by rw [hv]; exact Real.exp_ne_zero _)
  rw [hcomp,hv] at H
  rw [H]
  unfold hatDerivative
  rw [Real.exp_neg]
  ring

/-- Graph node RR-F1-CH-DEF (RR-F1-DOWNSTREAM (3.2)): the complete
third-order conversion holds for actual derivatives of the transformed
field, not just for a formally iterated weighted operator. -/
theorem rrF1ChDef_pullbackThird {H f fhat : ℝ → ℝ} {a b V : ℝ} {J : Set ℝ}
    (hab : a < b) (hH : ContDiffOn ℝ 2 H (Icc a b)) (hf : ContDiffOn ℝ 3 f (Icc a b))
    (hJ : UniqueDiffOn ℝ J) (hfhat : ContDiffOn ℝ 3 fhat J) (hV : V ∈ Icc a b)
    (hmap : MapsTo (renormalizedV H b) (Icc a b) J)
    (hdata : ∀ x ∈ Icc a b, fhat (renormalizedV H b x) = f x) :
    iteratedDerivWithin 3 fhat J (renormalizedV H b V) =
      Real.exp (-3*H V)*(iteratedDerivWithin 3 f (Icc a b) V-
        3*derivWithin H (Icc a b) V*iteratedDerivWithin 2 f (Icc a b) V+
        (2*(derivWithin H (Icc a b) V)^2-iteratedDerivWithin 2 H (Icc a b) V)*
          derivWithin f (Icc a b) V) := by
  have hd1 : ContDiffOn ℝ 2 (derivWithin fhat J) J := hfhat.derivWithin hJ (by norm_num)
  have hd2 : ContDiffOn ℝ 1 (derivWithin (derivWithin fhat J) J) J := hd1.derivWithin hJ (by norm_num)
  have hdata1 : ∀ x ∈ Icc a b, derivWithin fhat J (renormalizedV H b x) =
      hatDerivative H (Icc a b) f x := by
    intro x hx
    exact rrF1ChDef_pullbackFirst hab hH.continuousOn hx hmap
      (hfhat.differentiableOn (by norm_num) _ (hmap hx)) hdata
  have hdata2 : ∀ x ∈ Icc a b, derivWithin (derivWithin fhat J) J (renormalizedV H b x) =
      hatDerivative H (Icc a b) (hatDerivative H (Icc a b) f) x := by
    intro x hx
    exact rrF1ChDef_pullbackFirst hab hH.continuousOn hx hmap
      (hd1.differentiableOn (by norm_num) _ (hmap hx)) hdata1
  have H := rrF1ChDef_pullbackFirst hab hH.continuousOn hV hmap
    (hd2.differentiableOn (by norm_num) _ (hmap hV)) hdata2
  rw [rrF1ChDef_third (uniqueDiffOn_Icc hab) hH hf hV] at H
  simpa only [show (3 : ℕ) = 2+1 by rfl,show (2 : ℕ) = 1+1 by rfl,
    iteratedDerivWithin_succ,iteratedDerivWithin_zero] using H

end CriticalCollapse.RrChainB
