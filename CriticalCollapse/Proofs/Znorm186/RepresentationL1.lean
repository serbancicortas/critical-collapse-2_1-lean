module

public import CriticalCollapse.Proofs.Znorm186.OperatorsL1
public import CriticalCollapse.Proofs.Znorm186.CentreWords
public import CriticalCollapse.Proofs.Znorm186.SourcesL1
public import CriticalCollapse.Proofs.Znorm186.RadiusL1

@[expose] public section
namespace CriticalCollapse.Znorm186
open Set ZClass ReadyD179 CtxSmall3 CtxSmall CtxSmall2 SmallSet2 Loc4 Loc4b CentreExt DoubleNull DsS3
open Abel GtCt14 SideS2
open scoped ENNReal

/-- Graph nodes CTX-L1, C3X-H2:
within-domain derivative words preserve equality on the domain. -/
theorem foldr_pd_congr {D : Set (ℝ × ℝ)} {f g : ℝ × ℝ → ℝ}
    (h : EqOn f g D) (w : List Bool) :
    EqOn (w.foldr (fun b u => pd D b u) f) (w.foldr (fun b u => pd D b u) g) D := by
  induction w with
  | nil => exact h
  | cons b w ih => exact GC3.pd_congr ih b

/-- Graph nodes CTX-L1, CTX-MT2 (440–443):
the source's exact-order Z size is invariant under equality on the domain. -/
theorem weighted_size_congr {D : Set (ℝ × ℝ)} {f g : ℝ × ℝ → ℝ}
    (h : EqOn f g D) (n : ℕ) (α : ℝ) :
    c3xWeightedDerivativeSize n α D f = c3xWeightedDerivativeSize n α D g := by
  unfold c3xWeightedDerivativeSize
  exact iSup_congr fun w => C3Ab3Full.zSemi_congr (foldr_pd_congr h (List.ofFn w))

/-- Graph node CTX-L1: the full representation
estimate with the exact coefficient `750k⁵`, before absorption. -/
theorem ctxL1_representation_estimate {Λ t₀ δ α k z₁ : ℝ} {F : ℝ → ℝ}
    (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hα : 1/2 < α) (hα1 : α < 1)
    (hz₁ : 0 ≤ z₁) (hF : ContDiffOn ℝ 2 F (Icc t₀ (t₀+δ)))
    (hFH : holderSemi1 (α-1/2) (Icc t₀ (t₀+δ))
      (iteratedDerivWithin 1 F (Icc t₀ (t₀+δ))) < ⊤)
    {X : (ℝ × ℝ → ℝ) × (ℝ × ℝ → ℝ) × (ℝ × ℝ → ℝ)}
    (hX : X ∈ classUJ Λ F t₀ δ)
    (hκ : LowerOrderSizeBound Λ k (deltaJ t₀ δ)
      (fun p => Real.exp (X.2.1 p)) X.1 X.2.2 (loc4R t₀ δ X.1))
    (hz : levelOneSize α (deltaJ t₀ δ) X ≤ ENNReal.ofReal z₁) :
    levelOneSize α (deltaJ t₀ δ) X ≤
      ENNReal.ofReal (cA α) * holderSemi1 (α-1/2) (Icc t₀ (t₀+δ))
        (iteratedDerivWithin 1 F (Icc t₀ (t₀+δ))) +
      ENNReal.ofReal (750*k^5*δ^(1-(α-1/2))*(1+z₁)) := by
  let D := deltaJ t₀ δ
  let d := δ^(1-(α-1/2))
  let A := ENNReal.ofReal (cA α) * holderSemi1 (α-1/2) (Icc t₀ (t₀+δ))
    (iteratedDerivWithin 1 F (Icc t₀ (t₀+δ)))
  have hk := hκ.1
  have hk0 : 0 ≤ k := by linarith
  have hd : 0 ≤ d := Real.rpow_nonneg hδ.le _
  have hD := uniqueDiffOn_deltaJ t₀ hδ
  have nN := ctxL1_scalarSource_zNorm hδ hδ1 hα hα1 hz₁ hX hκ hz
  have nW := ctxL1_lapseSource_zNorm hδ hδ1 hα hα1 hz₁ hX hκ hz
  have nR := ctxL1_radiusSource_first_zNorm hδ hδ1 hα hα1 hz₁ hX hκ hz false
  have sR := ctxL1_radiusSource_zSemi hδ hδ1 hα hα1 hX hκ
  have hN : ContinuousOn (scalarSource t₀ δ X) D := (ctxRepr_scalarEquation hδ hX).1.continuousOn
  have hW : ContDiffOn ℝ 1 (lapseSource Λ t₀ δ X) D := by
    have hφv : ContDiffOn ℝ 1 (partialV D X.2.2) D := contDiffOn_dirD hD hX.2.2.1
    have hφu : ContDiffOn ℝ 1 (partialU D X.2.2) D := contDiffOn_dirD (e := (1,0)) hD hX.2.2.1
    exact ((hφv.pow 2).sub (hφu.pow 2)).add (contDiffOn_const.mul (hX.2.1.of_le (by norm_num)).exp)
  have hR : ContDiffOn ℝ 1 (radiusSource Λ X) D :=
    (contDiffOn_const.mul (hX.2.1.of_le (by norm_num)).exp).mul (hX.1.of_le (by norm_num))
  obtain ⟨rRep,wRep,φRep⟩ := ctxRepr hδ hX
  have rB := radius_second_semi hδ hδ1 hα hα1 hR (lt_of_le_of_lt nR ENNReal.ofReal_lt_top)
  rw [← weighted_size_congr rRep 2 α] at rB
  have wB := operator_first_semi hδ hδ1 hα hα1 false hW.continuousOn
    (lt_of_le_of_lt nW ENNReal.ofReal_lt_top)
  change c3xWeightedDerivativeSize 1 α D (sideD (lapseSource Λ t₀ δ X)) ≤ _ at wB
  rw [← weighted_size_congr wRep 1 α] at wB
  have sB := operator_first_semi hδ hδ1 hα hα1 true hN
    (lt_of_le_of_lt nN ENNReal.ofReal_lt_top)
  change c3xWeightedDerivativeSize 1 α D (sideS (scalarSource t₀ δ X)) ≤ _ at sB
  have hA := ((centreA_props hδ hF).1.of_le (show (1:WithTop ℕ∞) ≤ 2 by norm_num))
  have hS := (gtCtS3a_oneDerivative hN).1
  have φB : c3xWeightedDerivativeSize 1 α D X.2.2 ≤
      A + ENNReal.ofReal (9*d) * zNorm α D (scalarSource t₀ δ X) := by
    rw [weighted_size_congr φRep 1 α]
    apply weighted_one_le
    intro j
    change zSemi α D (pd D j (centreA F + sideS (scalarSource t₀ δ X))) ≤ _
    have he := GC3.pd_add hD (hA.differentiableOn one_ne_zero) (hS.differentiableOn one_ne_zero) j
    change EqOn (pd D j (centreA F + sideS (scalarSource t₀ δ X)))
      (fun p => pd D j (centreA F) p + pd D j (sideS (scalarSource t₀ δ X)) p) D at he
    rw [C3Ab3Full.zSemi_congr he]
    refine (zSemi_add_le α D _ _).trans (add_le_add ?_ ?_)
    · have ha := centreA_word_zSemi hδ hα hα1 (show 1 ≤ 3 by omega)
        (hF.of_le (by norm_num)) hFH [j] rfl
      cases j <;> exact ha
    · exact (ctxL1_firstSemi_le_size j).trans sB
  change c3xWeightedDerivativeSize 2 α D X.1 + c3xWeightedDerivativeSize 1 α D X.2.1 +
    c3xWeightedDerivativeSize 1 α D X.2.2 ≤ _
  refine (add_le_add (add_le_add rB wB) φB).trans ?_
  have hrBound : zSemi α D (radiusSource Λ X) + ENNReal.ofReal (9*d)*zNorm α D (partialV D (radiusSource Λ X)) ≤
      ENNReal.ofReal (12*k^4*d) + ENNReal.ofReal (9*d)*ENNReal.ofReal (64*k^5*(1+z₁)) := by
    exact add_le_add sR (mul_le_mul' le_rfl nR)
  refine (add_le_add (add_le_add hrBound (mul_le_mul' le_rfl nW))
    (add_le_add le_rfl (mul_le_mul' le_rfl nN))).trans ?_
  have heq : (ENNReal.ofReal (12*k^4*d) + ENNReal.ofReal (9*d)*ENNReal.ofReal (64*k^5*(1+z₁))) +
      ENNReal.ofReal (9*d)*ENNReal.ofReal (10*k^3*(1+z₁)) +
      (A+ENNReal.ofReal (9*d)*ENNReal.ofReal (8*k^3*(1+z₁))) =
      A + ENNReal.ofReal (12*k^4*d+9*d*(64*k^5*(1+z₁))+9*d*(10*k^3*(1+z₁))+9*d*(8*k^3*(1+z₁))) := by
    rw [ENNReal.ofReal_add (by positivity) (by positivity),
      ENNReal.ofReal_add (by positivity) (by positivity),
      ENNReal.ofReal_add (by positivity) (by positivity)]
    simp only [ENNReal.ofReal_mul (by positivity : 0 ≤ 9*d)]
    ring
  rw [heq]
  refine add_le_add le_rfl (ENNReal.ofReal_le_ofReal ?_)
  have h35 : k^3 ≤ k^5 := by
    calc k^3 ≤ k^3*k^2 := le_mul_of_one_le_right (by positivity) (by nlinarith [sq_nonneg (k-1)])
      _ = k^5 := by ring
  have h45 : k^4 ≤ k^5 := by
    calc k^4 ≤ k^4*k := le_mul_of_one_le_right (by positivity) hk
      _ = k^5 := by ring
  have h3 : d*(k^3*(1+z₁)) ≤ d*(k^5*(1+z₁)) := by gcongr
  have h4 : k^4*d ≤ k^5*d*(1+z₁) := by
    have h := mul_le_mul_of_nonneg_right h45 hd
    nlinarith [mul_nonneg (mul_nonneg (pow_nonneg hk0 5) hd) hz₁]
  nlinarith [mul_nonneg (mul_nonneg (pow_nonneg hk0 5) hd) (show 0 ≤ 1+z₁ by linarith)]

end CriticalCollapse.Znorm186
