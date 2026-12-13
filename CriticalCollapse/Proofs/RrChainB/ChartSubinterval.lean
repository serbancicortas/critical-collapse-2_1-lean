module

public import CriticalCollapse.Proofs.RrChainB.ChartInverse

@[expose] public section
namespace CriticalCollapse.RrChainB
open Set DoubleNull

/-- Graph node RR-F1-CH-DEF (RR-F1-DOWNSTREAM section 3.4): the
fixed source normalization is retained on every smooth subinterval.
The regularity gain and inverse follow from the actual chart Jacobian. -/
theorem rrF1ChDef_subintervalDiffeomorphism {H F : ℝ → ℝ} {a b : ℝ}
    (hab : a < b) (m : ℕ) (hH : ContDiffOn ℝ m H (Icc a b))
    (hF : ∀ x ∈ Icc a b, HasDerivWithinAt F (Real.exp (H x)) (Icc a b) x) :
    IsIncrDiffeoOn (m+1) F (Function.invFunOn F (Icc a b))
      (Icc a b) (Icc (F a) (F b)) := by
  have hC : ContDiffOn ℝ (m+1 : ℕ) F (Icc a b) := by
    rw [show ((m+1 : ℕ) : WithTop ℕ∞) = (m : WithTop ℕ∞)+1 by norm_cast,
      contDiffOn_succ_iff_derivWithin (uniqueDiffOn_Icc hab)]
    refine ⟨fun x hx => (hF x hx).differentiableWithinAt,by simp,?_⟩
    exact hH.exp.congr (fun x hx => (hF x hx).derivWithin (uniqueDiffOn_Icc hab x hx))
  have hd := Model2.isIncrDiffeoOn_of_contDiffOn_derivWithin_pos ordConnected_Icc
    (show (Icc a b).Nontrivial from ⟨a,⟨le_rfl,hab.le⟩,b,⟨hab.le,le_rfl⟩,hab.ne⟩)
    hC (by omega) (fun x hx => by
      rw [(hF x hx).derivWithin (uniqueDiffOn_Icc hab x hx)]
      exact Real.exp_pos _)
  have him := hC.continuousOn.image_Icc_of_monotoneOn hab.le hd.strictMonoOn.monotoneOn
  rwa [him] at hd

/-- Graph node RR-F1-CH-DEF (RR-F1-DOWNSTREAM (3.2)): first
derivative conversion for the same normalized chart on a subinterval. -/
theorem rrF1ChDef_subintervalPullbackFirst {H F f g : ℝ → ℝ} {a b x : ℝ}
    {K : Set ℝ} (hab : a < b) (hx : x ∈ Icc a b)
    (hF : HasDerivWithinAt F (Real.exp (H x)) (Icc a b) x)
    (hmap : MapsTo F (Icc a b) K)
    (hg : DifferentiableWithinAt ℝ g K (F x))
    (hdata : ∀ y ∈ Icc a b, g (F y) = f y) :
    derivWithin g K (F x) = hatDerivative H (Icc a b) f x := by
  have hdF := hF.derivWithin (uniqueDiffOn_Icc hab x hx)
  have heq : EqOn (g ∘ F) f (Icc a b) := hdata
  have hcomp := derivWithin_congr heq (hdata x hx)
  have HH := BondiConv2.radialFirst hg hF.differentiableWithinAt hmap
    (show derivWithin F (Icc a b) x ≠ 0 by rw [hdF]; exact Real.exp_ne_zero _)
  rw [hcomp,hdF] at HH
  rw [HH]
  unfold hatDerivative
  rw [Real.exp_neg]
  ring

/-- Graph node RR-F1-CH-DEF (RR-F1-DOWNSTREAM (3.2)): full actual
third-jet conversion on either smooth side, using the constructed inverse
of the SAME chart F, without changing its source normalization. The
transformed field's C3 regularity is derived rather than assumed. -/
theorem rrF1ChDef_subintervalThird {H F f : ℝ → ℝ} {a b x : ℝ}
    (hab : a < b) (hH : ContDiffOn ℝ 2 H (Icc a b))
    (hF : ∀ y ∈ Icc a b, HasDerivWithinAt F (Real.exp (H y)) (Icc a b) y)
    (hf : ContDiffOn ℝ 3 f (Icc a b)) (hx : x ∈ Icc a b) :
    let fi := Function.invFunOn F (Icc a b)
    let K := Icc (F a) (F b)
    ContDiffOn ℝ 3 (f ∘ fi) K ∧
    iteratedDerivWithin 3 (f ∘ fi) K (F x) =
      Real.exp (-3*H x)*(iteratedDerivWithin 3 f (Icc a b) x-
        3*derivWithin H (Icc a b) x*iteratedDerivWithin 2 f (Icc a b) x+
        (2*(derivWithin H (Icc a b) x)^2-iteratedDerivWithin 2 H (Icc a b) x)*
          derivWithin f (Icc a b) x) := by
  intro fi K
  have hd := rrF1ChDef_subintervalDiffeomorphism hab 2 hH hF
  have hg : ContDiffOn ℝ 3 (f ∘ fi) K := hf.comp hd.contDiffOn_inv hd.mapsTo_inv
  have hg1 : ContDiffOn ℝ 2 (derivWithin (f ∘ fi) K) K := hg.derivWithin hd.uniqueDiffOn' (by norm_num)
  have hg2 : ContDiffOn ℝ 1 (derivWithin (derivWithin (f ∘ fi) K) K) K :=
    hg1.derivWithin hd.uniqueDiffOn' (by norm_num)
  have hdata : ∀ y ∈ Icc a b, (f ∘ fi) (F y) = f y :=
    fun y hy => congrArg f (hd.leftInvOn hy)
  have hdata1 : ∀ y ∈ Icc a b,
      derivWithin (f ∘ fi) K (F y) = hatDerivative H (Icc a b) f y := by
    intro y hy
    exact rrF1ChDef_subintervalPullbackFirst hab hy (hF y hy) hd.mapsTo
      (hg.differentiableOn (by norm_num) _ (hd.mapsTo hy)) hdata
  have hdata2 : ∀ y ∈ Icc a b,
      derivWithin (derivWithin (f ∘ fi) K) K (F y) =
        hatDerivative H (Icc a b) (hatDerivative H (Icc a b) f) y := by
    intro y hy
    exact rrF1ChDef_subintervalPullbackFirst hab hy (hF y hy) hd.mapsTo
      (hg1.differentiableOn (by norm_num) _ (hd.mapsTo hy)) hdata1
  have HH := rrF1ChDef_subintervalPullbackFirst hab hx (hF x hx) hd.mapsTo
    (hg2.differentiableOn (by norm_num) _ (hd.mapsTo hx)) hdata2
  rw [rrF1ChDef_third (uniqueDiffOn_Icc hab) hH hf hx] at HH
  refine ⟨hg,?_⟩
  simpa only [iteratedDerivWithin_succ,iteratedDerivWithin_zero] using HH

end CriticalCollapse.RrChainB
