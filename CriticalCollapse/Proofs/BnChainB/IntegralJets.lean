module

public import CriticalCollapse.Proofs.XiOde.ApproxXiOde
public import CriticalCollapse.Proofs.Calc.PartialCalc
public import CriticalCollapse.Proofs.Energy2.EnergyIdentity

@[expose] public section
namespace CriticalCollapse.BnChainB
open Set Function

/-- Graph node BNCD-TU, differentiation of the actual characteristic
integral on a closed rectangle (BNCD-CLOSE §3.6). Reuses landed
one-sided differentiation under the integral. The source derivative
order is exactly k, including when k=2 supplies third scalar/lapse jets. -/
theorem bncdTU_integral_jet {D : Set (ℝ × ℝ)} (hD : UniqueDiffOn ℝ D)
    {a b c d : ℝ} (hab : a ≤ b) (hcd : c < d)
    (hsub : Icc a b ×ˢ Icc c d ⊆ D) (k : ℕ) {F : ℝ × ℝ → ℝ}
    (hF : ContDiffOn ℝ k F D) :
    ∀ ξ ∈ Icc c d,
      iteratedDerivWithin k (fun y => ∫ s in a..b, F (s,y)) (Icc c d) ξ =
        ∫ s in a..b, ((partialV D)^[k] F) (s,ξ) := by
  have hQ := hD
  induction k generalizing F with
  | zero => intro ξ hξ; rfl
  | succ k ih =>
    have hF1 : ContDiffOn ℝ 1 F D :=
      hF.of_le (by exact_mod_cast (show 1 ≤ k+1 by omega))
    have hPV : ContDiffOn ℝ k (partialV D F) D := Calc.contDiffOn_partialV hQ hF
    have hPV0 : ContinuousOn (partialV D F) D := hPV.continuousOn
    have hswap : MapsTo Prod.swap (Icc c d ×ˢ Icc a b) D :=
      fun p hp => hsub ⟨hp.2,hp.1⟩
    have hder : EqOn
        (derivWithin (fun y => ∫ s in a..b, F (s,y)) (Icc c d))
        (fun y => ∫ s in a..b, partialV D F (s,y)) (Icc c d) := by
      intro ξ hξ
      apply HasDerivWithinAt.derivWithin _ (uniqueDiffOn_Icc hcd ξ hξ)
      apply XiOde.hasDerivWithinAt_integral_rectangle
        (F := fun y s => F (s,y))
        (F' := fun y s => partialV D F (s,y)) hcd.le hab hξ
        (hF1.continuousOn.comp continuous_swap.continuousOn hswap)
        (hPV0.comp continuous_swap.continuousOn hswap)
      intro y hy s hs
      have hl : HasDerivWithinAt (fun z : ℝ => (s,z)) ((0 : ℝ),1) (Icc c d) y :=
        (hasDerivWithinAt_const y _ s).prodMk (hasDerivWithinAt_id y _)
      exact (hF1.differentiableOn (by norm_num) (s,y) (hsub ⟨hs,hy⟩)).hasFDerivWithinAt.comp_hasDerivWithinAt
        y hl (fun z hz => hsub ⟨hs,hz⟩)
    intro ξ hξ
    rw [iteratedDerivWithin_succ',iteratedDerivWithin_congr hder hξ,ih hPV ξ hξ]
    simp only [Function.iterate_succ_apply]

/-- Graph node BNCD-TU, slice identification (BNCD-CLOSE §3.6).
Within-interval xi jets on a contained outgoing ray are the frozen
full-domain outgoing partials, at exactly the available order. -/
theorem bncdTU_slice_jet {D : Set (ℝ × ℝ)} (hD : UniqueDiffOn ℝ D)
    {I : Set ℝ} (hI : UniqueDiffOn ℝ I) (u : ℝ)
    (hm : ∀ ξ ∈ I, (u,ξ) ∈ D) (k : ℕ) {F : ℝ × ℝ → ℝ}
    (hF : ContDiffOn ℝ k F D) :
    ∀ ξ ∈ I, iteratedDerivWithin k (fun y => F (u,y)) I ξ =
      ((partialV D)^[k] F) (u,ξ) := by
  induction k with
  | zero => intro ξ hξ; rfl
  | succ k ih =>
    have hFk : ContDiffOn ℝ k F D := hF.of_le (by exact_mod_cast Nat.le_succ k)
    have hjet1 : ContDiffOn ℝ 1 ((partialV D)^[k] F) D :=
      Calc.contDiffOn_iterate_partialV hD k 1 (by simpa only [Nat.add_comm] using hF)
    intro ξ hξ
    rw [iteratedDerivWithin_succ,derivWithin_congr (ih hFk) (ih hFk ξ hξ),
      Function.iterate_succ_apply']
    have hl : HasDerivWithinAt (fun y : ℝ => (u,y)) ((0 : ℝ),1) I ξ :=
      (hasDerivWithinAt_const ξ _ u).prodMk (hasDerivWithinAt_id ξ _)
    exact ((hjet1.differentiableOn (by norm_num) _ (hm ξ hξ)).hasFDerivWithinAt.comp_hasDerivWithinAt
      ξ hl hm).derivWithin (hI ξ hξ)

/-- Graph node BNCD-TU, commuted integral transport through third order
(BNCD-CLOSE §3.6). The equation is differentiated twice in its integral
form. The source F is only C3 and the source term H is C2, so no fourth
F derivative is used, even at the one-sided rectangle boundaries. -/
theorem bncdTU_commuted_integrals {D : Set (ℝ × ℝ)} (hD : UniqueDiffOn ℝ D)
    {a b c d : ℝ} (hab : a ≤ b) (hcd : c < d)
    (hsub : Icc a b ×ˢ Icc c d ⊆ D) {F H : ℝ × ℝ → ℝ}
    (hF : ContDiffOn ℝ 3 F D) (hH : ContDiffOn ℝ 2 H D)
    (heq : EqOn (partialU D (partialV D F)) H D) :
    ∀ k : ℕ, 1 ≤ k → k ≤ 3 → ∀ ξ ∈ Icc c d,
      ((partialV D)^[k] F) (a,ξ) = ((partialV D)^[k] F) (b,ξ)-
        ∫ s in a..b, ((partialV D)^[k-1] H) (s,ξ) := by
  have hV : ContDiffOn ℝ 2 (partialV D F) D := Calc.contDiffOn_partialV hD hF
  have hVa : ContDiffOn ℝ 2 (fun ξ => partialV D F (a,ξ)) (Icc c d) :=
    hV.comp (contDiffOn_const.prodMk contDiffOn_id)
      (fun ξ hξ => hsub ⟨⟨le_rfl,hab⟩,hξ⟩)
  have hVb : ContDiffOn ℝ 2 (fun ξ => partialV D F (b,ξ)) (Icc c d) :=
    hV.comp (contDiffOn_const.prodMk contDiffOn_id)
      (fun ξ hξ => hsub ⟨⟨hab,le_rfl⟩,hξ⟩)
  have hfirst : ∀ ξ ∈ Icc c d,
      (∫ s in a..b, H (s,ξ)) = partialV D F (b,ξ)-partialV D F (a,ξ) := by
    intro ξ hξ
    have hseg : ∀ s ∈ uIcc a b, (s,ξ) ∈ D := by
      rw [uIcc_of_le hab]
      exact fun s hs => hsub ⟨hs,hξ⟩
    have hi := Energy2.integral_partialU_segment hD (hV.of_le (by norm_num)) hseg
    have he : (∫ s in a..b, partialU D (partialV D F) (s,ξ)) = ∫ s in a..b, H (s,ξ) := by
      apply intervalIntegral.integral_congr
      intro s hs
      exact heq (hseg s hs)
    rwa [he] at hi
  have hInt : ContDiffOn ℝ 2 (fun ξ => ∫ s in a..b, H (s,ξ)) (Icc c d) :=
    (hVb.sub hVa).congr (fun ξ hξ => hfirst ξ hξ)
  have hEq : EqOn (fun ξ => partialV D F (a,ξ))
      (fun ξ => partialV D F (b,ξ)-(∫ s in a..b, H (s,ξ))) (Icc c d) := by
    intro ξ hξ
    linarith [hfirst ξ hξ]
  intro k hk1 hk3 ξ hξ
  let j := k-1
  have hj : j ≤ 2 := by dsimp [j]; omega
  have he := iteratedDerivWithin_congr hEq (n := j) hξ
  rw [show (fun ξ => partialV D F (b,ξ)-(∫ s in a..b, H (s,ξ))) =
    (fun ξ => partialV D F (b,ξ))-(fun ξ => ∫ s in a..b, H (s,ξ)) from rfl,
    iteratedDerivWithin_sub hξ (uniqueDiffOn_Icc hcd)
    ((hVb.of_le (by exact_mod_cast hj)) ξ hξ)
    ((hInt.of_le (by exact_mod_cast hj)) ξ hξ)] at he
  have hVj : ContDiffOn ℝ j (partialV D F) D := hV.of_le (by exact_mod_cast hj)
  rw [bncdTU_slice_jet hD (uniqueDiffOn_Icc hcd) a
      (fun y hy => hsub ⟨⟨le_rfl,hab⟩,hy⟩) j hVj ξ hξ,
    bncdTU_slice_jet hD (uniqueDiffOn_Icc hcd) b
      (fun y hy => hsub ⟨⟨hab,le_rfl⟩,hy⟩) j hVj ξ hξ,
    bncdTU_integral_jet hD hab hcd hsub j (hH.of_le (by exact_mod_cast hj)) ξ hξ] at he
  have hk : j.succ=k := by dsimp [j]; omega
  simpa only [← Function.iterate_succ_apply, hk, j] using he

end CriticalCollapse.BnChainB
