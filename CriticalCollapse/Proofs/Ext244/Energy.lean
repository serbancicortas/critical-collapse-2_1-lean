module

public import CriticalCollapse.Proofs.Ext244.EnergyIntegral
public import CriticalCollapse.Proofs.DoubleNull.Calculus

@[expose] public section
namespace CriticalCollapse.Ext244
open Set MeasureTheory

/-- Graph node P:energy-estimate-dv-ext#energy-multiplier-argument
(source L2076–2085; STATEMENTS-S5-S6 L323–348): both energy estimates
for the source C1 classical wave solution with continuous mixed derivative.
The mixed derivative is the derivative within the horizontal source slice;
its continuity follows from the equation. The reverse mixed derivative is
proved by the landed within-domain Schwarz lemma. All first derivatives
are the frozen partialU/partialV on Q. The multiplier coefficient precedes
c, the rectangle, coefficients, scalar and point, and depends only on c0,C0. -/
theorem energyEstimateDvExt_energyMultiplierArgument
    (c₀ C₀ : ℝ) (hc : 0 < c₀) (hcC : c₀ ≤ C₀) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (c a b T : ℝ), a < b → b < 0 → 0 < T →
      ∀ (A B ψ F : ℝ × ℝ → ℝ),
      let Q := Icc a b ×ˢ Icc 0 T
      ContinuousOn A Q → ContinuousOn B Q → ContinuousOn F Q →
      ContDiffOn ℝ 1 ψ Q →
      (∀ p ∈ Q, DifferentiableWithinAt ℝ
        (fun x => partialV Q ψ (x,p.2)) (Icc a b) p.1) →
      (∀ p ∈ Q,
        -C₀/|p.1| ≤ A p ∧ A p ≤ -c₀/|p.1| ∧
        0 ≤ B p ∧ B p ≤ C₀*|p.1|^(c^2+1)) →
      (∀ p ∈ Q,
        2*derivWithin (fun x => partialV Q ψ (x,p.2)) (Icc a b) p.1+
          A p*partialV Q ψ p+B p*partialU Q ψ p = F p) →
      ∀ u ∈ Icc a b, ∀ V ∈ Icc 0 T,
      ((∫ y in 0..V, (partialV Q ψ (u,y))^2) +
        (∫ x in u..b, ∫ y in 0..V, |x|⁻¹*(partialV Q ψ (x,y))^2) ≤
        C*((∫ y in 0..V, (partialV Q ψ (b,y))^2) +
          ∫ x in u..b, ∫ y in 0..V,
            |x|^(2*c^2+3)*(partialU Q ψ (x,y))^2+|x| *F (x,y)^2)) ∧
      ((∫ x in u..b, |x| *(partialU Q ψ (x,V))^2) ≤
        C*((∫ x in u..b, |x| *(partialU Q ψ (x,0))^2) +
          ∫ x in u..b, ∫ y in 0..V,
            |partialU Q ψ (x,y)*partialV Q ψ (x,y)|+|x| *|F (x,y)*partialU Q ψ (x,y)|)) := by
  obtain ⟨C,hC,henergy⟩ := energyEstimates_of_characteristicDerivatives c₀ C₀ hc (hc.le.trans hcC)
  refine ⟨C,hC,?_⟩
  intro c a b T hab hb hT A B ψ F
  dsimp only
  intro hA hB hF hψ hmix hcoef heq
  let Q := Icc a b ×ˢ Icc 0 T
  let X := partialU Q ψ
  let Y := partialV Q ψ
  let H := fun p : ℝ × ℝ => derivWithin (fun x => Y (x,p.2)) (Icc a b) p.1
  have hQ : UniqueDiffOn ℝ Q := (uniqueDiffOn_Icc hab).prod (uniqueDiffOn_Icc hT)
  have hX : ContinuousOn X Q := (DoubleNull.contDiffOn_partialU (n := 0) (by simpa [Q] using hψ) hQ).continuousOn
  have hY : ContinuousOn Y Q := (DoubleNull.contDiffOn_partialV (n := 0) (by simpa [Q] using hψ) hQ).continuousOn
  have hH : ContinuousOn H Q := by
    apply ((hF.sub (hA.mul hY)).sub (hB.mul hX)).div_const 2 |>.congr
    intro p hp
    have hh := heq p hp
    dsimp only [H,X,Y,Q,Pi.sub_apply,Pi.mul_apply]
    linarith only [hh]
  have hYu (p : ℝ × ℝ) (hp : p ∈ Q) :
      HasDerivWithinAt (fun x => Y (x,p.2)) (H p) (Icc a b) p.1 :=
    (hmix p hp).hasDerivWithinAt
  have hXd (p : ℝ × ℝ) (hp : p ∈ Q) :
      HasDerivWithinAt (fun x => ψ (x,p.2)) (X p) (Icc a b) p.1 :=
    Calc.hasDerivWithinAt_slice_partialU hp.2 (hψ.differentiableOn one_ne_zero p hp)
  have hYd (p : ℝ × ℝ) (hp : p ∈ Q) :
      HasDerivWithinAt (fun y => ψ (p.1,y)) (Y p) (Icc 0 T) p.2 :=
    Calc.hasDerivWithinAt_slice_partialV hp.1 (hψ.differentiableOn one_ne_zero p hp)
  have hXv (p : ℝ × ℝ) (hp : p ∈ Q) :
      HasDerivWithinAt (fun y => X (p.1,y)) (H p) (Icc 0 T) p.2 := by
    have hm : MapsTo Prod.swap (Icc 0 T ×ˢ Icc a b) Q := fun q hq => ⟨hq.2,hq.1⟩
    have hnt : (Icc a b).Nontrivial := ⟨a,left_mem_Icc.mpr hab.le,b,right_mem_Icc.mpr hab.le,hab.ne⟩
    have hs := Calc.b0Schwarz_mixedPartials ordConnected_Icc ordConnected_Icc hnt
      (hψ.continuousOn.comp continuous_swap.continuousOn hm)
      (hY.comp continuous_swap.continuousOn hm)
      (hX.comp continuous_swap.continuousOn hm)
      (hH.comp continuous_swap.continuousOn hm)
      (fun q hq => hYd q.swap (hm hq))
      (fun q hq => hXd q.swap (hm hq))
      (fun q hq => hYu q.swap (hm hq)) p.swap ⟨hp.2,hp.1⟩
    exact hs
  intro u hu V hV
  have hsub : Icc u b ×ˢ Icc 0 V ⊆ Q := fun p hp =>
    ⟨⟨hu.1.trans hp.1.1,hp.1.2⟩,⟨hp.2.1,hp.2.2.trans hV.2⟩⟩
  have hh := henergy (c^2+1) u b V hu.2 hb hV.1 A B X Y H F
    (hX.mono hsub) (hY.mono hsub) (hH.mono hsub) (hF.mono hsub)
    (fun p hp => (hYu p (hsub hp)).mono (Icc_subset_Icc hu.1 le_rfl))
    (fun p hp => (hXv p (hsub hp)).mono (Icc_subset_Icc le_rfl hV.2))
    (fun p hp => hcoef p (hsub hp)) (fun p hp => heq p (hsub hp))
  simpa only [X,Y,show 2*(c^2+1)+1 = 2*c^2+3 by ring] using hh

end CriticalCollapse.Ext244
