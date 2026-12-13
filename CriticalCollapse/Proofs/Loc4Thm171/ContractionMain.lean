module

public import CriticalCollapse.Proofs.Loc4Thm171.Iteration
public import CriticalCollapse.Proofs.Loc4Thm171.Contraction

@[expose] public section
namespace CriticalCollapse.Loc4Thm171
open Set Filter Topology Abel Loc4 Loc4b GtCt14 Loc4Tame157 Loc4Inv163 Flat

/-- Graph node LOC4-THM#contraction, contract v2 :
the high-order iterates contract in the exact sum seminorm, are Cauchy in
C³×C²×C² and converge to the unique fixed point in B(M). No regularity of the
limit beyond the low-order completeness theorem is used. -/
theorem loc4Thm_contraction {m : ℕ} (hm : 2 ≤ m) {Λ t₀ δ : ℝ} {F : ℝ → ℝ} {κ : ℕ → ℝ}
    (hΛ : Λ < 0) (hδ : 0 < δ) (hF : ContDiffOn ℝ (m + 1 : ℕ) F (Icc t₀ (t₀ + δ)))
    (hκmono : ∀ i j, 2 ≤ i → i ≤ j → j ≤ m + 1 → κ i ≤ κ j)
    (hκ : ∀ j, 2 ≤ j → j ≤ m + 1 → max 1 (flatIntervalCmNorm t₀ δ j F).toReal ≤ κ j)
    (hδm : δ ≤ deltaM delta14 Λ κ m) :
    (∀ n, (gtCt14Map Λ t₀ δ F)^[n] (X0 Λ F t₀ δ) ∈ highOrderBall Λ t₀ δ κ F (m + 1)) ∧
    (∀ n, topTripleDistance (deltaJ t₀ δ)
      ((gtCt14Map Λ t₀ δ F)^[n + 2] (X0 Λ F t₀ δ))
      ((gtCt14Map Λ t₀ δ F)^[n + 1] (X0 Λ F t₀ δ)) ≤
      topTripleDistance (deltaJ t₀ δ)
        ((gtCt14Map Λ t₀ δ F)^[n + 1] (X0 Λ F t₀ δ))
        ((gtCt14Map Λ t₀ δ F)^[n] (X0 Λ F t₀ δ)) / 2) ∧
    (UniformJetCauchy 3 (deltaJ t₀ δ) (fun n => ((gtCt14Map Λ t₀ δ F)^[n] (X0 Λ F t₀ δ)).1) ∧
      UniformJetCauchy 2 (deltaJ t₀ δ) (fun n => ((gtCt14Map Λ t₀ δ F)^[n] (X0 Λ F t₀ δ)).2.1) ∧
      UniformJetCauchy 2 (deltaJ t₀ δ) (fun n => ((gtCt14Map Λ t₀ δ F)^[n] (X0 Λ F t₀ δ)).2.2)) ∧
    ∃ Sigma ∈ gtCt14Ball Λ t₀ δ F (bigM Λ κ),
      TripleJetLimit (deltaJ t₀ δ) (fun n => (gtCt14Map Λ t₀ δ F)^[n] (X0 Λ F t₀ δ)) Sigma ∧
      (EqOn Sigma.1 (gtCt14Map Λ t₀ δ F Sigma).1 (deltaJ t₀ δ) ∧
        EqOn Sigma.2.1 (gtCt14Map Λ t₀ δ F Sigma).2.1 (deltaJ t₀ δ) ∧
        EqOn Sigma.2.2 (gtCt14Map Λ t₀ δ F Sigma).2.2 (deltaJ t₀ δ)) ∧
      Sigma ∈ classUJ Λ F t₀ δ ∧
      (∀ Y ∈ gtCt14Ball Λ t₀ δ F (bigM Λ κ),
        (EqOn Y.1 (gtCt14Map Λ t₀ δ F Y).1 (deltaJ t₀ δ) ∧
          EqOn Y.2.1 (gtCt14Map Λ t₀ δ F Y).2.1 (deltaJ t₀ δ) ∧
          EqOn Y.2.2 (gtCt14Map Λ t₀ δ F Y).2.2 (deltaJ t₀ δ)) →
        EqOn Y.1 Sigma.1 (deltaJ t₀ δ) ∧ EqOn Y.2.1 Sigma.2.1 (deltaJ t₀ δ) ∧ EqOn Y.2.2 Sigma.2.2 (deltaJ t₀ δ)) := by
  obtain ⟨hmem, hcauchy, Sigma, hSigma, hlim, hfix⟩ := loc4Thm_convergence hm hΛ hδ hF hκmono hκ hδm
  have hF2 : ContDiffOn ℝ 2 F (Icc t₀ (t₀ + δ)) := hF.of_le (by exact_mod_cast (by omega : 2 ≤ m + 1))
  have hk2 : fC2Norm t₀ δ F ≤ κ 2 := (le_max_right _ _).trans (hκ 2 le_rfl (by omega))
  have hM : 4 * (1 + |Λ| + fC2Norm t₀ δ F ^ 2) ≤ bigM Λ κ := by
    have := fC2Norm_nonneg t₀ δ F
    unfold bigM
    nlinarith
  have h4 : 4 ≤ bigM Λ κ := by unfold bigM; nlinarith [abs_nonneg Λ, sq_nonneg (κ 2)]
  have h14 : δ ≤ delta14 (bigM Λ κ) :=
    hδm.trans ((deltaUpTo_le delta14 Λ κ (m + 1)).1.trans
      ((min_le_right _ _).trans (min_le_left _ _)))
  have hdM := (delta14_properties h4 h14).2.1
  have hmd := (ball_small_parameters (F := F) (Λ := Λ) (t₀ := t₀) hδ hdM hM).2.2.2
  have hclass := gtCt14_fixedPoint_mem_classUJ hδ hF2 hSigma.1.1 hSigma.1.2.1 hSigma.1.2.2
    (gtCt14Ball_Rpos hδ hmd hSigma) hfix
  refine ⟨hmem, ?_, hcauchy, Sigma, hSigma, hlim, hfix, hclass, ?_⟩
  · intro n
    have ht := loc4Thm_mapContraction hδ h14 hF2 hM (hmem (n + 1)).1 (hmem n).1
    simpa only [Function.iterate_succ_apply'] using ht
  · intro Y hY hYfix
    exact gtCt14_uniqueness hδ
      (gtCt14_fixedPoint_mem_classUJ hδ hF2 hY.1.1 hY.1.2.1 hY.1.2.2
        (gtCt14Ball_Rpos hδ hmd hY) hYfix) hclass

end CriticalCollapse.Loc4Thm171
