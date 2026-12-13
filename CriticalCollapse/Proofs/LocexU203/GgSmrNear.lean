module

public import CriticalCollapse.Proofs.Loc4Thm171.Theorem
public import CriticalCollapse.Proofs.Uc196.GgUcr
public import CriticalCollapse.Proofs.SmallSet2.Uniqueness

@[expose] public section

namespace CriticalCollapse.LocexU203

open Set Loc4 GtCt14 Flat Loc4Thm171 SmallSet2.Unique

/-- Graph node GG-SMR, near-centre step:
on any subtriangle whose width is below the order-m threshold, every member
of the full uniqueness class has the high-order regularity given by GG-THMR.
The radius, datum, and derivative majorants are exactly those of GG-THMR. -/
theorem ggSmr_nearGamma {m : ℕ} (hm : 2 ≤ m) {Λ t₀ δ s Mbar : ℝ}
    {F : ℝ → ℝ} {κ : ℕ → ℝ}
    (hΛ : Λ < 0) (hδ : 0 < δ) (hs : 0 < s) (hsδ : s ≤ δ)
    (hF : ContDiffOn ℝ (m + 1 : ℕ) F (Icc t₀ (t₀ + δ)))
    (hκmono : ∀ i j, 2 ≤ i → i ≤ j → j ≤ m + 1 → κ i ≤ κ j)
    (hκ : ∀ j, 2 ≤ j → j ≤ m + 1 →
      max 1 (Flat.flatIntervalCmNorm t₀ s j F).toReal ≤ κ j)
    (hM : 4 * (1 + |Λ| + κ 2 ^ 2) ≤ Mbar)
    (hδm : δ ≤ radiusDeltaM Mbar κ m)
    {X : Triple} (hX : X ∈ classUJ Λ F t₀ δ) :
    ContDiffOn ℝ (m + 1 : ℕ) X.1 (deltaJ t₀ s) ∧
      ContDiffOn ℝ m X.2.1 (deltaJ t₀ s) ∧
      ContDiffOn ℝ m X.2.2 (deltaJ t₀ s) := by
  have hFsub : ContDiffOn ℝ (m + 1 : ℕ) F (Icc t₀ (t₀ + s)) :=
    hF.mono (by intro t ht; exact ⟨ht.1, le_trans ht.2 (by linarith)⟩)
  have hMsub : 4 * (1 + |Λ| + κ 2 ^ 2) ≤ Mbar := hM
  obtain ⟨Sg, hBall, hFix, hClass, hReg, hLip, hScope⟩ :=
    Loc4Thm171.ggThmr hm hΛ hs hFsub hκmono hκ hMsub (le_trans hsδ hδm)
  have hsub : deltaJ t₀ s ⊆ deltaJ t₀ δ := by
    intro p hp
    simp only [deltaJ, mem_ofPred_eq] at hp ⊢
    rcases hp with ⟨hρ0, hρs, hleft, hright⟩
    refine ⟨hρ0, ?_, hleft, ?_⟩ <;> nlinarith
  have hXsub : X ∈ classUJ Λ F t₀ s :=
    gtCt14Uniqueness_restrictClass hδ hs hsub hX
  obtain ⟨hSclass, hUniq⟩ := hClass
  obtain ⟨hR, hW, hP, -⟩ := hReg
  have hEq := hUniq X hXsub
  refine ⟨?_, ?_, ?_⟩
  · exact hR.congr (fun p hp => hEq.1 hp)
  · exact hW.congr (fun p hp => hEq.2.1 hp)
  · exact hP.congr (fun p hp => hEq.2.2 hp)

end CriticalCollapse.LocexU203
