module

public import CriticalCollapse.Proofs.Smr207.Main
public import CriticalCollapse.Proofs.LocexFrozen208.Bridge
public import CriticalCollapse.Proofs.Bnc238.Shift

@[expose] public section
namespace CriticalCollapse.Gcc258
open Set Loc4 GtCt14 Loc4b CentreExt SmallSet2.Unique
open scoped ContDiff

/-- Graph node GT-CONT-C: finite-order version
of the centre-to-null bridge, with the classical orders on the closed domain. -/
theorem gtContC_nullSolution {k : ℕ} (hk : 2 ≤ k) {Λ t₀ δ : ℝ}
    {F : ℝ → ℝ} (hΛ : Λ < 0) (hδ : 0 < δ) {X : Triple}
    (hX : X ∈ classUJ Λ F t₀ δ)
    (hr : ContDiffOn ℝ (k+1 : ℕ) X.1 (deltaJ t₀ δ))
    (hw : ContDiffOn ℝ k X.2.1 (deltaJ t₀ δ))
    (hf : ContDiffOn ℝ k X.2.2 (deltaJ t₀ δ)) :
    IsDoubleNullSolution k Λ (centreTriangle t₀ (t₀+δ))
      (fun p => Real.exp (toNullField X.2.1 p)) (toNullField X.1) (toNullField X.2.2) := by
  have W := gtCt14_waveSystem hΛ hδ hX
  have C := LocexFrozen208.nullCentreData hδ hX
  obtain ⟨_, _, H⟩ := LocexLean.localExistenceAtCenter_constraintsPropagationReduction
    (by linarith : t₀ < t₀ + δ) W C
  obtain ⟨_, hD, _, _, _, hp, he⟩ := H
  exact ⟨hk, hD, (gtCt14Uniqueness_nullRegular hw).exp,
    gtCt14Uniqueness_nullRegular hr, gtCt14Uniqueness_nullRegular hf, hp, he⟩

/-- Graph node GT-CONT-C, step 1: every short
subinterval has its genuine classical centre solution at the WHOLE datum's
radius. The threshold uses only the whole C² norm, never higher norms. -/
theorem gtContC_centreTriangle {k : ℕ} (hk : 2 ≤ k) {Λ u₁ uS α s : ℝ}
    (hΛ : Λ < 0) (hu : u₁ < uS) {a : ℝ → ℝ}
    (ha : ContDiffOn ℝ (k+1 : ℕ) a (Icc u₁ uS))
    (hs : 0 < s) (hα : u₁ ≤ α) (hαs : α+s ≤ uS)
    (hwidth : s ≤ min 1 (min
      (delta14 (4*(1+|Λ|+(max 1 (fC2Norm u₁ (uS-u₁) a))^2)))
      ((2*(4*(1+|Λ|+(max 1 (fC2Norm u₁ (uS-u₁) a))^2)))^(-(1/2 : ℝ))))) :
    ∃ X : Triple, X ∈ classUJ Λ a α s ∧
      (∀ Y ∈ classUJ Λ a α s, EqOn Y.1 X.1 (deltaJ α s) ∧
        EqOn Y.2.1 X.2.1 (deltaJ α s) ∧ EqOn Y.2.2 X.2.2 (deltaJ α s)) ∧
      IsDoubleNullSolution k Λ (centreTriangle α (α+s))
        (fun p => Real.exp (toNullField X.2.1 p)) (toNullField X.1) (toNullField X.2.2) ∧
      (∀ p ∈ deltaJ α s, p.1/2 ≤ X.1 p) := by
  have ha' : ContDiffOn ℝ (k+1 : ℕ) a (Icc u₁ (u₁+(uS-u₁))) := by simpa using ha
  have hn : fC2Norm α s a ≤ fC2Norm u₁ (uS-u₁) a := by
    apply Smr207.subinterval_norm_le (sub_pos.mpr hu) hs
      (ha'.of_le (by exact_mod_cast (by omega : 2 ≤ k+1))) hα
    simpa using hαs
  have hκ : max 1 (fC2Norm α s a) ≤ max 1 (fC2Norm u₁ (uS-u₁) a) := max_le_max le_rfl hn
  obtain ⟨X,hX,hU,hr,hw,hf⟩ := Smr207.ggSmr_sigma hk hΛ hs hκ le_rfl hwidth
    (ha.mono (Icc_subset_Icc hα hαs))
  refine ⟨X,hX,hU,gtContC_nullSolution hk hΛ hs hX hr hw hf,?_⟩
  have hm : 4*(1+|Λ|+fC2Norm α s a ^ 2) ≤
      4*(1+|Λ|+(max 1 (fC2Norm u₁ (uS-u₁) a))^2) := by
    have hn0 := fC2Norm_nonneg α s a
    have hh := hn.trans (le_max_right 1 (fC2Norm u₁ (uS-u₁) a))
    have := pow_le_pow_left₀ hn0 hh 2
    linarith
  let M := 4*(1+|Λ|+(max 1 (fC2Norm u₁ (uS-u₁) a))^2)
  have hM : 4*(1+|Λ|) ≤ M := by dsimp [M]; nlinarith [sq_nonneg (max 1 (fC2Norm u₁ (uS-u₁) a))]
  obtain ⟨_,_,H⟩ := GtCt14e.gtCt14 Λ hΛ M hM
  obtain ⟨S,hS,_⟩ := H α s hs
    (hwidth.trans ((min_le_right _ _).trans (min_le_left _ _)))
  have HS := hS a
    ((ha.mono (Icc_subset_Icc hα hαs)).of_le (by exact_mod_cast (by omega : 2 ≤ k+1))) hm
  have he := HS.2.2.2.1 X hX
  intro p hp
  rw [he.1 hp]
  exact HS.2.2.2.2.2 p hp

end CriticalCollapse.Gcc258
