module

public import CriticalCollapse.Proofs.Loc4Thm171.Theorem
public import CriticalCollapse.Proofs.Loc4Thm171.ContractionMain
public import CriticalCollapse.Proofs.Loc4Thm171.LimitMain
public import CriticalCollapse.Proofs.Loc4Thm171.DataNorms
public import CriticalCollapse.Proofs.Loc4Thm171.MainConstants

@[expose] public section
namespace CriticalCollapse.Loc4Thm171
open Set Filter Topology Abel Loc4 Loc4b GtCt14 Loc4Tame157 Loc4Inv163 Loc4D3
open _root_.CriticalCollapse.Inv Flat

/-- Graph node LOC4-MAIN: the C^k norm depends only on
the values of the function on its domain, including all within-domain derivatives. -/
theorem fieldCkNorm_congr {D : Set (ℝ × ℝ)} {f g : ℝ × ℝ → ℝ} (h : EqOn f g D) (k : ℕ) :
    fieldCkNorm k D f = fieldCkNorm k D g := by
  unfold fieldCkNorm
  congr 1
  ext z
  constructor
  · rintro ⟨n, hn, d, p, hp, rfl⟩
    exact ⟨n, hn, d, p, hp, by rw [fieldPartial_congr_on h n hp d]⟩
  · rintro ⟨n, hn, d, p, hp, rfl⟩
    exact ⟨n, hn, d, p, hp, by rw [fieldPartial_congr_on h n hp d]⟩

/-- Graph node LOC4-MAIN, contract v2 : the quantitative C^4 centre estimate for every classical solution.
The constants mainDelta4(K) and mainC4(K)=3L_4 are fixed functions of K alone;
F is only assumed C^5 on J, and its fifth norm is absent from the constants. -/
theorem loc4Main {Λ t₀ δ K : ℝ} {F : ℝ → ℝ}
    (hΛ : Λ < 0) (hΛ1 : |Λ| ≤ 1) (hK : 1 ≤ K) (hδ : 0 < δ)
    (hF : ContDiffOn ℝ 5 F (Icc t₀ (t₀ + δ)))
    (hF4 : (flatIntervalCmNorm t₀ δ 4 F).toReal ≤ K) (hδ4 : δ ≤ mainDelta4 K) :
    ∀ X ∈ classUJ Λ F t₀ δ,
      fieldCkNorm 5 (deltaJ t₀ δ) X.1 + fieldCkNorm 4 (deltaJ t₀ δ) X.2.1 +
        fieldCkNorm 4 (deltaJ t₀ δ) X.2.2 ≤ mainC4 K := by
  let κ : ℕ → ℝ := fun j => if j ≤ 4 then K else max K (flatIntervalCmNorm t₀ δ 5 F).toReal
  have hκmono : ∀ i j, 2 ≤ i → i ≤ j → j ≤ 4 + 1 → κ i ≤ κ j := by
    intro i j hi hij hj
    dsimp [κ]
    split_ifs <;> first | exact le_rfl | exact le_max_left _ _ | omega
  have hκ : ∀ j, 2 ≤ j → j ≤ 4 + 1 → max 1 (flatIntervalCmNorm t₀ δ j F).toReal ≤ κ j := by
    intro j hj hj5
    by_cases hj4 : j ≤ 4
    · dsimp [κ]
      rw [ite_eq_left hj4]
      exact max_le hK ((intervalCkNorm_mono hδ (hF.of_le (by norm_num)) hj4).trans hF4)
    · have hj : j = 5 := by omega
      subst j
      dsimp [κ]
      exact max_le ((le_max_left _ _).trans' hK) (le_max_right _ _)
  have hscope := radiusConstants_scope (M := mainRadius K) (m := 4)
    (κ₁ := κ) (κ₂ := fun _ => K) (fun j hj hj4 => by simp [κ, hj4])
  have hcut : δ ≤ radiusDeltaM (mainRadius K) κ 4 := by
    rw [hscope.2]
    exact hδ4
  have hM : 4 * (1 + |Λ| + κ 2 ^ 2) ≤ mainRadius K := by
    dsimp [κ, mainRadius]
    norm_num
    linarith
  obtain ⟨Sigma, _, _, hSigma, hb, _, _⟩ := loc4Thm (by norm_num : 2 ≤ 4) hΛ hδ hF hκmono hκ hM hcut
  intro X hX
  obtain ⟨her, hew, hef⟩ := hSigma.2 X hX
  rw [fieldCkNorm_congr her, fieldCkNorm_congr hew, fieldCkNorm_congr hef]
  have ht := hb.2.2.2.2
  rw [hscope.1] at ht
  exact ht

end CriticalCollapse.Loc4Thm171
