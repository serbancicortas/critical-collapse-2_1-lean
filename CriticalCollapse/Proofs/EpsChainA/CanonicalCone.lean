module

public import CriticalCollapse.Proofs.EpsChainA.BackgroundConeSizes

@[expose] public section
namespace CriticalCollapse.EpsChainA
open Set Filter Topology B0 Elem

/-- Graph node P:non-collapsing-data-on-uepsilon-definition (L2302–2303):
a positive epsilon cap realizes the canonical source cone and matching point.
The background threshold is chosen before uIn, V0 and epsilon; the epsilon
cap is chosen after the fixed cone, as prescribed in the source. The two
charts cover the cone and its total barred width is at most two. -/
theorem nonCollapsingData_canonicalCone (n : ℕ) (hn : 4 ≤ n)
    (Λ : ℝ) (hΛ : Λ < 0) :
    ∃ U > 0, U ≤ 1 ∧ ∀ uIn ∈ Ioo (-U) (0 : ℝ), ∀ V0 ∈ Ioc (0 : ℝ) 1,
      ∃ epsCap > 0, ∀ eps ∈ Ioo (0 : ℝ) epsCap,
        uIn < uEps eps ∧ uEps eps < 0 ∧ |uEps eps| < 1 ∧
        |uEps eps|^(-2*eps) = 4 ∧
        uEps eps < b0vC n Λ (uEps eps) ∧ b0vC n Λ (uEps eps) < 0 ∧
        b0VGamma n (uEps eps) < b0VC n Λ (uEps eps) ∧
        b0VC n Λ (uEps eps) < 0 ∧
        uEps eps < GammaCe.inverseOutgoingChart n (b0VC n Λ (uEps eps)) ∧
        V0-b0VC n Λ (uEps eps) ≤ 2 := by
  let K := b0K n Λ ^ (-(1/(b0c n^2+1)))
  have hK : 0 < K := Real.rpow_pos_of_pos (b0K_pos n hΛ) _
  let U := min 1 K / 2
  have hU : 0 < U := by dsimp [U]; positivity
  have hU1 : U ≤ 1 := by dsimp [U]; linarith only [min_le_left (1 : ℝ) K]
  refine ⟨U,hU,hU1,?_⟩
  intro uIn huIn V0 hV0
  have hsmall : |uIn| < K := by
    rw [abs_of_neg huIn.2]
    have hh := min_le_right (1 : ℝ) K
    dsimp only [U] at huIn
    linarith only [huIn.1,hh,hK]
  have hP1 := (b0Par_P1 n hn hΛ huIn.2).mpr hsmall
  have hevent : ∀ᶠ eps in 𝓝[>] (0 : ℝ), uIn < uEps eps :=
    bn01_tendsto_zero.eventually (Ioo_mem_nhdsLT huIn.2) |>.mono (fun _ h => h.1)
  obtain ⟨epsCap,hepsCap,hCap⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hevent
  refine ⟨epsCap,hepsCap,?_⟩
  intro eps heps
  have haIn : uIn < uEps eps := hCap heps
  have ha : uEps eps < 0 := uEps_neg heps.1
  have ha1 : |uEps eps| < 1 := by
    rw [abs_of_neg ha]
    linarith only [haIn,huIn.1,hU1]
  have hvc : uEps eps < b0vC n Λ (uEps eps) := hP1 _ ⟨haIn.le,ha⟩
  have hvc0 := b0vC_neg n hΛ ha
  have hV : b0VGamma n (uEps eps) < b0VC n Λ (uEps eps) :=
    (b0Vchart_lt_iff (by omega : 1 ≤ n) ha hvc0).mpr hvc
  have hVC0 := b0Vchart_neg (n := n) hvc0
  have hInv : GammaCe.inverseOutgoingChart n (b0VC n Λ (uEps eps)) =
      b0vC n Λ (uEps eps) := by
    rw [GammaCe.inverseOutgoingChart_eq_b0vOfV]
    have hi := b0Vchart_b0vOfV (by omega : 1 ≤ n) hVC0
    exact le_antisymm
      ((b0Vchart_le_iff (by omega) (b0vOfV_neg hVC0) hvc0).mp hi.le)
      ((b0Vchart_le_iff (by omega) hvc0 (b0vOfV_neg hVC0)).mp hi.symm.le)
  have hγ : -1 ≤ b0VGamma n (uEps eps) := by
    have hh := Real.rpow_le_one (abs_nonneg (uEps eps)) ha1.le (chartExp_pos (by omega : 1 ≤ n)).le
    change -1 ≤ -(|uEps eps|^(1/(2*(n : ℝ))))
    linarith only [hh]
  refine ⟨haIn,ha,ha1,bn01_abs_rpow_neg_two_eps heps.1,hvc,hvc0,hV,hVC0,?_,?_⟩
  · rwa [hInv]
  · linarith only [hV,hγ,hV0.2]

end CriticalCollapse.EpsChainA
