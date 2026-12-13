module

public import CriticalCollapse.Proofs.Ria279.LapseSecondFormula
public import CriticalCollapse.Proofs.Ria279.LapseRestriction
public import CriticalCollapse.Proofs.Rij276.LapseIdentity
public import CriticalCollapse.Proofs.GarfEight.Bounds

@[expose] public section
namespace CriticalCollapse.RrChainA
open Set DoubleNull GarfExact Rij276 Ria279

/-- R63B-4 K5e (RR-63B-STEPS L223): the second physical lapse error
propagates the zeroth, first and second log-jet contributions at their
respective scales. The second jet is unshifted in the exact identity,
so its cosmological shift and seam anomaly can be supplied separately. -/
theorem r63b4_secondPhysicalLapseDifference {G : Set (ℝ × ℝ)} {Ω r φ : ℝ × ℝ → ℝ}
    {Λ c C : ℝ} (hs : IsDoubleNullSolution 2 Λ G Ω r φ)
    (hG : G ⊆ D0) (hc : |c| ≤ 1) {p : ℝ × ℝ} (hp : p ∈ G)
    (hCrude : |partialV G (fun q => Real.log (Ω q)) p| ≤ C/|p.2|) :
    let L := logLapseError Ω c
    |partialV G (partialV G Ω) p-partialV G (partialV G (lapse c)) p| ≤
      (2/|p.2|^2)*|Ω p-lapse c p|+
      Ω p*(|partialV G (partialV G L) p|+((C+1)/|p.2|)*|partialV G L p|) := by
  intro L
  let ℓ := fun q => Real.log (Ω q)
  let g := fun q => Real.log (lapse c q)
  let V := |p.2|
  have hV : 0 < V := abs_pos.mpr (hG hp).2.ne
  have hΩ (q : ℝ × ℝ) (hq : q ∈ G) := hs.2.2.2.2.2.1 q hq
  have hRef := garfExact_solution c 2 le_rfl
  have hR := Model2.isDoubleNullSolution_mono hRef hG hs.2.1
  have hℓ : ContDiffOn ℝ 2 ℓ G :=
    hs.2.2.1.log (fun q hq => (hΩ q hq).ne')
  have hg : ContDiffOn ℝ 2 g D0 :=
    hRef.2.2.1.log (fun q hq => (hRef.2.2.2.2.2.1 q hq).ne')
  have hL₁ : partialV G L p = partialV G ℓ p-partialV G g p :=
    partialV_sub (hs.2.1 p hp) (hℓ.differentiableOn (by norm_num) p hp)
      ((hg.mono hG).differentiableOn (by norm_num) p hp)
  have hL₂ : partialV G (partialV G L) p =
      partialV G (partialV G ℓ) p-partialV G (partialV G g) p :=
    ribLapse2_second_sub hs.2.1 hℓ (hg.mono hG) hp
  have hg₁ : |partialV G g p| ≤ 1/V := by
    rw [Model2.partialV_subset hG hs.2.1 hp (hg.differentiableOn (by norm_num) p (hG hp))]
    simpa only [V,Real.rpow_neg_one,one_div] using
      (GarfEight.garfEight_sourceBounds c hc (hG hp)).2.2.2.2.2.2.1
  have hg₂ : |partialV G (partialV G g) p| ≤ 1/V^2 := by
    rw [ribLapse2_second_restrict hG hs.2.1 hRef.2.1 hg hp]
    simpa only [V,show (-2:ℝ) = -(2:ℝ) by norm_num,
      Real.rpow_neg (abs_nonneg p.2),Real.rpow_two,one_div] using
      (GarfEight.garfEight_sourceBounds c hc (hG hp)).2.2.2.2.2.2.2
  have hgSq : (partialV G g p)^2 ≤ 1/V^2 := by
    rw [← sq_abs (partialV G g p),← one_pow 2,← div_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) hg₁ 2
  have hSum : |partialV G ℓ p+partialV G g p| ≤ (C+1)/V := by
    change |partialV G ℓ p| ≤ C/V at hCrude
    exact ((abs_add_le _ _).trans (add_le_add hCrude hg₁)).trans_eq (by ring)
  have hEq : partialV G (partialV G Ω) p-partialV G (partialV G (lapse c)) p =
      (Ω p-lapse c p)*(partialV G (partialV G g) p+(partialV G g p)^2) +
      Ω p*(partialV G (partialV G L) p+
        (partialV G ℓ p+partialV G g p)*partialV G L p) := by
    rw [ribLapse2_second_formula hs.2.1 hs.2.2.1 hΩ hp,
      ribLapse2_second_formula hs.2.1 hR.2.2.1 hR.2.2.2.2.2.1 hp,hL₁,hL₂]
    dsimp only [ℓ,g]
    ring
  rw [hEq]
  have hgSqAbs : |(partialV G g p)^2| ≤ 1/V^2 := by
    simpa only [abs_of_nonneg (sq_nonneg (partialV G g p))] using hgSq
  have hA : |partialV G (partialV G g) p+(partialV G g p)^2| ≤ 2/V^2 :=
    ((abs_add_le _ _).trans (add_le_add hg₂ hgSqAbs)).trans_eq (by ring)
  have hB : |partialV G (partialV G L) p+(partialV G ℓ p+partialV G g p)*partialV G L p| ≤
      |partialV G (partialV G L) p|+((C+1)/V)*|partialV G L p| := by
    refine (abs_add_le _ _).trans (add_le_add le_rfl ?_)
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right hSum (abs_nonneg _)
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul,abs_of_pos (hΩ p hp)]
  have h : |Ω p-lapse c p| * |partialV G (partialV G g) p+(partialV G g p)^2| ≤
      (2/V^2)*|Ω p-lapse c p| :=
    (mul_le_mul_of_nonneg_left hA (abs_nonneg _)).trans_eq (mul_comm _ _)
  exact add_le_add h (mul_le_mul_of_nonneg_left hB (hΩ p hp).le)

end CriticalCollapse.RrChainA
