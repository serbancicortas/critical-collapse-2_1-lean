module

public import CriticalCollapse.Proofs.CovRootB.AuditCutoffs
public import CriticalCollapse.Proofs.CovRootB.IntegralCoordinate

@[expose] public section
namespace CriticalCollapse.CovRootB
open Set B0 Elem

/-- D6-CUTOFFS (COVERING L.33–43): the complete fixed
cutoff construction, with all cone radii defined from one background.
The background positivity input is the complete B0-RPOS conclusion.
Smallness of the background is a source hypothesis of D6, not a consequence
of its cutoff definitions; this construction needs only positivity. -/
theorem covD6_cutoffs_of_inputs {n : ℕ} {kappa CE uIn V0 : ℝ}
    (r : ℝ × ℝ → ℝ) (hkappa : 0 < kappa) (hCE : 0 < CE)
    (huIn : uIn < 0) (hV0 : 0 < V0)
    (hB0_RPOS :
      (∀ p ∈ b0P n uIn V0, p.2 ≠ b0VGamma n p.1 → 0 < r p) ∧
      ∀ p ∈ regionExt uIn V0,
        r (p.1, 0) ≤ r p ∧ |p.1| / 2 ≤ r (p.1, 0) ∧ 0 < |p.1| / 2) :
    let k1 := min 1 (kappa / (2 * CE)) * (4 : ℝ) ^ (-(b0c n ^ 2 + 2))
    let V6 := V0
    let Vsharp := min (k1 * V0 / 2) V6
    let Vflat := Vsharp / 2
    let r0 := r (uIn, Vflat)
    let rhoStar := fun u => r (u, 0)
    let vStar := fun u => 2 * rhoStar u
    let radialSlice := fun u => r (u, Vflat)
    0 < k1 ∧ V6 = V0 ∧ Vsharp = k1 * V0 / 2 ∧
    Vflat ∈ Ioo 0 V0 ∧ r0 = r (uIn, Vflat) ∧ 0 < r0 ∧
    ∀ u ∈ Ico uIn 0,
      rhoStar u = r (u, 0) ∧ vStar u = 2 * rhoStar u ∧
      radialSlice u = r (u, Vflat) := by
  dsimp only
  let k1 := min 1 (kappa / (2 * CE)) * (4 : ℝ) ^ (-(b0c n ^ 2 + 2))
  have hk1 : 0 < k1 := by dsimp [k1]; positivity
  have hp : (4 : ℝ) ^ (-(b0c n ^ 2 + 2)) ≤ 1 := by
    calc
      (4 : ℝ) ^ (-(b0c n ^ 2 + 2)) ≤ (4 : ℝ) ^ (0 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (by nlinarith [sq_nonneg (b0c n)])
      _ = 1 := Real.rpow_zero _
  have hk1le : k1 ≤ 1 := by
    exact (mul_le_mul (min_le_left _ _) hp (by positivity)
      (by norm_num : (0 : ℝ) ≤ 1)).trans (by norm_num)
  have hsharp : k1 * V0 / 2 < V0 := by nlinarith [mul_le_mul_of_nonneg_right hk1le hV0.le]
  have hmin : min (k1 * V0 / 2) V0 = k1 * V0 / 2 := min_eq_left hsharp.le
  have hflat : min (k1 * V0 / 2) V0 / 2 ∈ Ioo 0 V0 := by
    rw [hmin]
    constructor
    · positivity
    · linarith
  have hr := hB0_RPOS.2 (uIn, min (k1 * V0 / 2) V0 / 2)
    ⟨le_rfl, huIn, hflat.1.le, hflat.2.le⟩
  exact ⟨hk1, rfl, hmin, hflat, rfl, hr.2.2.trans_le (hr.2.1.trans hr.1),
    fun _ _ => ⟨rfl, rfl, rfl⟩⟩

end CriticalCollapse.CovRootB
