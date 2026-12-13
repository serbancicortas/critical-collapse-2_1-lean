module

public import CriticalCollapse.Proofs.LocexLean.EnergyGronwall
public import CriticalCollapse.Proofs.LocexLean.EnergyZero
public import CriticalCollapse.Proofs.LocexLean.EnergyDifference

@[expose] public section

namespace CriticalCollapse.LocexLean

open Set Loc4 Loc4b

/-- Graph node LOCEX-E, linear uniqueness:
two scalars with the same r,F agree on the full closed trapezoid whenever the
radius-only drift supremum is finite. No global C² scalar regularity is assumed. -/
theorem locexE_linearUniqueness {u v : ℝ} (huv : u < v)
    {r φ ψ : ℝ × ℝ → ℝ} {F : ℝ → ℝ}
    (hφ : ScalarEnergySolution u v r φ F) (hψ : ScalarEnergySolution u v r ψ F)
    (hbounded : BddAbove (energyDrift u v r '' energyOffCentre u v)) :
    EqOn φ ψ (energyTrapezoid u v) := by
  have hd := locexE_difference_solution huv hφ hψ
  have he := locexE_gronwall huv hd hbounded
  have hz : ∀ s ∈ Icc 0 ((v-u)/2), realSliceEnergy u v (fun q => φ q-ψ q) s = 0 := by
    intro s hs
    have hb := he s hs
    simp at hb
    have hn : 0 ≤ realSliceEnergy u v (fun q => φ q-ψ q) s :=
      intervalIntegral.integral_nonneg_of_forall (by linarith [hs.2])
        (fun _ => add_nonneg (sq_nonneg _) (sq_nonneg _))
    exact le_antisymm hb hn
  have hzero := locexE_zeroEnergy_implies_zero huv hd.scalar_regular hd.centre_value hz
  intro q hq
  exact sub_eq_zero.mp (hzero q hq)

end CriticalCollapse.LocexLean
