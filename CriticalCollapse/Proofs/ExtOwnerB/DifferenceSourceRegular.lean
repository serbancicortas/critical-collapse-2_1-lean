module

public import CriticalCollapse.Proofs.Cm232.Commutation

@[expose] public section
namespace CriticalCollapse.ExtOwnerB
open Set

/-- Graph node P5IMP-DA4, commutator regularity (source L2185–2188):
the complete finite wave commutator is continuous through the highest
allowed index using only the original scalar and log-radius regularity. -/
theorem difference_wave_commutator_continuous {a b T : ℝ} {k i : ℕ}
    {r Φ : ℝ × ℝ → ℝ} (hab : a < b) (hi : i+1 ≤ k)
    (hD : UniqueDiffOn ℝ (Icc a b ×ˢ Icc 0 T))
    (hΦ : ContDiffOn ℝ k Φ (Icc a b ×ˢ Icc 0 T))
    (hlog : ContDiffOn ℝ (k+1:ℕ) (fun p => Real.log (r p)) (Icc a b ×ˢ Icc 0 T)) :
    ContinuousOn (Cm232.waveCommutator (Icc a b) (Icc a b ×ˢ Icc 0 T) r Φ i)
      (Icc a b ×ˢ Icc 0 T) := by
  let D := Icc a b ×ˢ Icc 0 T
  unfold Cm232.waveCommutator
  apply continuousOn_finsetSum
  intro j hj
  have hji := Finset.mem_range.mp hj
  have hαc := (Calc.contDiffOn_partialU hD (Calc.contDiffOn_iterate_partialV hD (j+1) 1
    (hlog.of_le (by exact_mod_cast (show 1+(j+1) ≤ k+1 by omega))))).continuousOn
  have hβc := (Calc.contDiffOn_iterate_partialV hD (j+2) 0
    (hlog.of_le (by exact_mod_cast (show 0+(j+2) ≤ k+1 by omega)))).continuousOn
  have hZc := (Calc.contDiffOn_iterate_partialV hD (i-(j+1)+1) 0
    (hΦ.of_le (by exact_mod_cast (show 0+(i-(j+1)+1) ≤ k by omega)))).continuousOn
  have hUc := (Calc.contDiffOn_partialU hD (Calc.contDiffOn_iterate_partialV hD (i-(j+1)) 1
    (hΦ.of_le (by exact_mod_cast (show 1+(i-(j+1)) ≤ k by omega))))).continuousOn
  have hm : EqOn (Cm232.mixedV (Icc a b) D (i-(j+1)) Φ)
      (partialU D ((partialV D)^[i-(j+1)] Φ)) D :=
    fun p hp => Cm232.mixedV_eq_partialU (uniqueDiffOn_Icc hab) hD
      (hΦ.of_le (by exact_mod_cast (show i-(j+1)+1 ≤ k by omega))) hp
  exact continuousOn_const.mul ((hαc.mul hZc).add (hβc.mul (hUc.congr hm)))

end CriticalCollapse.ExtOwnerB
