module

public import CriticalCollapse.Proofs.LocexLean.EnergyDomain

@[expose] public section

namespace CriticalCollapse.LocexLean

open Set Loc4 Loc4b

/-- Graph node LOCEX-E: first and second frozen
partials commute with a scalar difference under within-domain C² regularity. -/
theorem locexE_difference_partials {D : Set (ℝ × ℝ)} (hD : UniqueDiffOn ℝ D)
    {φ ψ : ℝ × ℝ → ℝ} (hφ : ContDiffOn ℝ 2 φ D) (hψ : ContDiffOn ℝ 2 ψ D)
    {p : ℝ × ℝ} (hp : p ∈ D) :
    partialU D (fun q => φ q-ψ q) p = partialU D φ p-partialU D ψ p ∧
    partialV D (fun q => φ q-ψ q) p = partialV D φ p-partialV D ψ p ∧
    partialU D (partialU D (fun q => φ q-ψ q)) p =
      partialU D (partialU D φ) p-partialU D (partialU D ψ) p ∧
    partialV D (partialV D (fun q => φ q-ψ q)) p =
      partialV D (partialV D φ) p-partialV D (partialV D ψ) p := by
  have hu : EqOn (partialU D (fun q => φ q-ψ q)) (fun q => partialU D φ q-partialU D ψ q) D :=
    fun q hq => DoubleNull.partialU_sub (hD q hq)
      (hφ.differentiableOn (by norm_num) q hq) (hψ.differentiableOn (by norm_num) q hq)
  have hv : EqOn (partialV D (fun q => φ q-ψ q)) (fun q => partialV D φ q-partialV D ψ q) D :=
    fun q hq => DoubleNull.partialV_sub (hD q hq)
      (hφ.differentiableOn (by norm_num) q hq) (hψ.differentiableOn (by norm_num) q hq)
  refine ⟨hu hp,hv hp,?_,?_⟩
  · rw [partialU_congr hu hp,DoubleNull.partialU_sub (hD p hp)
      (DoubleNull.differentiableWithinAt_partialU hφ hD hp)
      (DoubleNull.differentiableWithinAt_partialU hψ hD hp)]
  · rw [partialV_congr hv hp,DoubleNull.partialV_sub (hD p hp)
      (DoubleNull.differentiableWithinAt_partialV hφ hD hp)
      (DoubleNull.differentiableWithinAt_partialV hψ hD hp)]

/-- Graph node LOCEX-E: two source-class scalars
with the same r,F have a source-class difference with zero centre datum.
The scalar wave equation and centre radial condition are derived by linearity. -/
theorem locexE_difference_solution {u v : ℝ} (huv : u < v)
    {r φ ψ : ℝ × ℝ → ℝ} {F : ℝ → ℝ}
    (hφ : ScalarEnergySolution u v r φ F) (hψ : ScalarEnergySolution u v r ψ F) :
    ScalarEnergySolution u v r (fun q => φ q-ψ q) (fun _ => 0) := by
  have hK := (locexE_offCentre_geometry huv).1
  have hT : UniqueDiffOn ℝ (energyTrapezoid u v) := by
    rw [locexE_trapezoid_eq_deltaJ]
    exact uniqueDiffOn_deltaJ u (sub_pos.mpr huv)
  refine ⟨hφ.radius_regular,hφ.radius_positive,hφ.radial_positive,
    hφ.scalar_regular.sub hψ.scalar_regular,hφ.scalar_off_regular.sub hψ.scalar_off_regular,
    ?_,contDiffOn_const,?_,?_⟩
  · intro p hp
    obtain ⟨hu,hv,huu,hvv⟩ := locexE_difference_partials hK hφ.scalar_off_regular hψ.scalar_off_regular hp
    rw [hu,hv,huu,hvv]
    linear_combination hφ.scalar_wave p hp - hψ.scalar_wave p hp
  · intro t ht
    rw [hφ.centre_value t ht,hψ.centre_value t ht,sub_self]
  · intro t ht
    have hp : ((0 : ℝ),t) ∈ energyTrapezoid u v :=
      ⟨le_rfl,by simpa using ht.1,by simpa using ht.2⟩
    rw [DoubleNull.partialU_sub (hT _ hp)
      (hφ.scalar_regular.differentiableOn (by norm_num) _ hp)
      (hψ.scalar_regular.differentiableOn (by norm_num) _ hp),
      hφ.centre_radial t ht,hψ.centre_radial t ht,sub_self]

end CriticalCollapse.LocexLean
