module

public import CriticalCollapse.Proofs.LocexFrozen208.Final
public import CriticalCollapse.Proofs.CentreExt.RhoTCoordinates

@[expose] public section
namespace CriticalCollapse.Prio9
open Set Filter Topology CentreExt
open scoped ContDiff

/-- Graph node BN-06, construction of the centre-jet reference
(paper Proposition 2.1): the rescaled
logarithmic datum has an actual smooth normalized centre solution on
one positive triangle, with width below any prescribed positive cap.
Existence and every smoothness order are proved from the landed local
theorem, rather than assumed as compatibility inputs. -/
theorem bn06_referenceGerm {Λ c q ε cap : ℝ}
    (hΛ : Λ < 0) (hc : c < 0) (hcap : 0 < cap) :
    ∃ H : ℝ, 0 < H ∧ H ≤ cap ∧ c+H < 0 ∧
    ∃ W r φ : ℝ × ℝ → ℝ,
      IsDoubleNullSolution 2 Λ (centreTriangle c (c+H)) W r φ ∧
      HasCenterData (centreTriangle c (c+H))
        (fun t => (1-ε)*(-q*Real.log (-t))) W r φ ∧
      ContDiffOn ℝ ∞ r (centreTriangle c (c+H)) ∧
      ContDiffOn ℝ ∞ W (centreTriangle c (c+H)) ∧
      ContDiffOn ℝ ∞ φ (centreTriangle c (c+H)) := by
  have hF : ContDiffOn ℝ ∞ (fun t : ℝ => (1-ε)*(-q*Real.log (-t))) (Iio 0) := by
    apply contDiffOn_const.mul
    apply contDiffOn_const.mul
    exact contDiffOn_id.neg.log (fun t ht => neg_ne_zero.mpr (ne_of_lt ht))
  obtain ⟨δ,hδ,hex⟩ := LocexFrozen208.localExistenceAtCenter_proof Λ hΛ c
    (fun t => (1-ε)*(-q*Real.log (-t)))
    ⟨Iio 0,isOpen_Iio.mem_nhds hc,hF⟩
  let H := min cap (min (δ/2) (-c/2))
  have hH : 0 < H := lt_min hcap (lt_min (by positivity) (by linarith))
  have hHcap : H ≤ cap := min_le_left _ _
  have hHδ : H ≤ δ/2 := (min_le_right _ _).trans (min_le_left _ _)
  have hHc : H ≤ -c/2 := (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨W,r,φ,hs,hd,_⟩ := hex (c+H) ⟨by linarith,by linarith⟩
  have he : centerTriangle c (c+H) = centreTriangle c (c+H) := rfl
  rw [he] at hs hd
  refine ⟨H,hH,hHcap,by linarith,W,r,φ,hs 2 le_rfl,hd,?_,?_,?_⟩
  · apply contDiffOn_infty.mpr
    intro n
    exact (hs (max 2 n) (le_max_left _ _)).2.2.2.1.of_le
      (by exact_mod_cast (show n ≤ max 2 n+1 by omega))
  · apply contDiffOn_infty.mpr
    intro n
    exact (hs (max 2 n) (le_max_left _ _)).2.2.1.of_le
      (by exact_mod_cast le_max_right 2 n)
  · apply contDiffOn_infty.mpr
    intro n
    exact (hs (max 2 n) (le_max_left _ _)).2.2.2.2.1.of_le
      (by exact_mod_cast le_max_right 2 n)

end CriticalCollapse.Prio9
