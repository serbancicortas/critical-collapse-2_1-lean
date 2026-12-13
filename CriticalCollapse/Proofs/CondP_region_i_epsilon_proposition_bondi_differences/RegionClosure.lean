module

public import CriticalCollapse.Proofs.CondP_region_i_epsilon_proposition_bondi_differences.ChartGeometry
public import CriticalCollapse.Proofs.Riasm275.MetricCentreLimits

@[expose] public section

namespace CriticalCollapse.Cond

open Set Filter Topology NCData Ri211

/-- The prescribed outgoing edge gives an interior point of the epsilon
region by moving a little to its past. Convexity then gives the closure
property needed to commute derivatives at all source points. -/
theorem epsilonRegion_denseInterior {uIn t c Λ ε : ℝ}
    (hIn : uIn < t) (ht : t < 0) (hΛ : Λ < 0)
    (hc : cEps c ε ≠ 0) (hwidth : t < vCurveEps c Λ ε t) :
    let D := regionIEps uIn t c Λ ε
    (interior D).Nonempty ∧ D ⊆ closure (interior D) := by
  intro D
  let K := curveCoeffEps c Λ ε
  let s := (cEps c ε)^2
  have hK : 0 < K :=
    mul_pos (Real.rpow_pos_of_pos (by norm_num) _) (Real.rpow_pos_of_pos (abs_pos.mpr hΛ.ne) _)
  have hcurve (u : ℝ) : vCurveEps c Λ ε u = -(K * |u|^(s+2)) := by
    have ha : alphaEps c ε / (cEps c ε)^2 = s+1 := by
      unfold alphaEps
      dsimp only [s]
      field_simp
    unfold vCurveEps K curveCoeffEps
    rw [ha, show (1:ℝ)+(s+1) = s+2 by ring]
    ring
  have hEq : D = regionK s K uIn ∩ {q | q.1 ≤ t} := by
    ext q
    change (uIn ≤ q.1 ∧ q.1 ≤ t ∧ q.1 ≤ q.2 ∧ q.2 ≤ vCurveEps c Λ ε q.1) ↔
      (uIn ≤ q.1 ∧ q.1 < 0 ∧ q.1 ≤ q.2 ∧ q.2 ≤ -(K * |q.1|^(s+2))) ∧ q.1 ≤ t
    rw [hcurve]
    exact ⟨fun h => ⟨⟨h.1,h.2.1.trans_lt ht,h.2.2.1,h.2.2.2⟩,h.2.1⟩,
      fun h => ⟨h.1.1,h.2,h.1.2.2.1,h.1.2.2.2⟩⟩
  have hconv : Convex ℝ D := by
    rw [hEq]
    exact (Riasm275.MetricBridge.convex_region (sq_nonneg _) hK.le).inter
      (convex_halfSpace_le ⟨fun _ _ => rfl,fun _ _ => rfl⟩ t)
  let g := vCurveEps c Λ ε
  have hcont : Continuous g := by
    rw [show g = fun u => -(K * |u|^(s+2)) from funext hcurve]
    exact (continuous_const.mul (continuous_abs.rpow_const
      (fun _ => Or.inr (show 0 ≤ s+2 by dsimp [s]; positivity)))).neg
  let v := (t+g t)/2
  have hv : t < v ∧ v < g t := by dsimp [v,g]; constructor <;> linarith only [hwidth]
  have hnear : {u : ℝ | u < v ∧ v < g u} ∈ 𝓝 t :=
    ((isOpen_lt continuous_id continuous_const).inter
      (isOpen_lt continuous_const hcont)).mem_nhds hv
  have hcl : t ∈ closure (Ioo uIn t) := by rw [closure_Ioo hIn.ne]; exact ⟨hIn.le, le_rfl⟩
  have : NeBot (nhdsWithin t (Ioo uIn t)) := mem_closure_iff_nhdsWithin_neBot.mp hcl
  have hex : ∀ᶠ u in nhdsWithin t (Ioo uIn t), u < v ∧ v < g u ∧ u ∈ Ioo uIn t := by
    filter_upwards [mem_nhdsWithin_of_mem_nhds hnear,eventually_mem_nhdsWithin] with u hu hu'
    exact ⟨hu.1,hu.2,hu'⟩
  obtain ⟨u,huv,hvg,hu⟩ := hex.exists
  let O : Set (ℝ × ℝ) := {q | uIn < q.1 ∧ q.1 < t ∧ q.1 < q.2 ∧ q.2 < g q.1}
  have hO : IsOpen O :=
    (isOpen_lt continuous_const continuous_fst).inter
      ((isOpen_lt continuous_fst continuous_const).inter
        ((isOpen_lt continuous_fst continuous_snd).inter
          (isOpen_lt continuous_snd (hcont.comp continuous_fst))))
  have hsub : O ⊆ D := fun _ h => ⟨h.1.le,h.2.1.le,h.2.2.1.le,h.2.2.2.le⟩
  have hN : (interior D).Nonempty := ⟨(u,v),hO.subset_interior_iff.mpr hsub ⟨hu.1,hu.2,huv,hvg⟩⟩
  exact ⟨hN, fun _ hq => GT03.mem_closure_interior_of_convex hconv hN hq⟩

end CriticalCollapse.Cond
