module

public import CriticalCollapse.Proofs.Pa236.Weights

@[expose] public section
namespace CriticalCollapse.Pa236
open Set

/-- Graph node P52G-PA (P52-GAPS L65–68, Step 2): A1 and H8 give the
first clause of P2, with coefficient independent of delta and epsilon. -/
theorem p52gPa_radius_derivative {k : ℕ} {w δ C u V : ℝ}
    {B D : Set (ℝ × ℝ)} {r ra : ℝ × ℝ → ℝ}
    (hu : u < 0) (hu1 : |u| ≤ 1) (hV : V ∈ Icc 0 1) (hδ : 0 ≤ δ)
    (h8 : ∀ m ≤ k, |((partialV B)^[m] r) (u,0)| ≤
      C * |u| ^ ((m : ℝ)*w+1))
    (hA1 : ∀ i ≤ k-1,
      |((partialV D)^[i+1] ra) (u,V) - ((partialV B)^[i+1] r) (u,0)| ≤
        V * |u| ^ (((i : ℝ)+1)*w+1+δ))
    {i : ℕ} (hi : i ≤ k-1) (hik : i+1 ≤ k) :
    |((partialV D)^[i+1] ra) (u,V)| ≤ (C+1) * |u| ^ (((i : ℝ)+1)*w+1) := by
  apply p52gPa_bootstrap_bound (abs_pos.mpr hu.ne) hu1 hV.1 hV.2 hδ
    (by simpa only [Nat.cast_add, Nat.cast_one] using h8 (i+1) hik) (hA1 i hi)

/-- Graph node P52G-PA (P52-GAPS L65–68): integration of the next frozen
jet gives the stronger increment exponent in the second clause of P2.
Only within-domain regularity and the source bottom-edge jet identity are used. -/
theorem p52gPa_radius_increment {k : ℕ} {w C u T : ℝ}
    {B D : Set (ℝ × ℝ)} {r ra : ℝ × ℝ → ℝ}
    (hT : 0 < T) (hD : UniqueDiffOn ℝ D)
    (htrace : ∀ V ∈ Icc 0 T, (u,V) ∈ D)
    (hr : ContDiffOn ℝ (k+1 : ℕ) ra D)
    (hjets : ∀ i ≤ k, ((partialV D)^[i] ra) (u,0) =
      ((partialV B)^[i] r) (u,0))
    (hbound : ∀ i ≤ k-1, ∀ V ∈ Icc 0 T,
      |((partialV D)^[i+1] ra) (u,V)| ≤ C * |u| ^ (((i : ℝ)+1)*w+1))
    {i : ℕ} (hi : i ≤ k-1) (hik : i ≤ k) {V : ℝ} (hV : V ∈ Icc 0 T) :
    |((partialV D)^[i] ra) (u,V) - ((partialV B)^[i] r) (u,0)| ≤
      C * V * |u| ^ (((i : ℝ)+1)*w+1) := by
  have hreg : ContDiffOn ℝ (k+1 : ℕ) (fun t => ra (u,t)) (Icc 0 T) :=
    hr.comp (contDiffOn_const.prodMk contDiffOn_id) htrace
  have he (j : ℕ) (hj : j ≤ k+1) := Bt233.iterate_partialV_trace
    (uniqueDiffOn_Icc hT) hD htrace j (hr.of_le (by exact_mod_cast hj))
  have hdiff := hreg.differentiableOn_iteratedDerivWithin
    (m := i) (by exact_mod_cast (show i < k+1 by omega)) (uniqueDiffOn_Icc hT)
  have hdb : ∀ x ∈ Icc 0 T,
      ‖derivWithin (iteratedDerivWithin i (fun t => ra (u,t)) (Icc 0 T))
        (Icc 0 T) x‖ ≤ C * |u| ^ (((i : ℝ)+1)*w+1) := by
    intro x hx
    rw [Real.norm_eq_abs, ← iteratedDerivWithin_succ, ← he (i+1) (by omega) x hx]
    exact hbound i hi x hx
  have hm := (convex_Icc (0 : ℝ) T).norm_image_sub_le_of_norm_derivWithin_le
    hdiff hdb ⟨le_rfl,hT.le⟩ hV
  rw [← he i (by omega) V hV, ← he i (by omega) 0 ⟨le_rfl,hT.le⟩,
    hjets i hik] at hm
  simpa only [Real.norm_eq_abs, sub_zero, abs_of_nonneg hV.1, mul_assoc,
    mul_comm, mul_left_comm] using hm

/-- Graph node P52G-PA (P52-GAPS L69–70): the P2 radius increment at
order zero and H5 give the second clause of P1. -/
theorem p52gPa_radius_asymptotic {w C u V a b : ℝ}
    (_hV : 0 ≤ V) (hV1 : V ≤ 1) (hC : 0 ≤ C)
    (h5 : |b+u/2| ≤ C * |u| ^ (w+1))
    (hinc : |a-b| ≤ (C+1) * V * |u| ^ (w+1)) :
    |a+u/2| ≤ (2*C+1) * |u| ^ (w+1) := by
  calc
    |a+u/2| = |(a-b)+(b+u/2)| := by congr 1; ring
    _ ≤ |a-b| + |b+u/2| := abs_add_le _ _
    _ ≤ (C+1) * 1 * |u| ^ (w+1) + C * |u| ^ (w+1) :=
      add_le_add (hinc.trans (by gcongr)) h5
    _ = _ := by ring

/-- Graph node P52G-PA (P52-GAPS L69): P1 gives both geometric radius
bounds with one threshold chosen before the solution and all bootstrap exponents. -/
theorem p52gPa_radius_range {w C : ℝ} (hw : 0 < w) :
    ∃ U : ℝ, 0 < U ∧ U ≤ 1/2 ∧
      ∀ u : ℝ, u < 0 → |u| ≤ U → ∀ a : ℝ,
        |a+u/2| ≤ C * |u| ^ (w+1) → |u|/4 ≤ a ∧ a ≤ |u| := by
  obtain ⟨U,hU,hU1,hs⟩ := P52gData.datar_smallness hw
    (by norm_num : (0 : ℝ) < 1/4) C
  refine ⟨min U (1/2), lt_min hU (by norm_num), min_le_right _ _, ?_⟩
  intro u hu huU a ha
  have hu0 : 0 < |u| := abs_pos.mpr hu.ne
  have hb := hs |u| hu0 (huU.trans (min_le_left _ _))
  have he : C * |u| ^ (w+1) ≤ |u|/4 := by
    rw [Real.rpow_add hu0, Real.rpow_one]
    nlinarith [mul_le_mul_of_nonneg_right hb hu0.le]
  rw [abs_of_neg hu] at ha he ⊢
  constructor <;> linarith [(abs_le.mp ha).1, (abs_le.mp ha).2]

end CriticalCollapse.Pa236
