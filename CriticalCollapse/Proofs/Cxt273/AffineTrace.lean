module

public import CriticalCollapse.Proofs.Gc226.ConeBarThird
public import CriticalCollapse.Proofs.CextO2.ConeData

@[expose] public section
namespace CriticalCollapse.Cxt273
open Set CentreExt DoubleNull ZClass
open _root_.CriticalCollapse.Inv
open scoped ENNReal

/-- Graph node C3-UPG#far-rectangle, trace calculus: a multilinear derivative evaluated on a direction with
coordinates bounded by one is bounded by the sum of its coordinate jets. -/
theorem multilinear_apply_bound {n : ℕ}
    (M : ContinuousMultilinearMap ℝ (fun _ : Fin n => ℝ × ℝ) ℝ)
    {v : ℝ × ℝ} {B : ℝ} (hv1 : |v.1| ≤ 1) (hv2 : |v.2| ≤ 1)
    (hB : 0 ≤ B) (hb : ∀ w : Fin n → Fin 2, |M (fun i => coordDir (w i))| ≤ B) :
    |M (fun _ => v)| ≤ (2:ℝ)^n*B := by
  let c : Fin 2 → ℝ := fun i => if i = 0 then v.1 else v.2
  have hv : v = ∑ i : Fin 2, c i • coordDir i := by
    simp [Fin.sum_univ_two,c,coordDir]
  have hc : ∀ i : Fin 2, |c i| ≤ 1 := by
    intro i
    dsimp only [c]
    split
    · exact hv1
    · exact hv2
  rw [hv,M.map_sum]
  simp only [M.map_smul_univ,smul_eq_mul]
  calc |∑ w : Fin n → Fin 2, (∏ i, c (w i))*M (fun i => coordDir (w i))|
      ≤ ∑ w : Fin n → Fin 2, |(∏ i, c (w i))*M (fun i => coordDir (w i))| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _w : Fin n → Fin 2, B := by
      apply Finset.sum_le_sum
      intro w _
      rw [abs_mul,Finset.abs_prod]
      have hh : ∏ i, |c (w i)| ≤ (1:ℝ) :=
        Finset.prod_le_one₀ (fun i _ => abs_nonneg _) (fun i _ => hc (w i))
      exact ((mul_le_mul_of_nonneg_left (hb w) (Finset.prod_nonneg (fun _ _ => abs_nonneg _))).trans
        (mul_le_mul_of_nonneg_right hh hB)).trans_eq (one_mul B)
    _ = (2:ℝ)^n*B := by simp [nsmul_eq_mul]

/-- Graph node C3-UPG#far-rectangle, affine edge trace: Holder pair bounds for the top coordinate jets imply the
same exponent for the top within derivative along either null edge.
All source derivatives are within the actual closed domains. -/
theorem affine_trace_holder {n : ℕ} {a b β C : ℝ} {D : Set (ℝ × ℝ)}
    {f : ℝ × ℝ → ℝ} {γ : ℝ → ℝ × ℝ} {v : ℝ × ℝ}
    (hab : a < b) (hD : UniqueDiffOn ℝ D) (hf : ContDiffOn ℝ n f D)
    (hγ : ∀ t, HasDerivAt γ v t) (hmap : MapsTo γ (Icc a b) D)
    (hv1 : |v.1| ≤ 1) (hv2 : |v.2| ≤ 1) (hC : 0 ≤ C)
    (hpairs : ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, ∀ w : Fin n → Fin 2,
      |fieldPartial n D f (γ x) w-fieldPartial n D f (γ y) w| ≤ C*|x-y|^β) :
    holderSemi1 β (Icc a b) (iteratedDerivWithin n (f ∘ γ) (Icc a b)) < ⊤ := by
  apply lt_of_le_of_lt (b := ENNReal.ofReal ((2:ℝ)^n*C)) _ ENNReal.ofReal_lt_top
  apply CextO2.holderSemi1_le_of_pair_bound
  intro x hx y hy _
  have hh := Gc226.line_iteratedDerivWithin hD hf hab hγ hmap
  rw [hh n le_rfl x hx,hh n le_rfl y hy]
  have hbound := multilinear_apply_bound
    (iteratedFDerivWithin ℝ n f D (γ x)-iteratedFDerivWithin ℝ n f D (γ y)) hv1 hv2
    (mul_nonneg hC (Real.rpow_nonneg (abs_nonneg _) β)) (hpairs x hx y hy)
  simpa only [sub_apply,mul_assoc] using hbound

end CriticalCollapse.Cxt273
