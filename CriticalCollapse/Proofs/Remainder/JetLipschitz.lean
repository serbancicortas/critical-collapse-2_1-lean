module

public import Mathlib

@[expose] public section
namespace CriticalCollapse.Remainder
open Set

/-- EXT-BD2, EXTE-CLOSE §§5.2–5.3: a smooth rational jet conversion
has one Lipschitz constant on a bounded box with positive denominators.
The constant is chosen before both jets and their difference size. -/
theorem positive_jet_lipschitz {n m : ℕ} {C : ℝ} (hC : 0 < C)
    (P : Finset (Fin n)) (F : (Fin n → ℝ) → (Fin m → ℝ))
    (hF : ContDiffOn ℝ 1 F {z | ∀ i ∈ P, 0 < z i}) :
    ∃ K > 0, ∀ z z' : Fin n → ℝ,
      (∀ i, |z i| ≤ C) → (∀ i, |z' i| ≤ C) →
      (∀ i ∈ P, C⁻¹ ≤ z i) → (∀ i ∈ P, C⁻¹ ≤ z' i) →
      ∀ d ≥ 0, (∀ i, |z' i-z i| ≤ d) →
      (∀ j, |F z j| ≤ K) ∧ (∀ j, |F z' j-F z j| ≤ K*d) := by
  classical
  let lo : Fin n → ℝ := fun i => if i ∈ P then C⁻¹ else -C
  let hi : Fin n → ℝ := fun _ => C
  let S := Icc lo hi
  let O : Set (Fin n → ℝ) := {z | ∀ i ∈ P, 0 < z i}
  have hOpen : IsOpen O := by
    have H : IsOpen (⋂ i ∈ P, {z : Fin n → ℝ | 0 < z i}) :=
      isOpen_biInter_finset fun i _ => isOpen_lt continuous_const (continuous_apply i)
    simpa only [O, ofPred_forall] using H
  have hSO : S ⊆ O := by
    intro z hz i hiP
    exact (inv_pos.mpr hC).trans_le (by simpa [lo, hiP] using hz.1 i)
  have hS : IsCompact S := isCompact_Icc
  obtain ⟨B,hB⟩ := hS.exists_bound_of_continuousOn (hF.continuousOn.mono hSO)
  obtain ⟨L,hL⟩ := hS.exists_bound_of_continuousOn
    ((hF.continuousOn_fderiv_of_isOpen hOpen le_rfl).mono hSO)
  let K := 1+|B|+|L|
  have hK : 0 < K := by dsimp [K]; positivity
  have hBK : B ≤ K := by dsimp [K]; linarith [le_abs_self B, abs_nonneg L]
  have hLK : L ≤ K := by dsimp [K]; linarith [le_abs_self L, abs_nonneg B]
  refine ⟨K,hK,?_⟩
  intro z z' hz hz' hp hp' d hd hdiff
  have mem {v : Fin n → ℝ} (hv : ∀ i, |v i| ≤ C)
      (hvP : ∀ i ∈ P, C⁻¹ ≤ v i) : v ∈ S := by
    constructor
    · intro i
      by_cases hiP : i ∈ P
      · simpa [lo,hiP] using hvP i hiP
      · simpa [lo,hiP] using (abs_le.mp (hv i)).1
    · intro i
      exact (abs_le.mp (hv i)).2
  have hzS := mem hz hp
  have hz'S := mem hz' hp'
  have hn : ‖z'-z‖ ≤ d := by
    apply (pi_norm_le_iff_of_nonneg hd).mpr
    intro i
    simpa only [Pi.sub_apply,Real.norm_eq_abs] using hdiff i
  have hbound : ‖F z'-F z‖ ≤ K*d := by
    have H := (convex_Icc lo hi).norm_image_sub_le_of_norm_fderiv_le
      (fun v hv => (hF.differentiableOn one_ne_zero v (hSO hv)).differentiableAt
        (hOpen.mem_nhds (hSO hv))) hL hzS hz'S
    exact H.trans (mul_le_mul hLK hn (norm_nonneg _) hK.le)
  constructor
  · intro j
    exact (norm_le_pi_norm (F z) j).trans ((hB z hzS).trans hBK)
  · intro j
    exact (norm_le_pi_norm (F z'-F z) j).trans hbound

end CriticalCollapse.Remainder
