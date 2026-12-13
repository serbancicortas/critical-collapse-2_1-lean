module

public import CriticalCollapse.Proofs.Elem.BN01
public import Mathlib.Topology.UniformSpace.UniformConvergence

@[expose] public section
namespace CriticalCollapse.BnChainA
open Set Filter Topology

/-- Graph node BN-10#i, exact power calculation: the exponentially small cutoff contributes the entire nontrivial
limit of the outgoing Jacobian. -/
theorem bn10i_cutoff_power {ε : ℝ} (hε : 0 < ε) (a : ℝ) :
    |Elem.uEps ε| ^ ((a+2)*(ε*(2-ε))) = (2:ℝ)^(-(a+2)*(2-ε)) := by
  rw [Elem.bn01_abs_rpow]
  congr 1
  field_simp [hε.ne']

/-- Graph node BN-10#i, scalar comparison functions: every fixed positive coefficient disappears in the small power. -/
theorem bn10i_comparison_limit {A : ℝ} (hA : 0 < A) (a : ℝ) :
    Tendsto (fun ε : ℝ =>
      A^(ε*(2-ε))*(2:ℝ)^(-(a+2)*(2-ε)))
      (𝓝[>] 0) (𝓝 ((4:ℝ)^(-(a+2)))) := by
  have ht : Tendsto (fun ε : ℝ => ε) (𝓝[>] 0) (𝓝 0) :=
    (continuous_id.tendsto (0:ℝ)).mono_left nhdsWithin_le_nhds
  have hs : Tendsto (fun ε : ℝ => ε*(2-ε)) (𝓝[>] 0) (𝓝 0) := by
    simpa using ht.mul (tendsto_const_nhds.sub ht)
  have he : Tendsto (fun ε : ℝ => -(a+2)*(2-ε))
      (𝓝[>] 0) (𝓝 (-(a+2)*2)) := by
    simpa using tendsto_const_nhds.mul (tendsto_const_nhds.sub ht)
  have h1 := (tendsto_const_nhds :
    Tendsto (fun _ : ℝ => A) (𝓝[>] 0) (𝓝 A)).rpow hs (Or.inl hA.ne')
  have h2 := (tendsto_const_nhds :
    Tendsto (fun _ : ℝ => (2:ℝ)) (𝓝[>] 0) (𝓝 2)).rpow he (Or.inl (by norm_num))
  have hid : (2:ℝ)^(-(a+2)*2) = (4:ℝ)^(-(a+2)) := by
    rw [show (4:ℝ) = (2:ℝ)^(2:ℝ) by norm_num,
      ← Real.rpow_mul (by norm_num : (0:ℝ) ≤ 2)]
    congr 1
    ring
  simpa only [Real.rpow_zero, one_mul, hid] using h1.mul h2

/-- Graph node BN-10#i, analytic comparison step: fixed two-sided bounds on the coefficient of the cutoff power
give bounds for the actual Jacobian. This is an analytic helper; its
comparison premises are not presented as a full B0-BG predecessor. -/
theorem bn10i_power_sandwich {a A B ε b : ℝ}
    (hA : 0 < A) (hε : 0 < ε) (hε2 : ε < 2)
    (hlo : A*|Elem.uEps ε|^(a+2) ≤ b)
    (hhi : b ≤ B*|Elem.uEps ε|^(a+2)) :
    A^(ε*(2-ε))*(2:ℝ)^(-(a+2)*(2-ε)) ≤ b^(ε*(2-ε)) ∧
    b^(ε*(2-ε)) ≤ B^(ε*(2-ε))*(2:ℝ)^(-(a+2)*(2-ε)) := by
  have hU : 0 < |Elem.uEps ε| := abs_pos.mpr (Elem.uEps_neg hε).ne
  have hs : 0 ≤ ε*(2-ε) := by positivity
  have hb : 0 < b := (mul_pos hA (Real.rpow_pos_of_pos hU _)).trans_le hlo
  have hB : 0 < B := by
    have hp : 0 < B*|Elem.uEps ε|^(a+2) := hb.trans_le hhi
    exact (mul_pos_iff_of_pos_right (Real.rpow_pos_of_pos hU _)).mp hp
  constructor
  · have h := Real.rpow_le_rpow (by positivity : 0 ≤ A*|Elem.uEps ε|^(a+2)) hlo hs
    rw [Real.mul_rpow hA.le (Real.rpow_nonneg hU.le _),
      ← Real.rpow_mul hU.le, bn10i_cutoff_power hε a] at h
    exact h
  · have h := Real.rpow_le_rpow hb.le hhi hs
    rw [Real.mul_rpow hB.le (Real.rpow_nonneg hU.le _),
      ← Real.rpow_mul hU.le, bn10i_cutoff_power hε a] at h
    exact h

/-- Graph node BN-10#i, uniform analytic step: the comparison constants are fixed before epsilon and V, so
the squeezed Jacobians converge uniformly. No higher chart derivative
is asserted by this lemma. -/
theorem bn10i_uniform_limit_of_comparison {a A B : ℝ}
    (hA : 0 < A) (hB : 0 < B) {S : Set ℝ} {b : ℝ → ℝ → ℝ}
    (hbound : ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ V ∈ S,
      A*|Elem.uEps ε|^(a+2) ≤ b ε V ∧ b ε V ≤ B*|Elem.uEps ε|^(a+2)) :
    TendstoUniformlyOn (fun ε V => (b ε V)^(ε*(2-ε)))
      (fun _ => (4:ℝ)^(-(a+2))) (𝓝[>] 0) S := by
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro δ hδ
  have hlo := (bn10i_comparison_limit hA a).eventually
    (eventually_gt_nhds (show (4:ℝ)^(-(a+2))-δ < (4:ℝ)^(-(a+2)) by linarith))
  have hhi := (bn10i_comparison_limit hB a).eventually
    (eventually_lt_nhds (show (4:ℝ)^(-(a+2)) < (4:ℝ)^(-(a+2))+δ by linarith))
  have hε2 : ∀ᶠ ε : ℝ in 𝓝[>] 0, ε < 2 :=
    (eventually_lt_nhds (by norm_num : (0:ℝ)<2)).filter_mono nhdsWithin_le_nhds
  filter_upwards [hbound,hlo,hhi,self_mem_nhdsWithin,hε2] with ε hb hl hh hε he2 V hV
  obtain ⟨hlb,hub⟩ := bn10i_power_sandwich hA hε he2 (hb V hV).1 (hb V hV).2
  rw [Real.dist_eq,abs_lt]
  constructor <;> linarith

/-- Graph node BN-10#i, positive comparison constants: uniform convergence to the positive constant gives one
epsilon threshold and two constants valid at every V. -/
theorem bn10i_positive_bounds_of_uniform_limit {a : ℝ} {S : Set ℝ}
    {j : ℝ → ℝ → ℝ}
    (hj : TendstoUniformlyOn j (fun _ => (4:ℝ)^(-(a+2))) (𝓝[>] 0) S) :
    ∃ εStar > 0, ∃ κ₁ > 0, ∃ κ₂ > 0,
      ∀ ε ∈ Ioo 0 εStar, ∀ V ∈ S, κ₁ ≤ j ε V ∧ j ε V ≤ κ₂ := by
  let L := (4:ℝ)^(-(a+2))
  have hL : 0 < L := Real.rpow_pos_of_pos (by norm_num) _
  have he := Metric.tendstoUniformlyOn_iff.mp hj (L/2) (by positivity)
  obtain ⟨εStar,hεStar,hall⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp he
  refine ⟨εStar,hεStar,L/2,by positivity,2*L,by positivity,?_⟩
  intro ε hε V hV
  have hd := hall hε V hV
  rw [Real.dist_eq,abs_lt] at hd
  dsimp only [L] at *
  constructor <;> linarith [hd.1,hd.2]

/-- Graph node BN-10#i, background quotient calculation
(Prop. 5.1 lapse/radius bounds): two-sided
lapse and radius-slope bounds give the needed comparison for the base
of the small power, with constants independent of epsilon and V. -/
theorem bn10i_base_comparison {U a κ C Ω R : ℝ}
    (hU : 0 < U) (hκ : 0 < κ) (hC : 0 < C)
    (hΩlo : C⁻¹*U^a ≤ Ω) (hΩhi : Ω ≤ C*U^a)
    (hRlo : κ/4*U^(a+2) ≤ R) (hRhi : R ≤ C*U^(a+2)) :
    κ/(2*C)*U^(a+2) ≤ 2*U^a/(Ω/R) ∧
      2*U^a/(Ω/R) ≤ 2*C^2*U^(a+2) := by
  have hUa : 0 < U^a := Real.rpow_pos_of_pos hU _
  have hUp : 0 < U^(a+2) := Real.rpow_pos_of_pos hU _
  have hΩ : 0 < Ω := (mul_pos (inv_pos.mpr hC) hUa).trans_le hΩlo
  have hR : 0 < R := (mul_pos (by positivity : 0 < κ/4) hUp).trans_le hRlo
  rw [div_div_eq_mul_div]
  constructor
  · apply (le_div_iff₀ hΩ).mpr
    calc
      κ/(2*C)*U^(a+2)*Ω ≤ κ/(2*C)*U^(a+2)*(C*U^a) := by gcongr
      _ = 2*U^a*(κ/4*U^(a+2)) := by field_simp; ring
      _ ≤ 2*U^a*R := by gcongr
  · apply (div_le_iff₀ hΩ).mpr
    calc
      2*U^a*R ≤ 2*U^a*(C*U^(a+2)) := by gcongr
      _ = 2*C^2*U^(a+2)*(C⁻¹*U^a) := by field_simp
      _ ≤ 2*C^2*U^(a+2)*Ω := by gcongr

end CriticalCollapse.BnChainA
