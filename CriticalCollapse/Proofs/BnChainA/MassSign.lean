module

public import CriticalCollapse.Proofs.Elem.BN01
public import Mathlib

@[expose] public section
namespace CriticalCollapse.BnChainA
open Set Filter Topology

/-- Graph node BN-03, strict numerical margin: the displayed leading coefficient has a uniform strictly
negative margin throughout the source range of c squared. -/
theorem bn03_leading_coefficient {a : ℝ} (ha : 0 ≤ a) (ha1 : a ≤ 1) :
    -8/(a+2)+1/4 ≤ (-29/12:ℝ) := by
  have hd : 0 < a+2 := by linarith
  have hh : (8/3:ℝ) ≤ 8/(a+2) := (le_div_iff₀ hd).mpr (by nlinarith)
  rw [neg_div]
  linarith

/-- Graph node BN-03, perturbative numerical margin
: errors below 29/24 preserve strict
negativity of the full mass coefficient. -/
theorem bn03_coefficient_with_error {a e : ℝ}
    (ha : 0 ≤ a) (ha1 : a ≤ 1) (he : |e| ≤ 29/24) :
    -8/(a+2)+1/4+e ≤ (-29/24:ℝ) := by
  have hmain := bn03_leading_coefficient ha ha1
  have he' := (abs_le.mp he).2
  linarith

/-- Graph node BN-03, uniform small-error implication
: the strict sign holds simultaneously
at every V once the O(epsilon) remainder has its source uniform bound.
This is an analytic helper, not a substitute for the full mass and
background predecessor exports. -/
theorem bn03_uniform_mass_sign {a Λ C : ℝ}
    (ha : 0 ≤ a) (ha1 : a ≤ 1) (hΛ : Λ < 0)
    {S : Set ℝ} {m e : ℝ → ℝ → ℝ}
    (herror : ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ V ∈ S, |e ε V| ≤ C*ε)
    (hmass : ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ V ∈ S,
      m ε V-1 = |Λ| * |Elem.uEps ε|^2*(-8/(a+2)+1/4+e ε V)) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ V ∈ S, m ε V < 1 := by
  have ht : Tendsto (fun ε : ℝ => C*ε) (𝓝[>] 0) (𝓝 0) := by
    have hc : Continuous (fun ε : ℝ => C*ε) := by fun_prop
    simpa using (hc.tendsto (0:ℝ)).mono_left nhdsWithin_le_nhds
  have hsmall := ht.eventually (eventually_lt_nhds (by norm_num : (0:ℝ)<29/24))
  filter_upwards [herror,hmass,hsmall,self_mem_nhdsWithin] with ε he hm hC hε V hV
  have hn := bn03_coefficient_with_error ha ha1 ((he V hV).trans hC.le)
  have hU : 0 < |Elem.uEps ε| := abs_pos.mpr (Elem.uEps_neg hε).ne
  have hp : 0 < |Λ| * |Elem.uEps ε|^2 := mul_pos (abs_pos.mpr hΛ.ne) (sq_pos_of_pos hU)
  have hneg : |Λ| * |Elem.uEps ε|^2*(-8/(a+2)+1/4+e ε V) < 0 :=
    mul_neg_of_pos_of_neg hp (by linarith)
  rw [← hm V hV] at hneg
  linarith

/-- Graph node BN-03, monotonicity consequence: the endpoint mass gap transfers to every earlier cone point. -/
theorem bn03_mass_gap_at_earlier_points {a b : ℝ} {m : ℝ → ℝ}
    (hm : MonotoneOn m (Icc a b)) (hb : m b < 1) :
    ∀ v ∈ Icc a b, m v < 1 := by
  intro v hv
  exact (hm hv ⟨hv.1.trans hv.2,le_rfl⟩ hv.2).trans_lt hb

end CriticalCollapse.BnChainA
