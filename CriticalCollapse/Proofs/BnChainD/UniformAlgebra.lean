module

public import Mathlib

@[expose] public section

set_option autoImplicit false

namespace CriticalCollapse.BnChainD

open Set Filter Topology

/-- Graph node BNC-07, uniform product convergence
: uniformly convergent bounded real
factors have uniformly convergent products on the common data set. -/
theorem bnc07_uniform_product {X : Type*} {I : Set X}
    {an bn : ℕ → X → ℝ} {a b : X → ℝ} {A B : ℝ}
    (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hab : ∀ x ∈ I, |a x| ≤ A) (hbb : ∀ x ∈ I, |b x| ≤ B)
    (ha : TendstoUniformlyOn an a atTop I) (hb : TendstoUniformlyOn bn b atTop I) :
    TendstoUniformlyOn (fun n x => an n x*bn n x) (fun x => a x*b x) atTop I := by
  rw [Metric.tendstoUniformlyOn_iff] at ha hb ⊢
  intro ε hε
  let δ := min 1 (ε/(2*(A+B+1)))
  have hδ : 0 < δ := lt_min zero_lt_one (by positivity)
  have hδ1 : δ ≤ 1 := min_le_left _ _
  have hδε : δ ≤ ε/(2*(A+B+1)) := min_le_right _ _
  have hsmall : (A+B+1)*δ < ε := by
    have h := (le_div_iff₀ (show 0 < 2*(A+B+1) by positivity)).mp hδε
    nlinarith
  filter_upwards [ha δ hδ,hb δ hδ] with n hnα hnβ x hx
  have hea : |an n x-a x| ≤ δ := by simpa only [Real.dist_eq,abs_sub_comm] using (hnα x hx).le
  have heb : |bn n x-b x| ≤ δ := by simpa only [Real.dist_eq,abs_sub_comm] using (hnβ x hx).le
  have han : |an n x| ≤ A+1 := by
    calc
      |an n x| ≤ |an n x-a x|+|a x| := by simpa using abs_add_le (an n x-a x) (a x)
      _ ≤ δ+A := add_le_add hea (hab x hx)
      _ ≤ A+1 := by linarith
  have hid : an n x*bn n x-a x*b x =
      an n x*(bn n x-b x)+b x*(an n x-a x) := by ring
  rw [Real.dist_eq,abs_sub_comm,hid]
  calc
    |_+_| ≤ |an n x| * |bn n x-b x|+|b x| * |an n x-a x| := by
      simpa only [abs_mul] using abs_add_le
        (an n x*(bn n x-b x)) (b x*(an n x-a x))
    _ ≤ (A+1)*δ+B*δ := add_le_add
      (mul_le_mul han heb (abs_nonneg _) (by positivity))
      (mul_le_mul (hbb x hx) hea (abs_nonneg _) hB)
    _ = (A+B+1)*δ := by ring
    _ < ε := hsmall

/-- Graph node BNC-07, uniform reciprocal convergence
: the common positive lower slope makes
the reciprocal map uniformly continuous along the radial family. -/
theorem bnc07_uniform_reciprocal {X : Type*} {I : Set X} {c : ℝ} (hc : 0 < c)
    {an : ℕ → X → ℝ} {a : X → ℝ}
    (han : ∀ n, ∀ x ∈ I, c ≤ an n x) (hal : ∀ x ∈ I, c ≤ a x)
    (ha : TendstoUniformlyOn an a atTop I) :
    TendstoUniformlyOn (fun n x => (an n x)⁻¹) (fun x => (a x)⁻¹) atTop I := by
  rw [Metric.tendstoUniformlyOn_iff] at ha ⊢
  intro ε hε
  filter_upwards [ha (ε*c^2) (by positivity)] with n hn x hx
  have hnx := hc.trans_le (han n x hx)
  have hax := hc.trans_le (hal x hx)
  have hid : (a x)⁻¹-(an n x)⁻¹ = (an n x-a x)/(a x*an n x) := by field_simp
  rw [Real.dist_eq,hid,abs_div,abs_of_pos (mul_pos hax hnx)]
  apply (div_lt_iff₀ (mul_pos hax hnx)).mpr
  have hlo : c^2 ≤ a x*an n x := by nlinarith [han n x hx,hal x hx]
  have he : |an n x-a x| < ε*c^2 := by simpa only [Real.dist_eq,abs_sub_comm] using hn x hx
  exact he.trans_le (mul_le_mul_of_nonneg_left hlo hε.le)

end CriticalCollapse.BnChainD
