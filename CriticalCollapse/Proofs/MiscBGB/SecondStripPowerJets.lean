module

public import CriticalCollapse.Proofs.RiiOwnerC.ChartHigherPartials
public import CriticalCollapse.Proofs.MiscBGB.CommonRegionIBounds

@[expose] public section
namespace CriticalCollapse.MiscBGB
open Set

/-- S2-K20 power-chart estimate (arXiv v1 L.1301 and L.1785): a raw jet
with jth derivative bounded by A |v|^(b-j) has its first three outgoing
derivatives in the common chart bounded by A times a constant depending
on n times |V|^(2nb-j). The exact within-domain chain rules include
all lower-order terms. -/
theorem secondStrip_power_chart_jet_bounds {n : ℕ} (hn : 4 ≤ n)
    {D P : Set (ℝ × ℝ)} {f : ℝ × ℝ → ℝ}
    (hD : UniqueDiffOn ℝ D) (hP : UniqueDiffOn ℝ P)
    (hneg : ∀ p ∈ P, p.2 < 0) (hmap : MapsTo (Eiib299.chartW n) P D)
    (hf : ContDiffOn ℝ 3 f D) {p : ℝ × ℝ} (hp : p ∈ P)
    {A b : ℝ} (hA : 0 ≤ A)
    (h₁ : |partialV D f (Eiib299.chartW n p)| ≤ A * |(Eiib299.chartW n p).2|^(b-1))
    (h₂ : |partialV D (partialV D f) (Eiib299.chartW n p)| ≤
      A * |(Eiib299.chartW n p).2|^(b-2))
    (h₃ : |partialV D (partialV D (partialV D f)) (Eiib299.chartW n p)| ≤
      A * |(Eiib299.chartW n p).2|^(b-3)) :
    let F := fun q => f (Eiib299.chartW n q)
    let m : ℝ := 2 * (n : ℝ)
    let B : ℝ := 5 * m^3 * A
    |partialV P F p| ≤ B * |p.2|^(m*b-1) ∧
    |partialV P (partialV P F) p| ≤ B * |p.2|^(m*b-2) ∧
    |partialV P (partialV P (partialV P F)) p| ≤ B * |p.2|^(m*b-3) := by
  intro F m B
  have hnR : (4 : ℝ) ≤ n := by exact_mod_cast hn
  have hm : 1 ≤ m := by dsimp [m]; linarith
  have hm2 : 2 ≤ m := by dsimp [m]; linarith
  have hs : 0 < |p.2| := abs_pos.mpr (hneg p hp).ne
  have hT : |(Eiib299.chartW n p).2| = |p.2| ^ m := by
    change |-(|p.2| ^ (2*n : ℕ))| = _
    rw [abs_neg,abs_of_nonneg (pow_nonneg (abs_nonneg _) _),← Real.rpow_natCast]
    push_cast
    rfl
  have term {x L k j : ℝ} (hL : 0 ≤ L) (hx : |x| ≤ A * |(Eiib299.chartW n p).2|^(b-j)) :
      |L * |p.2|^(m*j-k) * x| ≤ L*A * |p.2|^(m*b-k) := by
    rw [abs_mul,abs_mul, abs_of_nonneg hL,
      abs_of_nonneg (Real.rpow_nonneg hs.le _)]
    calc
      _ ≤ L * |p.2|^(m*j-k) * (A * |(Eiib299.chartW n p).2|^(b-j)) :=
        mul_le_mul_of_nonneg_left hx (by positivity)
      _ = _ := by
        rw [hT,← Real.rpow_mul hs.le]
        calc
          _ = L*A * (|p.2|^(m*j-k) * |p.2|^(m*(b-j))) := by ring
          _ = _ := by rw [← Real.rpow_add hs]; congr 2 <;> ring
  have coeff (k : ℕ) (hk : 1 ≤ k) (hk3 : k ≤ 3) :
      |p.2|^(2*k*n-(3:ℕ)) = |p.2|^(m*(k:ℝ)-3) := by
    have hkn : 2*n ≤ (2*k)*n := Nat.mul_le_mul_right n (by omega)
    rw [← Real.rpow_natCast, Nat.cast_sub (by omega : 3 ≤ 2*k*n)]
    push_cast
    congr 1
    dsimp [m]
    ring
  have e₁ := (RiiOwnerB.chart_partials hP hneg hmap (hf.differentiableOn (by norm_num)) hp).2
  change partialV P F p = _ at e₁
  have e₂ := RiiOwnerC.chart_partialV_second (by omega : 1 ≤ n) hD hP hneg hmap
    (hf.of_le (by norm_num)) hp
  change partialV P (partialV P F) p = _ at e₂
  have e₃ := RiiOwnerC.chart_partialV_third (by omega : 2 ≤ n) hD hP hneg hmap hf hp
  change partialV P (partialV P (partialV P F)) p = _ at e₃
  have ec₁ : |p.2|^(2*n-(1:ℕ)) = |p.2|^(m-1) := by
    rw [← Real.rpow_natCast, Nat.cast_sub (by omega)]
    push_cast
    rfl
  have ec₂ : |p.2|^(2*n-(2:ℕ)) = |p.2|^(m-2) := by
    rw [← Real.rpow_natCast, Nat.cast_sub (by omega)]
    push_cast
    rfl
  have ec₁' : (m * |p.2|^(m-1))^2 = m^2 * |p.2|^(m*2-2) := by
    rw [mul_pow, ← Real.rpow_natCast (|p.2|^(m-1)), ← Real.rpow_mul hs.le]
    norm_num
    rw [show (m-1)*2 = m*2-2 by ring]
    exact Or.inl rfl
  have c₁ : m ≤ 5*m^3 := by nlinarith [mul_nonneg (sub_nonneg.mpr hm) (sq_nonneg m)]
  have c₂ : m*(m-1)+m^2 ≤ 5*m^3 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hm) (sq_nonneg m)]
  have c₃ : m*(m-1)*(m-2)+3*m^2*(m-1)+m^3 ≤ 5*m^3 := by nlinarith
  have h₁' := term (L := m) (k := 1) (j := 1) (by positivity) h₁
  have h₂a := term (L := m*(m-1)) (k := 2) (j := 1)
    (mul_nonneg (by positivity) (sub_nonneg.mpr hm)) h₁
  have h₂b := term (L := m^2) (k := 2) (j := 2) (sq_nonneg m) h₂
  have h₃a := term (L := m*(m-1)*(m-2)) (k := 3) (j := 1)
    (mul_nonneg (mul_nonneg (by positivity) (sub_nonneg.mpr hm)) (sub_nonneg.mpr hm2)) h₁
  have h₃b := term (L := 3*m^2*(m-1)) (k := 3) (j := 2)
    (mul_nonneg (by positivity) (sub_nonneg.mpr hm)) h₂
  have h₃c := term (L := m^3) (k := 3) (j := 3) (by positivity) h₃
  have hcombine {x y z L M N w : ℝ}
      (hx : |x| ≤ L*A*w) (hy : |y| ≤ M*A*w) (hz : |z| ≤ N*A*w)
      (hw : 0 ≤ w) (hc : L+M+N ≤ 5*m^3) : |x-y+z| ≤ B*w := by
    have hxy : |x-y| ≤ |x|+|y| := by simpa [sub_eq_add_neg] using abs_add_le x (-y)
    calc
      _ ≤ |x|+|y|+|z| := (abs_add_le _ _).trans (add_le_add_left hxy _)
      _ ≤ L*A*w+M*A*w+N*A*w := add_le_add (add_le_add hx hy) hz
      _ = (L+M+N)*A*w := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc hA) hw
  refine ⟨?_,?_,?_⟩
  · rw [e₁, ec₁]
    have hh := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right c₁ hA)
      (Real.rpow_nonneg (abs_nonneg p.2) (m*b-1))
    exact (by simpa only [mul_one] using h₁' : _ ≤ m*A*|p.2|^(m*b-1)).trans hh
  · rw [e₂, ec₁, ec₂]
    change |(-m)*(m-1)*|p.2|^(m-2)*_+(m*|p.2|^(m-1))^2*_| ≤ _
    rw [ec₁']
    have h₀ := hcombine (x := 0) (L := 0) (by simp) (by simpa only [mul_one] using h₂a)
      h₂b (by positivity) (by linarith only [c₂])
    simpa only [zero_sub,neg_mul] using h₀
  · rw [e₃]
    have he1 := coeff 1 (by decide) (by decide)
    have he2 := coeff 2 (by decide) (by decide)
    have he3 := coeff 3 (by decide) (by decide)
    norm_num at he1 he2 he3
    rw [he1,he2,he3]
    exact hcombine (by simpa only [mul_one] using h₃a) h₃b h₃c (by positivity) c₃

end CriticalCollapse.MiscBGB
