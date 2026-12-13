module

public import CriticalCollapse.Proofs.Ext244.Estimates

/- Reused from the partial analytic development, with source references and
within-domain conventions retained. -/

@[expose] public section
namespace CriticalCollapse.Ext244

/-- P52G-LR, an intermediate for P52G-FB (P52-GAPS L85–88):
the reciprocal radii are bounded at the source scale x⁻¹, and their
difference has the relative radius-difference factor. -/
theorem p52gLr_reciprocal_difference {x r s : ℝ} (hx : 0 < x)
    (hr : x/4 ≤ r) (hs : x/4 ≤ s) :
    |r⁻¹| ≤ 4/x ∧ |s⁻¹| ≤ 4/x ∧
      |r⁻¹-s⁻¹| ≤ (16/x^2) * |r-s| := by
  have hr0 : 0 < r := lt_of_lt_of_le (by positivity) hr
  have hs0 : 0 < s := lt_of_lt_of_le (by positivity) hs
  have hir : |r⁻¹| ≤ 4/x := by
    rw [abs_of_pos (inv_pos.mpr hr0)]
    have hh := inv_anti₀ (by positivity : 0 < x/4) hr
    exact hh.trans_eq (by field_simp)
  have his : |s⁻¹| ≤ 4/x := by
    rw [abs_of_pos (inv_pos.mpr hs0)]
    have hh := inv_anti₀ (by positivity : 0 < x/4) hs
    exact hh.trans_eq (by field_simp)
  refine ⟨hir,his,?_⟩
  have he : r⁻¹-s⁻¹ = r⁻¹*s⁻¹*(s-r) := by field_simp
  rw [he,abs_mul,abs_mul,abs_sub_comm s r]
  calc
    _ ≤ (4/x)*(4/x) * |r-s| := by gcongr
    _ = _ := by ring

/-- P52G-LR, an intermediate for P52G-FB (P52-GAPS L85–88):
the rational first-jet telescope, before inserting the normal or mixed
source weights. Only the two source lower radius bounds are needed. -/
theorem p52gLr_quotient_difference {x r s a b : ℝ} (hx : 0 < x)
    (hr : x/4 ≤ r) (hs : x/4 ≤ s) :
    |a/r-b/s| ≤ (4/x) * |a-b|+(16/x^2) * |b| * |r-s| := by
  obtain ⟨hir,_,hid⟩ := p52gLr_reciprocal_difference hx hr hs
  have he : a/r-b/s = (a-b)*r⁻¹+b*(r⁻¹-s⁻¹) := by
    simp only [div_eq_mul_inv]
    ring
  rw [he]
  calc
    _ ≤ |(a-b)*r⁻¹|+|b*(r⁻¹-s⁻¹)| := abs_add_le _ _
    _ = |a-b| * |r⁻¹| + |b| * |r⁻¹-s⁻¹| := by rw [abs_mul,abs_mul]
    _ ≤ |a-b| * (4/x)+|b| * ((16/x^2) * |r-s|) := by gcongr
    _ = _ := by ring

/-- P52G-LR, an intermediate for P52G-FB (P52-GAPS L85–88):
the scaled quotient-difference estimate used for both the first normal
log-radius jet and the zeroth mixed log-radius jet. -/
theorem p52gLr_quotient_weight {x r s a b V A B D q δ : ℝ}
    (hx : 0 < x) (hr : x/4 ≤ r) (hs : x/4 ≤ s)
    (hA : 0 ≤ A)
    (hb : |b| ≤ A*x^q)
    (hd : |a-b| ≤ B*V*x^(q+δ))
    (hrd : |r-s| ≤ D*V*x^(1+δ)) :
    |a/r-b/s| ≤ (4*B+16*A*D)*V*x^(q+δ-1) := by
  have hx0 := hx.ne'
  have h1 : (4/x)*(B*V*x^(q+δ)) = 4*B*V*x^(q+δ-1) := by
    rw [Real.rpow_sub hx,Real.rpow_one]
    ring
  have h2 : (16/x^2)*(A*x^q)*(D*V*x^(1+δ)) =
      16*A*D*V*x^(q+δ-1) := by
    have he : x^q*x^(1+δ) = x^(q+δ-1)*x^2 := by
      rw [← Real.rpow_add hx,← Real.rpow_natCast,← Real.rpow_add hx]
      congr 1
      ring
    calc
      _ = (16*A*D*V)*(x^q*x^(1+δ))/x^2 := by ring
      _ = _ := by rw [he]; field_simp
  calc
    _ ≤ (4/x) * |a-b|+(16/x^2) * |b| * |r-s| := p52gLr_quotient_difference hx hr hs
    _ ≤ (4/x)*(B*V*x^(q+δ))+(16/x^2)*(A*x^q)*(D*V*x^(1+δ)) := by gcongr
    _ = _ := by rw [h1,h2]; ring

/-- P52G-LR, an intermediate for P52G-FB (P52-GAPS L88):
the exact N C^N rho product-of-scales estimate for a telescoped monomial.
This is the source algebraic step in the all-order Faà di Bruno argument;
the scales and the relative difference factor may vanish. -/
theorem p52gLr_product_difference {ι : Type*} (s : Finset ι)
    (a b scale : ι → ℝ) {C ρ : ℝ} (hC : 0 ≤ C) (hρ : 0 ≤ ρ)
    (hscale : ∀ j ∈ s, 0 ≤ scale j)
    (ha : ∀ j ∈ s, |a j| ≤ C*scale j)
    (hb : ∀ j ∈ s, |b j| ≤ C*scale j)
    (hd : ∀ j ∈ s, |a j-b j| ≤ C*ρ*scale j) :
    |(∏ j ∈ s, a j)-(∏ j ∈ s, b j)| ≤
      (s.card:ℝ)*C^s.card*ρ*(∏ j ∈ s, scale j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    have hsi : ∀ j ∈ s, j ∈ insert i s := fun j hj => Finset.mem_insert_of_mem hj
    have hscaleS : ∀ j ∈ s, 0 ≤ scale j := fun j hj => hscale j (hsi j hj)
    have haS : ∀ j ∈ s, |a j| ≤ C*scale j := fun j hj => ha j (hsi j hj)
    have hbS : ∀ j ∈ s, |b j| ≤ C*scale j := fun j hj => hb j (hsi j hj)
    have hdS : ∀ j ∈ s, |a j-b j| ≤ C*ρ*scale j := fun j hj => hd j (hsi j hj)
    have hscalei : 0 ≤ scale i := hscale i (Finset.mem_insert_self _ _)
    have hpS : 0 ≤ ∏ j ∈ s, scale j := Finset.prod_nonneg hscaleS
    have hp : |∏ j ∈ s, a j| ≤ C^s.card*(∏ j ∈ s, scale j) := by
      rw [Finset.abs_prod]
      calc
        _ ≤ ∏ j ∈ s, C*scale j := Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) haS
        _ = _ := by rw [Finset.prod_mul_distrib]; simp
    have hprev := ih hscaleS haS hbS hdS
    have hiS : i ∈ insert i s := Finset.mem_insert_self _ _
    have htel : a i*(∏ j ∈ s, a j)-b i*(∏ j ∈ s, b j) =
        (a i-b i)*(∏ j ∈ s, a j)+b i*((∏ j ∈ s, a j)-(∏ j ∈ s, b j)) := by ring
    rw [Finset.prod_insert hi,Finset.prod_insert hi,htel]
    calc
      _ ≤ |(a i-b i)*(∏ j ∈ s, a j)|+
          |b i*((∏ j ∈ s, a j)-(∏ j ∈ s, b j))| := abs_add_le _ _
      _ = |a i-b i| * |∏ j ∈ s, a j|+
          |b i| * |(∏ j ∈ s, a j)-(∏ j ∈ s, b j)| := by rw [abs_mul,abs_mul]
      _ ≤ (C*ρ*scale i)*(C^s.card*(∏ j ∈ s, scale j))+
          (C*scale i)*((s.card:ℝ)*C^s.card*ρ*(∏ j ∈ s, scale j)) := by
        apply add_le_add
        · exact mul_le_mul (hd i hiS) hp (abs_nonneg _) (by positivity)
        · exact mul_le_mul (hb i hiS) hprev (abs_nonneg _) (by positivity)
      _ = _ := by rw [Finset.card_insert_of_notMem hi,Finset.prod_insert hi,pow_succ]; push_cast; ring

end CriticalCollapse.Ext244
