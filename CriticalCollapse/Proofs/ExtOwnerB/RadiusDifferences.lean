module

public import CriticalCollapse.Proofs.ExtOwnerB.CrossProducts
public import CriticalCollapse.Proofs.ExtOwnerB.RadiusIncrement

@[expose] public section
namespace CriticalCollapse.ExtOwnerB
open Set

/-- Graph node P5IMP-DA1, analytic commutation step
(P51-P52-IMPROVE L216–225): the difference of the two actual Ray
equations is bounded using the common difference weight. -/
theorem radius_difference_source_bound {I J : Set ℝ} {k m : ℕ}
    {Λ x V w d R L P Cᵣ Cₗ Cφ : ℝ} {Ω r φ Ω₀ r₀ φ₀ : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (hJ : J.OrdConnected) (hJn : J.Nontrivial)
    (hs : IsDoubleNullSolution k Λ (I ×ˢ J) Ω r φ)
    (hs₀ : IsDoubleNullSolution k Λ (I ×ˢ J) Ω₀ r₀ φ₀)
    (hm : m+1 ≤ k) (hp : p ∈ I ×ˢ J)
    (hx : 0 < x) (hV : 0 ≤ V) (hP : 0 ≤ P) (hCφ : 0 ≤ Cφ)
    (hr : ∀ j ≤ m+1,
      |((partialV (I ×ˢ J))^[j] r) p| ≤ R*x^((j:ℝ)*w+1) ∧
      |((partialV (I ×ˢ J))^[j] r₀) p| ≤ R*x^((j:ℝ)*w+1))
    (hl : ∀ j : ℕ, 1 ≤ j → j ≤ m+1 → |((partialV (I ×ˢ J))^[j] (fun z => Real.log (Ω z))) p| ≤ L*x^((j:ℝ)*w) ∧
      |((partialV (I ×ˢ J))^[j] (fun z => Real.log (Ω₀ z))) p| ≤ L*x^((j:ℝ)*w))
    (hφ : ∀ j : ℕ, 1 ≤ j → j ≤ m+1 → |((partialV (I ×ˢ J))^[j] φ) p| ≤ P*x^((j:ℝ)*w) ∧
      |((partialV (I ×ˢ J))^[j] φ₀) p| ≤ P*x^((j:ℝ)*w))
    (hdr : ∀ j ≤ m+1,
      |((partialV (I ×ˢ J))^[j] r) p-((partialV (I ×ˢ J))^[j] r₀) p| ≤
        Cᵣ*V*x^((j:ℝ)*w+1+d))
    (hdl : ∀ j : ℕ, 1 ≤ j → j ≤ m+1 →
      |((partialV (I ×ˢ J))^[j] (fun z => Real.log (Ω z))) p-
        ((partialV (I ×ˢ J))^[j] (fun z => Real.log (Ω₀ z))) p| ≤
        Cₗ*V*x^((j:ℝ)*w+d))
    (hdφ : ∀ j : ℕ, 1 ≤ j → j ≤ m+1 →
      |((partialV (I ×ˢ J))^[j] φ) p-((partialV (I ×ˢ J))^[j] φ₀) p| ≤
        Cφ*V*x^((j:ℝ)*w+d)) :
    |((partialV (I ×ˢ J))^[m+2] r) p-((partialV (I ×ˢ J))^[m+2] r₀) p| ≤
      ((2:ℝ)^m*(L*Cᵣ+R*Cₗ)+
        (2:ℝ)^m*(R*((2:ℝ)^m*(P*Cφ+P*Cφ))+((2:ℝ)^m*P*P)*Cᵣ))*
        V*x^(((m:ℝ)+2)*w+1+d) := by
  let D := I ×ˢ J
  let l := fun z => Real.log (Ω z)
  let l₀ := fun z => Real.log (Ω₀ z)
  have hD := hs.2.1
  have hlk : ContDiffOn ℝ k l D := hs.2.2.1.log (fun z hz => (hs.2.2.2.2.2.1 z hz).ne')
  have hlk₀ : ContDiffOn ℝ k l₀ D := hs₀.2.2.1.log (fun z hz => (hs₀.2.2.2.2.2.1 z hz).ne')
  have hlv : ContDiffOn ℝ m (partialV D l) D := Calc.contDiffOn_partialV hD (hlk.of_le (by exact_mod_cast hm))
  have hlv₀ : ContDiffOn ℝ m (partialV D l₀) D := Calc.contDiffOn_partialV hD (hlk₀.of_le (by exact_mod_cast hm))
  have hrv : ContDiffOn ℝ m (partialV D r) D := Calc.contDiffOn_partialV hD (hs.2.2.2.1.of_le (by norm_cast; omega))
  have hrv₀ : ContDiffOn ℝ m (partialV D r₀) D := Calc.contDiffOn_partialV hD (hs₀.2.2.2.1.of_le (by norm_cast; omega))
  have hφv : ContDiffOn ℝ m (partialV D φ) D := Calc.contDiffOn_partialV hD (hs.2.2.2.2.1.of_le (by exact_mod_cast hm))
  have hφv₀ : ContDiffOn ℝ m (partialV D φ₀) D := Calc.contDiffOn_partialV hD (hs₀.2.2.2.2.1.of_le (by exact_mod_cast hm))
  have hrm : ContDiffOn ℝ m r D := hs.2.2.2.1.of_le (by norm_cast; omega)
  have hrm₀ : ContDiffOn ℝ m r₀ D := hs₀.2.2.2.1.of_le (by norm_cast; omega)
  have hpb (j : ℕ) (hj : j ≤ m) :
      |((partialV D)^[j] (partialV D φ)) p| ≤ P*x^((j:ℝ)*w+w) ∧
      |((partialV D)^[j] (partialV D φ₀)) p| ≤ P*x^((j:ℝ)*w+w) := by
    simpa only [Function.iterate_succ_apply,Nat.cast_add,Nat.cast_one,add_mul,one_mul]
      using hφ (j+1) (by omega) (by omega)
  have hpd (j : ℕ) (hj : j ≤ m) :
      |((partialV D)^[j] (partialV D φ)) p-((partialV D)^[j] (partialV D φ₀)) p| ≤
        Cφ*V*x^((j:ℝ)*w+w+d) := by
    simpa only [Function.iterate_succ_apply,Nat.cast_add,Nat.cast_one,add_mul,one_mul,add_assoc]
      using hdφ (j+1) (by omega) (by omega)
  have hfirst := normal_cross_product_bound (V := V) (C := Cₗ) (E := Cᵣ) (a := w) (b := w+1) (d := d)
    hJ hJn hD hlv hrv hlv₀ hrv₀ hp hx
    (fun j hj => by simpa only [Function.iterate_succ_apply,Nat.cast_add,Nat.cast_one,add_mul,one_mul]
      using (hl (j+1) (by omega) (by omega)).1)
    (fun j hj => shifted_weight (by simpa only [Nat.cast_add,Nat.cast_one] using (hr (j+1) (by omega)).2))
    (fun j hj => by simpa only [Function.iterate_succ_apply,Nat.cast_add,Nat.cast_one,add_mul,one_mul,add_assoc]
      using (hdl (j+1) (by omega) (by omega)))
    (fun j hj => by simpa only [Function.iterate_succ_apply,Nat.cast_add,Nat.cast_one,add_mul,one_mul,add_assoc]
      using (hdr (j+1) (by omega)))
  have hsqb (j : ℕ) (hj : j ≤ m) :
      |((partialV D)^[j] (fun z => partialV D φ₀ z*partialV D φ₀ z)) p| ≤
        ((2:ℝ)^m*P*P)*x^((j:ℝ)*w+(w+w)) := by
    have hh := normal_product_bound hJ hJn hD
      (hφv₀.of_le (by exact_mod_cast hj)) (hφv₀.of_le (by exact_mod_cast hj)) hp hx
      (fun a ha => (hpb a (ha.trans hj)).2) (fun a ha => (hpb a (ha.trans hj)).2)
    apply hh.trans
    simp only [add_assoc]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hj) hP) hP) (Real.rpow_nonneg hx.le _)
  have hsqd (j : ℕ) (hj : j ≤ m) :
      |((partialV D)^[j] (fun z => partialV D φ z*partialV D φ z)) p-
        ((partialV D)^[j] (fun z => partialV D φ₀ z*partialV D φ₀ z)) p| ≤
        ((2:ℝ)^m*(P*Cφ+P*Cφ))*V*x^((j:ℝ)*w+(w+w)+d) := by
    have hh := normal_cross_product_bound (V := V) (C := Cφ) (E := Cφ) (a := w) (b := w) (d := d)
      hJ hJn hD (hφv.of_le (by exact_mod_cast hj)) (hφv.of_le (by exact_mod_cast hj))
      (hφv₀.of_le (by exact_mod_cast hj)) (hφv₀.of_le (by exact_mod_cast hj)) hp hx
      (fun a ha => (hpb a (ha.trans hj)).1) (fun a ha => (hpb a (ha.trans hj)).2)
      (fun a ha => hpd a (ha.trans hj)) (fun a ha => hpd a (ha.trans hj))
    apply hh.trans
    simp only [add_assoc]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hj)
        (by positivity : 0 ≤ P*Cφ+P*Cφ)) hV) (Real.rpow_nonneg hx.le _)
  have hsecond := normal_cross_product_bound (V := V) (C := Cᵣ)
    (E := (2:ℝ)^m*(P*Cφ+P*Cφ)) (a := 1) (b := w+w) (d := d)
    hJ hJn hD hrm (hφv.mul hφv) hrm₀ (hφv₀.mul hφv₀) hp hx
    (fun j hj => (hr j (by omega)).1) hsqb (fun j hj => hdr j (by omega)) hsqd
  rw [normal_radius_source hs hm hp,normal_radius_source hs₀ hm hp]
  have he₁ : (m:ℝ)*w+w+(w+1)+d = ((m:ℝ)+2)*w+1+d := by ring
  have he₂ : (m:ℝ)*w+1+(w+w)+d = ((m:ℝ)+2)*w+1+d := by ring
  rw [he₁] at hfirst
  rw [he₂] at hsecond
  calc
    _ ≤ |((partialV D)^[m] (fun z => partialV D l z*partialV D r z)) p-
          ((partialV D)^[m] (fun z => partialV D l₀ z*partialV D r₀ z)) p|+
        |((partialV D)^[m] (fun z => r z*(partialV D φ z*partialV D φ z))) p-
          ((partialV D)^[m] (fun z => r₀ z*(partialV D φ₀ z*partialV D φ₀ z))) p| := by
      rw [show ∀ a b c d : ℝ, a-b-(c-d)=(a-c)-(b-d) from fun a b c d => by ring]
      exact abs_sub _ _
    _ ≤ _ := by nlinarith [hfirst,hsecond]

end CriticalCollapse.ExtOwnerB
