module

public import CriticalCollapse.Proofs.ExtOwnerB.ProductDifferences
public import CriticalCollapse.Proofs.ExtOwnerB.Radius

@[expose] public section
namespace CriticalCollapse.ExtOwnerB
open Set

/-- Graph nodes P5IMP-W and P5IMP-DA1, equation step
(P51-P52-IMPROVE L133–139, L216–225): the commuted Ray equation
on a closed rectangle, with all derivatives taken within that rectangle. -/
theorem normal_radius_source {I J : Set ℝ} {k m : ℕ} {Λ : ℝ}
    {Ω r φ : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (hs : IsDoubleNullSolution k Λ (I ×ˢ J) Ω r φ)
    (hm : m+1 ≤ k) (hp : p ∈ I ×ˢ J) :
    ((partialV (I ×ˢ J))^[m+2] r) p =
      ((partialV (I ×ˢ J))^[m]
        (fun q => partialV (I ×ˢ J) (fun z => Real.log (Ω z)) q*
          partialV (I ×ˢ J) r q)) p-
      ((partialV (I ×ˢ J))^[m]
        (fun q => r q*(partialV (I ×ˢ J) φ q*partialV (I ×ˢ J) φ q))) p := by
  let D := I ×ˢ J
  let l := fun q => Real.log (Ω q)
  have hD := hs.2.1
  have hl : ContDiffOn ℝ k l D :=
    hs.2.2.1.log (fun q hq => (hs.2.2.2.2.2.1 q hq).ne')
  have hlv : ContDiffOn ℝ m (partialV D l) D :=
    Calc.contDiffOn_partialV hD (hl.of_le (by exact_mod_cast hm))
  have hrv : ContDiffOn ℝ m (partialV D r) D :=
    Calc.contDiffOn_partialV hD (hs.2.2.2.1.of_le (by norm_cast; omega))
  have hφv : ContDiffOn ℝ m (partialV D φ) D :=
    Calc.contDiffOn_partialV hD (hs.2.2.2.2.1.of_le (by exact_mod_cast hm))
  have hr : ContDiffOn ℝ m r D := hs.2.2.2.1.of_le (by norm_cast; omega)
  have he : EqOn (partialV D (partialV D r))
      (fun q => partialV D l q*partialV D r q-r q*(partialV D φ q*partialV D φ q)) D := by
    intro q hq
    have hh := (BPIds2.gt04_constraints_of_ray hD
      (hs.2.2.2.1.of_le (by have := hs.1; norm_cast; omega))
      (hs.2.2.1.of_le (by have := hs.1; norm_cast; omega)) hq
      (hs.2.2.2.2.2.1 q hq) (hs.2.2.2.2.2.2 q hq).2.2.2.1
      (hs.2.2.2.2.2.2 q hq).2.2.2.2).2
    dsimp only [GT03.constraintV] at hh
    dsimp only [l]
    nlinarith only [hh]
  have he' := Calc.iterate_partialV_congr m he hp
  rw [← Function.iterate_succ_apply,← Function.iterate_succ_apply,
    Cm232.normal_sub hD m (hlv.mul hrv) (hr.mul (hφv.mul hφv)) hp] at he'
  exact he'

/-- Graph node P5IMP-W, analytic step (P51-P52-IMPROVE L160–165):
PA's radius increments, A2w and the low scalar increments give every
higher A1w increment directly by the commuted Ray equation. The
coefficient depends only on the number of commutations and jet bounds. -/
theorem radius_higher_increment {I J : Set ℝ} {k m : ℕ}
    {Λ x V w R L P Cᵣ Cₗ Cφ : ℝ} {Ω r φ : ℝ × ℝ → ℝ} {p q : ℝ × ℝ}
    (hJ : J.OrdConnected) (hJn : J.Nontrivial)
    (hs : IsDoubleNullSolution k Λ (I ×ˢ J) Ω r φ)
    (hm : m+1 ≤ k) (hp : p ∈ I ×ˢ J) (hq : q ∈ I ×ˢ J)
    (hx : 0 < x) (hV : 0 ≤ V) (hP : 0 ≤ P) (hCφ : 0 ≤ Cφ)
    (hr : ∀ j ≤ m+1, ∀ z ∈ ({p,q} : Set (ℝ × ℝ)),
      |((partialV (I ×ˢ J))^[j] r) z| ≤ R*x^((j:ℝ)*w+1))
    (hl : ∀ j : ℕ, 1 ≤ j → j ≤ m+1 → ∀ z ∈ ({p,q} : Set (ℝ × ℝ)),
      |((partialV (I ×ˢ J))^[j] (fun z => Real.log (Ω z))) z| ≤ L*x^((j:ℝ)*w))
    (hφ : ∀ j : ℕ, 1 ≤ j → j ≤ m+1 → ∀ z ∈ ({p,q} : Set (ℝ × ℝ)),
      |((partialV (I ×ˢ J))^[j] φ) z| ≤ P*x^((j:ℝ)*w))
    (hdr : ∀ j ≤ m+1,
      |((partialV (I ×ˢ J))^[j] r) p-((partialV (I ×ˢ J))^[j] r) q| ≤
        Cᵣ*V*x^(((j:ℝ)+1)*w+1))
    (hdl : ∀ j : ℕ, 1 ≤ j → j ≤ m+1 →
      |((partialV (I ×ˢ J))^[j] (fun z => Real.log (Ω z))) p-
        ((partialV (I ×ˢ J))^[j] (fun z => Real.log (Ω z))) q| ≤
        Cₗ*V*x^(((j:ℝ)+1)*w))
    (hdφ : ∀ j : ℕ, 1 ≤ j → j ≤ m+1 →
      |((partialV (I ×ˢ J))^[j] φ) p-((partialV (I ×ˢ J))^[j] φ) q| ≤
        Cφ*V*x^(((j:ℝ)+1)*w)) :
    |((partialV (I ×ˢ J))^[m+2] r) p-((partialV (I ×ˢ J))^[m+2] r) q| ≤
      ((2:ℝ)^m*(L*Cᵣ+R*Cₗ)+
        (2:ℝ)^m*(R*((2:ℝ)^m*(P*Cφ+P*Cφ))+((2:ℝ)^m*P*P)*Cᵣ))*
        V*x^(((m:ℝ)+3)*w+1) := by
  let D := I ×ˢ J
  let l := fun z => Real.log (Ω z)
  have hD := hs.2.1
  have hlk : ContDiffOn ℝ k l D :=
    hs.2.2.1.log (fun z hz => (hs.2.2.2.2.2.1 z hz).ne')
  have hlv : ContDiffOn ℝ m (partialV D l) D :=
    Calc.contDiffOn_partialV hD (hlk.of_le (by exact_mod_cast hm))
  have hrv : ContDiffOn ℝ m (partialV D r) D :=
    Calc.contDiffOn_partialV hD (hs.2.2.2.1.of_le (by norm_cast; omega))
  have hφv : ContDiffOn ℝ m (partialV D φ) D :=
    Calc.contDiffOn_partialV hD (hs.2.2.2.2.1.of_le (by exact_mod_cast hm))
  have hrm : ContDiffOn ℝ m r D := hs.2.2.2.1.of_le (by norm_cast; omega)
  have hpb (j : ℕ) (hj : j ≤ m) (z : ℝ × ℝ) (hz : z ∈ ({p,q} : Set (ℝ × ℝ))) :
      |((partialV D)^[j] (partialV D φ)) z| ≤ P*x^((j:ℝ)*w+w) := by
    simpa only [Function.iterate_succ_apply,Nat.cast_add,Nat.cast_one,add_mul,one_mul]
      using hφ (j+1) (by omega) (by omega) z hz
  have hpd (j : ℕ) (hj : j ≤ m) :
      |((partialV D)^[j] (partialV D φ)) p-((partialV D)^[j] (partialV D φ)) q| ≤
        Cφ*V*x^((j:ℝ)*w+w+w) := by
    convert hdφ (j+1) (by omega) (by omega) using 1 <;>
      simp only [Function.iterate_succ_apply,Nat.cast_add,Nat.cast_one] <;> ring
  have hfirst := normal_product_difference_bound (V := V) (C := Cₗ) (E := Cᵣ) (a := w) (b := w+1) (d := w) hJ hJn hD hlv hrv hp hq hx
    (fun j hj => by
      simpa only [Function.iterate_succ_apply,Nat.cast_add,Nat.cast_one,add_mul,one_mul]
        using hl (j+1) (by omega) (by omega) p (by simp))
    (fun j hj => shifted_weight (by
      simpa only [Nat.cast_add,Nat.cast_one] using hr (j+1) (by omega) q (by simp)))
    (fun j hj => by
      convert hdl (j+1) (by omega) (by omega) using 1 <;>
        simp only [Function.iterate_succ_apply,Nat.cast_add,Nat.cast_one] <;> ring)
    (fun j hj => by
      convert hdr (j+1) (by omega) using 1 <;>
        simp only [Function.iterate_succ_apply,Nat.cast_add,Nat.cast_one] <;> ring)
  have hsqb (j : ℕ) (hj : j ≤ m) :
      |((partialV D)^[j] (fun z => partialV D φ z*partialV D φ z)) q| ≤
        ((2:ℝ)^m*P*P)*x^((j:ℝ)*w+(w+w)) := by
    have hh := normal_product_bound hJ hJn hD
      (hφv.of_le (by exact_mod_cast hj)) (hφv.of_le (by exact_mod_cast hj)) hq hx
      (fun a ha => hpb a (ha.trans hj) q (by simp))
      (fun a ha => hpb a (ha.trans hj) q (by simp))
    apply hh.trans
    simp only [add_assoc]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hj) hP) hP)
      (Real.rpow_nonneg hx.le _)
  have hsqd (j : ℕ) (hj : j ≤ m) :
      |((partialV D)^[j] (fun z => partialV D φ z*partialV D φ z)) p-
        ((partialV D)^[j] (fun z => partialV D φ z*partialV D φ z)) q| ≤
        ((2:ℝ)^m*(P*Cφ+P*Cφ))*V*x^((j:ℝ)*w+(w+w)+w) := by
    have hh := normal_product_difference_bound (V := V) (C := Cφ) (E := Cφ)
      (a := w) (b := w) (d := w) hJ hJn hD
      (hφv.of_le (by exact_mod_cast hj)) (hφv.of_le (by exact_mod_cast hj)) hp hq hx
      (fun a ha => hpb a (ha.trans hj) p (by simp))
      (fun a ha => hpb a (ha.trans hj) q (by simp))
      (fun a ha => hpd a (ha.trans hj)) (fun a ha => hpd a (ha.trans hj))
    apply hh.trans
    simp only [add_assoc]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hj)
        (by positivity : 0 ≤ P*Cφ+P*Cφ)) hV) (Real.rpow_nonneg hx.le _)
  have hsecond := normal_product_difference_bound (V := V) (C := Cᵣ)
    (E := (2:ℝ)^m*(P*Cφ+P*Cφ)) (a := 1) (b := w+w) (d := w) hJ hJn hD hrm (hφv.mul hφv) hp hq hx
    (fun j hj => hr j (by omega) p (by simp)) hsqb
    (fun j hj => by convert hdr j (by omega) using 1; ring_nf) hsqd
  rw [normal_radius_source hs hm hp,normal_radius_source hs hm hq]
  have he₁ : (m:ℝ)*w+w+(w+1)+w = ((m:ℝ)+3)*w+1 := by ring
  have he₂ : (m:ℝ)*w+1+(w+w)+w = ((m:ℝ)+3)*w+1 := by ring
  rw [he₁] at hfirst
  rw [he₂] at hsecond
  calc
    _ ≤ |((partialV D)^[m] (fun z => partialV D l z*partialV D r z)) p-
          ((partialV D)^[m] (fun z => partialV D l z*partialV D r z)) q|+
        |((partialV D)^[m] (fun z => r z*(partialV D φ z*partialV D φ z))) p-
          ((partialV D)^[m] (fun z => r z*(partialV D φ z*partialV D φ z))) q| := by
      rw [show ∀ a b c d : ℝ, a-b-(c-d)=(a-c)-(b-d) from fun a b c d => by ring]
      exact abs_sub _ _
    _ ≤ _ := by nlinarith [hfirst,hsecond]

end CriticalCollapse.ExtOwnerB
