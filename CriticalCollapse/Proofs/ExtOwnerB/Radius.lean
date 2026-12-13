module

public import CriticalCollapse.Proofs.ExtOwnerB.Products
public import CriticalCollapse.Proofs.BPIds2.Centre

@[expose] public section
namespace CriticalCollapse.ExtOwnerB
open Set

/-- Graph node P52G-TR, analytic step (P52-GAPS L124–134): Raychaudhuri-v,
commuted k-1 times, gives the top radius weight directly from the source
radius, log-lapse and scalar weights. No top derivative is assumed. -/
theorem radius_top_bound {I J : Set ℝ} {k : ℕ} {Λ x w R L P : ℝ}
    {Ω r φ : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (hJ : J.OrdConnected) (hJn : J.Nontrivial)
    (hs : IsDoubleNullSolution k Λ (I ×ˢ J) Ω r φ)
    (hp : p ∈ I ×ˢ J) (hx : 0 < x)
    (hr : ∀ j ≤ k, |((partialV (I ×ˢ J))^[j] r) p| ≤ R*x^((j:ℝ)*w+1))
    (hl : ∀ j : ℕ, 1 ≤ j → j ≤ k →
      |((partialV (I ×ˢ J))^[j] (fun q => Real.log (Ω q))) p| ≤ L*x^((j:ℝ)*w))
    (hφ : ∀ j : ℕ, 1 ≤ j → j ≤ k →
      |((partialV (I ×ˢ J))^[j] φ) p| ≤ P*x^((j:ℝ)*w)) :
    |((partialV (I ×ˢ J))^[k+1] r) p| ≤
      ((2:ℝ)^(k-1)*L*R+(2:ℝ)^(k-1)*R*((2:ℝ)^(k-1)*P*P))*
        x^(((k:ℝ)+1)*w+1) := by
  let D := I ×ˢ J
  let l := fun q => Real.log (Ω q)
  have hk := hs.1
  have hD := hs.2.1
  have hlk : ContDiffOn ℝ k l D :=
    hs.2.2.1.log (fun q hq => (hs.2.2.2.2.2.1 q hq).ne')
  have hlv : ContDiffOn ℝ (k-1:ℕ) (partialV D l) D :=
    Calc.contDiffOn_partialV hD (hlk.of_le (by norm_cast; omega))
  have hrv : ContDiffOn ℝ (k-1:ℕ) (partialV D r) D :=
    Calc.contDiffOn_partialV hD (hs.2.2.2.1.of_le (by norm_cast; omega))
  have hφv : ContDiffOn ℝ (k-1:ℕ) (partialV D φ) D :=
    Calc.contDiffOn_partialV hD (hs.2.2.2.2.1.of_le (by norm_cast; omega))
  have hrn : ContDiffOn ℝ (k-1:ℕ) r D := hs.2.2.2.1.of_le (by norm_cast; omega)
  have he : EqOn (partialV D (partialV D r))
      (fun q => partialV D l q*partialV D r q-r q*(partialV D φ q*partialV D φ q)) D := by
    intro q hq
    have hh := (BPIds2.gt04_constraints_of_ray hD
      (hs.2.2.2.1.of_le (by norm_cast; omega))
      (hs.2.2.1.of_le (by norm_cast; omega)) hq
      (hs.2.2.2.2.2.1 q hq) (hs.2.2.2.2.2.2 q hq).2.2.2.1
      (hs.2.2.2.2.2.2 q hq).2.2.2.2).2
    dsimp only [GT03.constraintV] at hh
    dsimp only [l]
    nlinarith only [hh]
  have he' := Calc.iterate_partialV_congr (k-1) he hp
  have hshift : ((partialV D)^[k-1] (partialV D (partialV D r))) p =
      ((partialV D)^[k+1] r) p := by
    rw [← Function.iterate_succ_apply,← Function.iterate_succ_apply]
    rw [show (k-1).succ.succ = k+1 by omega]
  rw [hshift,Cm232.normal_sub hD (k-1) (hlv.mul hrv)
    (hrn.mul (hφv.mul hφv)) hp] at he'
  have hlb (j : ℕ) (hj : j ≤ k-1) :
      |((partialV D)^[j] (partialV D l)) p| ≤ L*x^((j:ℝ)*w+w) := by
    simpa only [Function.iterate_succ_apply,Nat.cast_add,Nat.cast_one,
      add_mul,one_mul,add_zero] using hl (j+1) (by omega) (by omega)
  have hrb (j : ℕ) (hj : j ≤ k-1) :
      |((partialV D)^[j] (partialV D r)) p| ≤ R*x^((j:ℝ)*w+(w+1)) :=
    shifted_weight (by simpa only [Nat.cast_add,Nat.cast_one] using hr (j+1) (by omega))
  have hpb (j : ℕ) (hj : j ≤ k-1) :
      |((partialV D)^[j] (partialV D φ)) p| ≤ P*x^((j:ℝ)*w+w) := by
    simpa only [Function.iterate_succ_apply,Nat.cast_add,Nat.cast_one,
      add_mul,one_mul] using hφ (j+1) (by omega) (by omega)
  have h1 := normal_product_bound hJ hJn hD hlv hrv hp hx hlb hrb
  have hsq (j : ℕ) (hj : j ≤ k-1) :
      |((partialV D)^[j] (fun q => partialV D φ q*partialV D φ q)) p| ≤
        ((2:ℝ)^(k-1)*P*P)*x^((j:ℝ)*w+(w+w)) := by
    have hh := normal_product_bound hJ hJn hD
      (hφv.of_le (by exact_mod_cast hj)) (hφv.of_le (by exact_mod_cast hj)) hp hx
      (fun a ha => hpb a (ha.trans hj)) (fun a ha => hpb a (ha.trans hj))
    apply hh.trans
    have hpow : (2:ℝ)^j ≤ (2:ℝ)^(k-1) := pow_le_pow_right₀ (by norm_num) hj
    have hPP : 0 ≤ P*P := mul_self_nonneg P
    have hh' := mul_le_mul_of_nonneg_right hpow hPP
    convert mul_le_mul_of_nonneg_right hh' (Real.rpow_nonneg hx.le ((j:ℝ)*w+w+w)) using 1 <;> ring_nf
  have h2 := normal_product_bound hJ hJn hD hrn (hφv.mul hφv) hp hx
    (fun j hj => hr j (by omega)) hsq
  have hc : ((k-1:ℕ):ℝ) = (k:ℝ)-1 := by rw [Nat.cast_sub (by omega),Nat.cast_one]
  rw [hc] at h1 h2
  have hw1 : ((k:ℝ)-1)*w+w+(w+1) = ((k:ℝ)+1)*w+1 := by ring
  have hw2 : ((k:ℝ)-1)*w+1+(w+w) = ((k:ℝ)+1)*w+1 := by ring
  rw [hw1] at h1
  rw [hw2] at h2
  rw [he']
  calc
    _ ≤ |((partialV D)^[k-1] (fun q => partialV D l q*partialV D r q)) p|+
        |((partialV D)^[k-1] (fun q => r q*(partialV D φ q*partialV D φ q))) p| :=
      by simpa only [sub_zero,zero_sub,abs_neg] using (abs_sub_le
        (((partialV D)^[k-1] (fun q => partialV D l q*partialV D r q)) p) 0
        (((partialV D)^[k-1] (fun q => r q*(partialV D φ q*partialV D φ q))) p))
    _ ≤ _ := by nlinarith [h1,h2]

end CriticalCollapse.ExtOwnerB
