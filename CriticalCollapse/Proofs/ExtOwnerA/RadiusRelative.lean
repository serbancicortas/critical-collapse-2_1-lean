module

public import CriticalCollapse.Proofs.ExtOwnerA.RadiusAlgebra
public import CriticalCollapse.Proofs.ExtOwnerA.RadiusConstraint

@[expose] public section
namespace CriticalCollapse.ExtOwnerA
open Set

/-- Graph node P5IMP-A1 (P51-P52-IMPROVE §2.5): the actual top radius
increment follows from the lower-jet differences of PA, the scalar low
estimate and the proved A2w bound. The relative exponent d may be any real number. The commuted Ray-v equation and every
Leibniz product are derived internally, also on the outgoing edge. -/
theorem radius_top_increment_of_relative_differences (k : ℕ) (C : ℝ)
    (hk : 2 ≤ k) (hC : 0 ≤ C) :
    ∃ K : ℝ, 0 < K ∧ ∀ (x w d T Λ u V : ℝ) (D : Set (ℝ × ℝ)) (Ω r φ : ℝ × ℝ → ℝ),
    0 < x → 0 < T → V ∈ Icc 0 T →
    IsDoubleNullSolution k Λ D Ω r φ →
    (∀ v ∈ Icc 0 T, (u,v) ∈ D) →
    (∀ j ≤ k-1,
      |((partialV D)^[j] r) (u,V)| ≤ C*x^((j:ℝ)*w+1) ∧
      |((partialV D)^[j] r) (u,0)| ≤ C*x^((j:ℝ)*w+1) ∧
      |((partialV D)^[j] r) (u,V)-((partialV D)^[j] r) (u,0)| ≤ C*V*x^((j:ℝ)*w+d+1)) →
    (∀ j : ℕ, 1 ≤ j → j ≤ k-1 →
      |((partialV D)^[j] (fun p => Real.log (Ω p))) (u,V)| ≤ C*x^((j:ℝ)*w) ∧
      |((partialV D)^[j] (fun p => Real.log (Ω p))) (u,0)| ≤ C*x^((j:ℝ)*w) ∧
      |((partialV D)^[j] (fun p => Real.log (Ω p))) (u,V)-
        ((partialV D)^[j] (fun p => Real.log (Ω p))) (u,0)| ≤ C*V*x^((j:ℝ)*w+d)) →
    (∀ j : ℕ, 1 ≤ j → j ≤ k-1 →
      |((partialV D)^[j] φ) (u,V)| ≤ C*x^((j:ℝ)*w) ∧
      |((partialV D)^[j] φ) (u,0)| ≤ C*x^((j:ℝ)*w) ∧
      |((partialV D)^[j] φ) (u,V)-((partialV D)^[j] φ) (u,0)| ≤ C*V*x^((j:ℝ)*w+d)) →
    |((partialV D)^[k] r) (u,V)-((partialV D)^[k] r) (u,0)| ≤ K*V*x^((k:ℝ)*w+d+1) := by
  let n := k-2
  let A := (2:ℝ)^(n+1)*C*C+(2:ℝ)^(n+1)*C*((2:ℝ)^(n+1)*C*C)
  have hA : 0 ≤ A := by dsimp [A]; positivity
  refine ⟨A+1,by positivity,?_⟩
  intro x w d T Λ u V D Ω r φ hx hT hV hs htrace hr hl hφ
  have hnk : n+2 = k := by dsimp [n]; omega
  have hn1 : n+1 = k-1 := by dsimp [n]; omega
  have ht : 0 ≤ x^w := Real.rpow_nonneg hx.le _
  have hρ : 0 ≤ V*x^d := mul_nonneg hV.1 (Real.rpow_nonneg hx.le _)
  have hpow (j : ℕ) : (x^w)^j = x^((j:ℝ)*w) := by
    rw [← Real.rpow_mul_natCast hx.le,show w*(j:ℝ) = (j:ℝ)*w by ring]
  have hrpow (j : ℕ) : C*x*(x^w)^j = C*x^((j:ℝ)*w+1) := by
    rw [hpow,Real.rpow_add hx,Real.rpow_one]; ring
  have hdrpow (j : ℕ) : C*(V*x^d)*x*(x^w)^j = C*V*x^((j:ℝ)*w+d+1) := by
    rw [hpow,show (j:ℝ)*w+d+1 = d+((j:ℝ)*w+1) by ring,
      Real.rpow_add hx,Real.rpow_add hx,Real.rpow_one]
    ring
  have hlpow (j : ℕ) : C*(V*x^d)*(x^w)^j = C*V*x^((j:ℝ)*w+d) := by
    rw [hpow,show (j:ℝ)*w+d = d+(j:ℝ)*w by ring,Real.rpow_add hx]
    ring
  have heV := radius_constraint_jet hT hs htrace hV (n := n) (by omega)
  have he0 := radius_constraint_jet hT hs htrace (show (0:ℝ) ∈ Icc 0 T from ⟨le_rfl,hT.le⟩)
    (n := n) (by omega)
  rw [hnk] at heV he0
  have hh := radius_constraint_jet_difference_bound n
    (Δ := ((partialV D)^[k] r) (u,V)-((partialV D)^[k] r) (u,0))
    (fun j => ((partialV D)^[j] r) (u,V)) (fun j => ((partialV D)^[j] r) (u,0))
    (fun j => ((partialV D)^[j] (fun p => Real.log (Ω p))) (u,V))
    (fun j => ((partialV D)^[j] (fun p => Real.log (Ω p))) (u,0))
    (fun j => ((partialV D)^[j] φ) (u,V)) (fun j => ((partialV D)^[j] φ) (u,0))
    hx.le ht hρ hC
    (fun j hj => by rw [hrpow]; exact (hr j (by omega)).1)
    (fun j hj => by rw [hrpow]; exact (hr j (by omega)).2.1)
    (fun j hj => by rw [hdrpow]; exact (hr j (by omega)).2.2)
    (fun j hj hjk => by rw [hpow]; exact (hl j hj (by omega)).1)
    (fun j hj hjk => by rw [hpow]; exact (hl j hj (by omega)).2.1)
    (fun j hj hjk => by rw [hlpow]; exact (hl j hj (by omega)).2.2)
    (fun j hj hjk => by rw [hpow]; exact (hφ j hj (by omega)).1)
    (fun j hj hjk => by rw [hpow]; exact (hφ j hj (by omega)).2.1)
    (fun j hj hjk => by rw [hlpow]; exact (hφ j hj (by omega)).2.2)
    (by rw [heV,he0])
  have hweight : A*(V*x^d)*x*(x^w)^(n+2) = A*V*x^((k:ℝ)*w+d+1) := by
    rw [hnk,hpow,show (k:ℝ)*w+d+1 = d+((k:ℝ)*w+1) by ring,
      Real.rpow_add hx,Real.rpow_add hx,Real.rpow_one]
    ring
  change _ ≤ A*(V*x^d)*x*(x^w)^(n+2) at hh
  rw [hweight] at hh
  exact hh.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (by linarith : A ≤ A+1) hV.1) (by positivity))

end CriticalCollapse.ExtOwnerA
