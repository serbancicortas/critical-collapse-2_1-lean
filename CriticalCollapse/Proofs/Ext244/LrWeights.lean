module

public import CriticalCollapse.Proofs.Ext244.LrPointwise

/- Reused from the partial analytic development, with source references and
within-domain conventions retained. -/

@[expose] public section
namespace CriticalCollapse.Ext244
open Set

/-- P52G-LR, an intermediate for P52G-FB (P52-GAPS L79–88):
the radius estimates of PA and A1 imply exactly the normal and mixed
logarithmic weights at a point. All analytic scale and relative-difference
inputs of the logarithmic jet theorem are discharged here. -/
theorem p52gLr_of_radius_estimates (k : ℕ) (C : ℝ) (hC : 1 ≤ C) :
    ∃ K : ℝ, 0 < K ∧
      ∀ (B D : Set (ℝ × ℝ)) (r ra : ℝ × ℝ → ℝ),
      UniqueDiffOn ℝ B → UniqueDiffOn ℝ D →
      B ⊆ closure (interior B) → D ⊆ closure (interior D) →
      ContDiffOn ℝ (k+1:ℕ) r B → ContDiffOn ℝ (k+1:ℕ) ra D →
      (∀ p ∈ B, 0 < r p) → (∀ p ∈ D, 0 < ra p) →
      ∀ (J H : Set ℝ), UniqueDiffOn ℝ J → UniqueDiffOn ℝ H →
      ∀ (u V x w δ : ℝ), V ∈ J → (0:ℝ) ∈ H →
      0 < x → x ≤ 1 → 0 < w → δ ≤ w → 0 ≤ V →
      (∀ v ∈ J, (u,v) ∈ D) → (∀ v ∈ H, (u,v) ∈ B) →
      x/4 ≤ ra (u,V) → ra (u,V) ≤ x → x/4 ≤ r (u,0) → r (u,0) ≤ x →
      (∀ j : ℕ, 1 ≤ j → j ≤ k → |((partialV D)^[j] ra) (u,V)| ≤ C*x^((j:ℝ)*w+1)) →
      (∀ j : ℕ, 1 ≤ j → j ≤ k → |((partialV B)^[j] r) (u,0)| ≤ C*x^((j:ℝ)*w+1)) →
      |ra (u,V)-r (u,0)| ≤ C*V*x^(w+1) →
      (∀ j : ℕ, 1 ≤ j → j ≤ k → |((partialV D)^[j] ra) (u,V)-
        ((partialV B)^[j] r) (u,0)| ≤ V*x^((j:ℝ)*w+1+δ)) →
      (∀ j ≤ k-1, |partialU D ((partialV D)^[j] ra) (u,V)| ≤ C*x^((j:ℝ)*w)) →
      (∀ j ≤ k-1, |partialU B ((partialV B)^[j] r) (u,0)| ≤ C*x^((j:ℝ)*w)) →
      (∀ j ≤ k-1, |partialU D ((partialV D)^[j] ra) (u,V)-
        partialU B ((partialV B)^[j] r) (u,0)| ≤ C*V*x^(((j:ℝ)+1)*w)) →
      (∀ m : ℕ, 1 ≤ m → m ≤ k →
        |((partialV D)^[m] (fun p => Real.log (ra p))) (u,V)| ≤ K*x^((m:ℝ)*w) ∧
        |((partialV B)^[m] (fun p => Real.log (r p))) (u,0)| ≤ K*x^((m:ℝ)*w) ∧
        |((partialV D)^[m] (fun p => Real.log (ra p))) (u,V)-
          ((partialV B)^[m] (fun p => Real.log (r p))) (u,0)| ≤ K*V*x^((m:ℝ)*w+δ)) ∧
      (∀ j ≤ k-1,
        |partialU D ((partialV D)^[j] (fun p => Real.log (ra p))) (u,V)| ≤ K*x^((j:ℝ)*w-1) ∧
        |partialU B ((partialV B)^[j] (fun p => Real.log (r p))) (u,0)| ≤ K*x^((j:ℝ)*w-1) ∧
        |partialU D ((partialV D)^[j] (fun p => Real.log (ra p))) (u,V)-
          partialU B ((partialV B)^[j] (fun p => Real.log (r p))) (u,0)| ≤ K*V*x^((j:ℝ)*w-1+δ)) := by
  obtain ⟨K,hK,hbound⟩ := p52gLr_pointwise_of_radius_bounds k C hC
  refine ⟨K,hK,?_⟩
  intro B D r ra hB hD hBc hDc hr hra hrpos hrapos J H hJ hH u V x w δ hV h0 hx hx1 hw hδ hV0
    htraceD htraceB hrlo hrhi hrblo hrbhi hfb hgb hinc hdiff hY hZ hdYZ
  have hC0 : 0 ≤ C := by linarith
  have htj (j : ℕ) : (x^w)^j = x^((j:ℝ)*w) := by
    rw [← Real.rpow_mul_natCast hx.le]
    congr 1
    ring
  have hs (j : ℕ) : C*x*(x^w)^j = C*x^((j:ℝ)*w+1) := by
    rw [htj,Real.rpow_add hx,Real.rpow_one]
    ring
  have hds (j : ℕ) : C*(V*x^δ)*x*(x^w)^j = C*V*x^((j:ℝ)*w+1+δ) := by
    rw [htj,Real.rpow_add hx,Real.rpow_add hx,Real.rpow_one]
    ring
  have hnormal (j : ℕ) (hj : j ≤ k) :
      |((partialV D)^[j] ra) (u,V)| ≤ C*x*(x^w)^j ∧
      |((partialV B)^[j] r) (u,0)| ≤ C*x*(x^w)^j := by
    by_cases hj0 : j = 0
    · subst j
      simp only [Function.iterate_zero_apply,pow_zero,mul_one]
      rw [abs_of_pos (lt_of_lt_of_le (by positivity) hrlo),
        abs_of_pos (lt_of_lt_of_le (by positivity) hrblo)]
      exact ⟨hrhi.trans (by nlinarith),hrbhi.trans (by nlinarith)⟩
    · rw [hs]
      exact ⟨hfb j (by omega) hj,hgb j (by omega) hj⟩
  have hrelative (j : ℕ) (hj : j ≤ k) :
      |((partialV D)^[j] ra) (u,V)-((partialV B)^[j] r) (u,0)| ≤ C*(V*x^δ)*x*(x^w)^j := by
    by_cases hj0 : j = 0
    · subst j
      simp only [Function.iterate_zero_apply]
      calc
        _ ≤ C*V*x^(w+1) := hinc
        _ ≤ C*V*x^(δ+1) := mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_exponent_ge hx hx1 (by linarith)) (mul_nonneg hC0 hV0)
        _ = _ := by rw [pow_zero,mul_one,Real.rpow_add hx,Real.rpow_one]; ring
    · rw [hds]
      apply (hdiff j (by omega) hj).trans
      exact mul_le_mul_of_nonneg_right (by nlinarith : V ≤ C*V) (Real.rpow_nonneg hx.le _)
  have hym (j : ℕ) (hj : j ≤ k-1) :
      |partialU D ((partialV D)^[j] ra) (u,V)-partialU B ((partialV B)^[j] r) (u,0)| ≤
        C*(V*x^δ)*(x^w)^j := by
    calc
      _ ≤ C*V*x^(((j:ℝ)+1)*w) := hdYZ j hj
      _ ≤ C*V*x^((j:ℝ)*w+δ) := mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_ge hx hx1 (by nlinarith)) (mul_nonneg hC0 hV0)
      _ = _ := by rw [htj,Real.rpow_add hx]; ring
  have hb := hbound B D r ra hB hD hBc hDc hr hra hrpos hrapos J H hJ hH u V x
    (x^w) (V*x^δ) hV h0 hx (Real.rpow_pos_of_pos hx w) (by positivity)
    htraceD htraceB hrlo hrblo
    (fun j hj => (hnormal j hj).1) (fun j hj => (hnormal j hj).2) hrelative
    (fun j hj => by rw [htj]; exact hY j hj)
    (fun j hj => by rw [htj]; exact hZ j hj) hym
  have hm (j : ℕ) : (K/x)*(x^w)^j = K*x^((j:ℝ)*w-1) := by
    rw [htj,Real.rpow_sub hx,Real.rpow_one]
    ring
  have hmd (j : ℕ) : (K/x)*(V*x^δ)*(x^w)^j = K*V*x^((j:ℝ)*w-1+δ) := by
    rw [htj,Real.rpow_add hx,Real.rpow_sub hx,Real.rpow_one]
    ring
  constructor
  · intro m hm0 hmk
    obtain ⟨ha,hb,hd⟩ := hb.1 m hm0 hmk
    rw [htj] at ha hb hd
    refine ⟨ha,hb,?_⟩
    convert hd using 1
    rw [Real.rpow_add hx]
    ring
  · intro j hj
    obtain ⟨ha,hb,hd⟩ := hb.2 j hj
    rw [hm] at ha hb
    rw [hmd] at hd
    exact ⟨ha,hb,hd⟩

end CriticalCollapse.Ext244
