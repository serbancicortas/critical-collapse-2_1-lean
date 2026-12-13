module

public import CriticalCollapse.Proofs.Fb241.LrPointwise

@[expose] public section
namespace CriticalCollapse.ExtOwnerD
open Set

/-- Graph node P52P, logarithmic difference step:
the full normal and mixed logarithmic bounds follow from the radius and
mixed-radius scales and relative differences. The domains need not be
rectangles: only nontrivial vertical source slices are used. This helper
keeps the analytic inputs explicit for discharge by PA and A1. -/
theorem generalized_log_radius_weights (k : ℕ) (C R : ℝ) (hC : 1 ≤ C) (hR : 1 ≤ R) :
    ∃ K : ℝ, 0 < K ∧
      ∀ (B D : Set (ℝ × ℝ)) (r ra : ℝ × ℝ → ℝ),
      UniqueDiffOn ℝ B → UniqueDiffOn ℝ D →
      B ⊆ closure (interior B) → D ⊆ closure (interior D) →
      ContDiffOn ℝ (k+1:ℕ) r B → ContDiffOn ℝ (k+1:ℕ) ra D →
      (∀ p ∈ B, 0 < r p) → (∀ p ∈ D, 0 < ra p) →
      ∀ (J H : Set ℝ), UniqueDiffOn ℝ J → UniqueDiffOn ℝ H →
      ∀ (u V x t ρ : ℝ), V ∈ J → (0:ℝ) ∈ H → 0 < x → 0 < t → 0 ≤ ρ →
      (∀ v ∈ J, (u,v) ∈ D) → (∀ v ∈ H, (u,v) ∈ B) →
      x/R ≤ ra (u,V) → x/R ≤ r (u,0) →
      (∀ j ≤ k, |((partialV D)^[j] ra) (u,V)| ≤ C*x*t^j) →
      (∀ j ≤ k, |((partialV B)^[j] r) (u,0)| ≤ C*x*t^j) →
      (∀ j ≤ k, |((partialV D)^[j] ra) (u,V)-((partialV B)^[j] r) (u,0)| ≤ C*ρ*x*t^j) →
      (∀ j ≤ k-1, |partialU D ((partialV D)^[j] ra) (u,V)| ≤ C*t^j) →
      (∀ j ≤ k-1, |partialU B ((partialV B)^[j] r) (u,0)| ≤ C*t^j) →
      (∀ j ≤ k-1, |partialU D ((partialV D)^[j] ra) (u,V)-
        partialU B ((partialV B)^[j] r) (u,0)| ≤ C*ρ*t^j) →
      (∀ m : ℕ, 1 ≤ m → m ≤ k →
        |((partialV D)^[m] (fun p => Real.log (ra p))) (u,V)| ≤ K*t^m ∧
        |((partialV B)^[m] (fun p => Real.log (r p))) (u,0)| ≤ K*t^m ∧
        |((partialV D)^[m] (fun p => Real.log (ra p))) (u,V)-
          ((partialV B)^[m] (fun p => Real.log (r p))) (u,0)| ≤ K*ρ*t^m) ∧
      (∀ j ≤ k-1,
        |partialU D ((partialV D)^[j] (fun p => Real.log (ra p))) (u,V)| ≤ (K/x)*t^j ∧
        |partialU B ((partialV B)^[j] (fun p => Real.log (r p))) (u,0)| ≤ (K/x)*t^j ∧
        |partialU D ((partialV D)^[j] (fun p => Real.log (ra p))) (u,V)-
          partialU B ((partialV B)^[j] (fun p => Real.log (r p))) (u,0)| ≤ (K/x)*ρ*t^j) := by
  let A := R*(C+1)
  have hRp : 0 < R := by linarith
  have hA : 1 ≤ A := by dsimp [A]; nlinarith
  have hCA : C ≤ A := by dsimp [A]; nlinarith
  have hscale : C ≤ A*(4/R) := by dsimp [A]; field_simp; nlinarith
  obtain ⟨K,hK,hbound⟩ := Fb241.p52gLr_pointwise_of_radius_bounds k A hA
  let L := K*(R+1)
  have hKL : K ≤ L := by dsimp [L]; nlinarith
  refine ⟨L,by dsimp [L]; positivity,?_⟩
  intro B D r ra hB hD hBc hDc hr hra hrpos hrapos J H hJ hH u V x t ρ hV h0 hx ht hρ
    htraceD htraceB hrlo hrblo hfb hgb hdiff hY hZ hdYZ
  have hnormalScale : C*x ≤ A*((4/R)*x) := by
    have hh := mul_le_mul_of_nonneg_right hscale hx.le
    nlinarith
  have hh := hbound B D r ra hB hD hBc hDc hr hra hrpos hrapos J H hJ hH
    u V ((4/R)*x) t ρ hV h0 (by positivity) ht hρ htraceD htraceB
    (by convert hrlo using 1; ring) (by convert hrblo using 1; ring)
    (fun j hj => (hfb j hj).trans
      (mul_le_mul_of_nonneg_right hnormalScale (pow_nonneg ht.le j)))
    (fun j hj => (hgb j hj).trans
      (mul_le_mul_of_nonneg_right hnormalScale (pow_nonneg ht.le j)))
    (by
      intro j hj
      apply (hdiff j hj).trans
      have he : C*ρ*x*t^j = (C*x)*(ρ*t^j) := by ring
      have he' : A*ρ*((4/R)*x)*t^j = (A*((4/R)*x))*(ρ*t^j) := by ring
      rw [he,he']
      exact mul_le_mul_of_nonneg_right hnormalScale (by positivity))
    (fun j hj => (hY j hj).trans (mul_le_mul_of_nonneg_right hCA (by positivity)))
    (fun j hj => (hZ j hj).trans (mul_le_mul_of_nonneg_right hCA (by positivity)))
    (fun j hj => (hdYZ j hj).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCA hρ) (by positivity)))
  have hcoef : K/((4/R)*x) ≤ L/x := by
    apply (div_le_div_iff₀ (by positivity : 0 < (4/R)*x) hx).mpr
    have he : L*((4/R)*x) = (K*(R+1)*4/R)*x := by dsimp [L]; ring
    rw [he]
    apply mul_le_mul_of_nonneg_right _ hx.le
    apply (le_div_iff₀ hRp).mpr
    nlinarith
  constructor
  · intro j hj hjk
    obtain ⟨ha,hb,hd⟩ := hh.1 j hj hjk
    exact ⟨ha.trans (mul_le_mul_of_nonneg_right hKL (by positivity)),
      hb.trans (mul_le_mul_of_nonneg_right hKL (by positivity)),
      hd.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hKL hρ) (by positivity))⟩
  · intro j hj
    obtain ⟨ha,hb,hd⟩ := hh.2 j hj
    exact ⟨ha.trans (mul_le_mul_of_nonneg_right hcoef (by positivity)),
      hb.trans (mul_le_mul_of_nonneg_right hcoef (by positivity)),
      hd.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hcoef hρ) (by positivity))⟩

end CriticalCollapse.ExtOwnerD
