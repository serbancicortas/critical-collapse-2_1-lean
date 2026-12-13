module

public import CriticalCollapse.Proofs.Bnc293.ApproxTaylor

@[expose] public section

namespace CriticalCollapse.Bnc293

open Set Finset Filter Topology Asymptotics

/-- Graph node BNC09-Rp-LOC#approx-cone-data:
all zero jets have a simultaneous arbitrarily small Taylor bound on a short
closed interval at the vertex. The available regularity is exactly C^k. -/
theorem bnc09RpLoc_small_zero_jets {H : ℝ} (hH : 0 < H) {k : ℕ}
    {f : ℝ → ℝ} (hf : ContDiffOn ℝ k f (Icc 0 H))
    (hz : ∀ i ≤ k, iteratedDerivWithin i f (Icc 0 H) 0 = 0)
    {e : ℝ} (he : 0 < e) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ H ∧ ∀ x ∈ Icc (0 : ℝ) δ, ∀ j ≤ k,
      |iteratedDerivWithin j f (Icc 0 H) x| ≤ e*x^(k-j) := by
  have hall : ∀ᶠ x in 𝓝[Icc (0 : ℝ) H] 0, ∀ j ∈ range (k+1),
      ‖iteratedDerivWithin j f (Icc 0 H) x‖ ≤ e*‖x^(k-j)‖ := by
    apply (eventually_all_finset _).2
    intro j hj
    exact (bnc09RpLoc_zero_jet_littleO hH hf (by have := mem_range.mp hj; omega) hz).def he
  obtain ⟨d,hd,hsub⟩ := Metric.mem_nhdsWithin_iff.mp hall
  refine ⟨min (d/2) H,lt_min (by positivity) hH,min_le_right _ _,?_⟩
  intro x hx j hj
  have hxH : x ∈ Icc (0 : ℝ) H := ⟨hx.1,hx.2.trans (min_le_right _ _)⟩
  have hxd : x ∈ Metric.ball (0 : ℝ) d := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg hx.1]
    have hx2 := hx.2.trans (min_le_left (d/2) H)
    linarith
  have h := hsub ⟨hxd,hxH⟩ j (mem_range.mpr (by omega))
  simpa only [Real.norm_eq_abs,abs_pow,abs_of_nonneg hx.1] using h

/-- Graph node BNC09-Rp-LOC#approx-cone-data:
the exact derivative of the rescaled smooth cutoff on the closed data interval. -/
theorem bnc09RpLoc_scaled_cutoff_jet {H ρ : ℝ} (hH : 0 < H) {k j : ℕ}
    {χ : ℝ → ℝ} (hχ : ContDiff ℝ k χ) (hj : j ≤ k)
    {x : ℝ} (hx : x ∈ Icc (0 : ℝ) H) :
    iteratedDerivWithin j (fun y => χ (y/ρ)) (Icc 0 H) x =
      (1/ρ)^j * iteratedDeriv j χ (x/ρ) := by
  have hc : ContDiff ℝ j (fun y : ℝ => χ (y/ρ)) :=
    (hχ.of_le (by exact_mod_cast hj)).comp (contDiff_id.div_const ρ)
  rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc hH) hc.contDiffAt hx]
  have he : (fun y : ℝ => χ (y/ρ)) = (fun y => χ ((1/ρ)*y)) := by
    funext y
    congr 1
    ring
  rw [he, iteratedDeriv_comp_const_mul (hχ.of_le (by exact_mod_cast hj))]
  dsimp only
  congr 2
  ring

/-- Graph node BNC09-Rp-LOC#approx-cone-data:
every derivative of the smooth cutoff vanishes on its closed zero tail. -/
theorem bnc09RpLoc_cutoff_tail_jet {χ : ℝ → ℝ} {k j : ℕ}
    (hχ : ContDiff ℝ k χ) (hj : j ≤ k) (htail : ∀ x ≥ (2 : ℝ), χ x = 0)
    {x : ℝ} (hx : 2 ≤ x) : iteratedDeriv j χ x = 0 := by
  have he : EqOn χ (fun _ => (0 : ℝ)) (Ici 2) := fun x hx => htail x hx
  have h := iteratedDerivWithin_congr he (n := j) hx
  rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Ici (2 : ℝ))
    (hχ.of_le (by exact_mod_cast hj)).contDiffAt hx] at h
  simpa only [iteratedDerivWithin_fun_const_zero] using h

/-- Graph node BNC09-Rp-LOC#approx-cone-data:
a single finite constant bounds all the required cutoff jets on [0,2]. -/
theorem bnc09RpLoc_cutoff_jet_bound {χ : ℝ → ℝ} {k : ℕ}
    (hχ : ContDiff ℝ k χ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ j ≤ k, ∀ x ∈ Icc (0 : ℝ) 2, |iteratedDeriv j χ x| ≤ K := by
  refine ⟨YClass.ckNorm k 2 χ,YClass.ckNorm_nonneg,?_⟩
  intro j hj x hx
  have h := YClass.abs_le_ckNorm hχ.contDiffOn hj hx
  rwa [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc (by norm_num : (0:ℝ)<2))
    (hχ.of_le (by exact_mod_cast hj)).contDiffAt hx] at h

/-- Graph node BNC09-Rp-LOC#approx-cone-data:
the cutoff differentiation losses are absorbed by the exact vanishing orders. -/
theorem bnc09RpLoc_scale_cancellation {ρ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ ≤ 1)
    {k j i : ℕ} (hj : j ≤ k) (hi : i ≤ j) :
    (1/ρ)^i * (2*ρ)^(k-(j-i)) ≤ (2 : ℝ)^k := by
  have he : k-(j-i) = (k-j)+i := by omega
  rw [he]
  have hc : (1/ρ)^i * (2*ρ)^((k-j)+i) = (2 : ℝ)^((k-j)+i)*ρ^(k-j) := by
    rw [mul_pow, pow_add ρ, div_pow]
    field_simp
    ring
  rw [hc]
  have h2 : (2 : ℝ)^((k-j)+i) ≤ (2 : ℝ)^k :=
    pow_le_pow_right₀ (by norm_num) (by omega)
  have hr : ρ^(k-j) ≤ 1 := pow_le_one₀ hρ.le hρ1
  calc
    (2 : ℝ)^((k-j)+i)*ρ^(k-j) ≤ (2 : ℝ)^k*1 :=
      mul_le_mul h2 hr (pow_nonneg hρ.le _) (by positivity)
    _ = _ := mul_one _

end CriticalCollapse.Bnc293
