module

public import CriticalCollapse.Proofs.W3V3.LimitEquation

@[expose] public section

namespace CriticalCollapse.W3V3

open Set MeasureTheory intervalIntegral Filter Topology

/-- Picard iteration for the scalar parameter-dependent linear Volterra equation,
as in. Iteration starts at the initial datum. -/
noncomputable def picardIterate (a g : ℝ × ℝ → ℝ) (y₀ : ℝ → ℝ) : ℕ → ℝ × ℝ → ℝ
  | 0 => fun p => y₀ p.2
  | n+1 => fun p => y₀ p.2 + ∫ s in 0..p.1,
      (a (s,p.2)*picardIterate a g y₀ n (s,p.2)+g (s,p.2))

/-- Graph node EXT:linear-volterra-param:
every Picard iterate of continuous data is jointly continuous. -/
theorem continuous_picardIterate {a g : ℝ × ℝ → ℝ} {y₀ : ℝ → ℝ}
    (ha : Continuous a) (hg : Continuous g) (hy : Continuous y₀) (n : ℕ) :
    Continuous (picardIterate a g y₀ n) := by
  induction n with
  | zero => exact hy.comp continuous_snd
  | succ n hn =>
    exact (hy.comp continuous_snd).add (continuous_coefficientPrimitive ((ha.mul hn).add hg))

/-- Graph node EXT:linear-volterra-param: the
factorial error estimate for Picard iteration on a full closed parameter box. -/
theorem picardIterate_error_factorial {a g W : ℝ × ℝ → ℝ} {y₀ : ℝ → ℝ}
    {U lo hi M C : ℝ} (ha : Continuous a) (hg : Continuous g) (hy : Continuous y₀)
    (hW : ContinuousOn W (Icc 0 U ×ˢ Icc lo hi)) (hM : 0 ≤ M)
    (hab : ∀ p ∈ Icc 0 U ×ˢ Icc lo hi, |a p| ≤ M)
    (hCb : ∀ p ∈ Icc 0 U ×ˢ Icc lo hi, |y₀ p.2-W p| ≤ C)
    (hWe : ∀ u ∈ Icc 0 U, ∀ v ∈ Icc lo hi,
      W (u,v) = y₀ v + ∫ s in 0..u, (a (s,v)*W (s,v)+g (s,v))) :
    ∀ n : ℕ, ∀ u ∈ Icc 0 U, ∀ v ∈ Icc lo hi,
      |picardIterate a g y₀ n (u,v)-W (u,v)| ≤ C*(M*u)^n/(n.factorial : ℝ) := by
  intro n
  induction n with
  | zero =>
    intro u hu v hv
    simpa [picardIterate] using hCb (u,v) ⟨hu,hv⟩
  | succ n hn =>
    intro u hu v hv
    have hsub : Icc 0 u ⊆ Icc 0 U := Icc_subset_Icc_right hu.2
    have hpc := (continuous_picardIterate ha hg hy n).comp
      (continuous_id.prodMk (continuous_const (y := v)))
    have hac := ha.comp (continuous_id.prodMk (continuous_const (y := v)))
    have hgc := hg.comp (continuous_id.prodMk (continuous_const (y := v)))
    have hWc := continuousOn_box_slice hW hv
    have hpi : IntervalIntegrable (fun s => a (s,v)*picardIterate a g y₀ n (s,v)+g (s,v))
        volume 0 u := ((hac.mul hpc).add hgc).intervalIntegrable 0 u
    have hWi : IntervalIntegrable (fun s => a (s,v)*W (s,v)+g (s,v)) volume 0 u :=
      ((hac.continuousOn.mul hWc).add hgc.continuousOn).mono hsub
        |>.intervalIntegrable_of_Icc hu.1
    have he : picardIterate a g y₀ (n+1) (u,v)-W (u,v) =
        ∫ s in 0..u, a (s,v)*(picardIterate a g y₀ n (s,v)-W (s,v)) := by
      rw [picardIterate, hWe u hu v hv]
      simp only [add_sub_add_left_eq_sub]
      rw [← integral_sub hpi hWi]
      apply integral_congr
      intro s _
      ring
    have hb : ∀ s ∈ Icc 0 u,
        |a (s,v)*(picardIterate a g y₀ n (s,v)-W (s,v))| ≤
          (C*M^(n+1)/(n.factorial : ℝ))*s^n := by
      intro s hs
      rw [abs_mul]
      calc
        _ ≤ M*|picardIterate a g y₀ n (s,v)-W (s,v)| :=
          mul_le_mul_of_nonneg_right (hab (s,v) ⟨hsub hs,hv⟩) (abs_nonneg _)
        _ ≤ M*(C*(M*s)^n/(n.factorial : ℝ)) :=
          mul_le_mul_of_nonneg_left (hn s (hsub hs) v hv) hM
        _ = _ := by rw [mul_pow, pow_succ]; ring
    rw [he]
    have hbound : IntervalIntegrable (fun s : ℝ =>
        (C*M^(n+1)/(n.factorial : ℝ))*s^n) volume 0 u :=
      (by fun_prop : Continuous (fun s : ℝ => (C*M^(n+1)/(n.factorial : ℝ))*s^n)).intervalIntegrable 0 u
    have hi := norm_integral_le_of_norm_le
      (f := fun s => a (s,v)*(picardIterate a g y₀ n (s,v)-W (s,v))) hu.1
      (Eventually.of_forall (fun s hs => by
        simpa [Real.norm_eq_abs] using hb s (Ioc_subset_Icc_self hs))) hbound
    have hnf : (n.factorial : ℝ) ≠ 0 := by positivity
    have hns : ((n:ℝ)+1) ≠ 0 := by positivity
    have hInt : (∫ s in 0..u, (C*M^(n+1)/(n.factorial : ℝ))*s^n) =
        C*(M*u)^(n+1)/((n+1).factorial : ℝ) := by
      rw [intervalIntegral.integral_const_mul, integral_pow]
      simp only [zero_pow (Nat.succ_ne_zero n), sub_zero, Nat.factorial_succ,
        Nat.cast_mul, Nat.cast_add, Nat.cast_one, mul_pow]
      field_simp
    rw [hInt] at hi
    simpa [Real.norm_eq_abs] using hi

/-- Graph node EXT:linear-volterra-param: the
factorial bounds give uniform convergence of Picard iterates on the closed box. -/
theorem picardIterate_uniform_convergence {a g W : ℝ × ℝ → ℝ} {y₀ : ℝ → ℝ}
    {U lo hi M C : ℝ} (ha : Continuous a) (hg : Continuous g) (hy : Continuous y₀)
    (hW : ContinuousOn W (Icc 0 U ×ˢ Icc lo hi)) (hM : 0 ≤ M) (hC : 0 ≤ C)
    (hab : ∀ p ∈ Icc 0 U ×ˢ Icc lo hi, |a p| ≤ M)
    (hCb : ∀ p ∈ Icc 0 U ×ˢ Icc lo hi, |y₀ p.2-W p| ≤ C)
    (hWe : ∀ u ∈ Icc 0 U, ∀ v ∈ Icc lo hi,
      W (u,v) = y₀ v + ∫ s in 0..u, (a (s,v)*W (s,v)+g (s,v))) :
    ∀ ε > 0, ∀ᶠ n : ℕ in atTop, ∀ u ∈ Icc 0 U, ∀ v ∈ Icc lo hi,
      |picardIterate a g y₀ n (u,v)-W (u,v)| < ε := by
  intro ε hε
  have hl := (FloorSemiring.tendsto_pow_div_factorial_atTop (M*U)).const_mul C
  have hl' : Tendsto (fun n : ℕ => C*(M*U)^n/(n.factorial : ℝ)) atTop (𝓝 0) := by
    simpa only [mul_zero, mul_div_assoc] using hl
  have hs := hl'.eventually (Iio_mem_nhds hε)
  filter_upwards [hs] with n hn
  intro u hu v hv
  have hb := picardIterate_error_factorial ha hg hy hW hM hab hCb hWe n u hu v hv
  apply hb.trans_lt
  apply lt_of_le_of_lt _ hn
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply mul_le_mul_of_nonneg_left _ hC
  exact pow_le_pow_left₀ (mul_nonneg hM hu.1) (mul_le_mul_of_nonneg_left hu.2 hM) n

/-- Graph node EXT:linear-volterra-param:
Picard iterates on the closed box depend only on the coefficients there. -/
theorem picardIterate_eqOn {U lo hi : ℝ} {a g A G : ℝ × ℝ → ℝ} {y₀ Y : ℝ → ℝ}
    (ha : EqOn a A (Icc 0 U ×ˢ Icc lo hi))
    (hg : EqOn g G (Icc 0 U ×ˢ Icc lo hi)) (hy : EqOn y₀ Y (Icc lo hi)) (n : ℕ) :
    EqOn (picardIterate a g y₀ n) (picardIterate A G Y n) (Icc 0 U ×ˢ Icc lo hi) := by
  induction n with
  | zero => intro p hp; exact hy hp.2
  | succ n hn =>
    intro p hp
    simp only [picardIterate, hy hp.2]
    congr 1
    apply integral_congr
    intro s hs
    rw [uIcc_of_le hp.1.1] at hs
    have hsp : (s,p.2) ∈ Icc 0 U ×ˢ Icc lo hi :=
      ⟨⟨hs.1,hs.2.trans hp.1.2⟩,hp.2⟩
    dsimp only
    rw [ha hsp, hg hsp, hn hsp]

/-- Graph node EXT:linear-volterra-param:
Picard iteration converges uniformly to the unique continuous solution on the
closed box for jointly continuous coefficients and continuous initial datum. -/
theorem picardIterate_uniform_on_closedBox {U lo hi : ℝ} (hU : 0 ≤ U) (hV : lo ≤ hi)
    {a g W : ℝ × ℝ → ℝ} {y₀ : ℝ → ℝ}
    (ha : ContinuousOn a (Icc 0 U ×ˢ Icc lo hi))
    (hg : ContinuousOn g (Icc 0 U ×ˢ Icc lo hi)) (hy : ContinuousOn y₀ (Icc lo hi))
    (hW : ContinuousOn W (Icc 0 U ×ˢ Icc lo hi))
    (hWe : ∀ u ∈ Icc 0 U, ∀ v ∈ Icc lo hi,
      W (u,v) = y₀ v + ∫ s in 0..u, (a (s,v)*W (s,v)+g (s,v))) :
    ∀ ε > 0, ∀ᶠ n : ℕ in atTop, ∀ u ∈ Icc 0 U, ∀ v ∈ Icc lo hi,
      |picardIterate a g y₀ n (u,v)-W (u,v)| < ε := by
  obtain ⟨A,hA,hAe⟩ := box_continuous_extension hU hV ha
  obtain ⟨G,hG,hGe⟩ := box_continuous_extension hU hV hg
  let Y : ℝ → ℝ := fun v => y₀ (intervalClamp lo hi v)
  have hY : Continuous Y :=
    hy.comp_continuous (by unfold intervalClamp; fun_prop) (intervalClamp_mem hV)
  have hYe : EqOn Y y₀ (Icc lo hi) := by
    intro v hv
    simp [Y,intervalClamp_eq hv]
  have hK : IsCompact (Icc 0 U ×ˢ Icc lo hi) := isCompact_Icc.prod isCompact_Icc
  obtain ⟨M₀,hM₀⟩ := hK.exists_bound_of_continuousOn hA.continuousOn
  obtain ⟨C₀,hC₀⟩ := hK.exists_bound_of_continuousOn
    ((hY.comp continuous_snd).continuousOn.sub hW)
  let M := max M₀ 0
  let C := max C₀ 0
  have hab : ∀ p ∈ Icc 0 U ×ˢ Icc lo hi, |A p| ≤ M := by
    intro p hp
    have hb : |A p| ≤ M₀ := by simpa [Real.norm_eq_abs] using hM₀ p hp
    exact hb.trans (le_max_left _ _)
  have hCb : ∀ p ∈ Icc 0 U ×ˢ Icc lo hi, |Y p.2-W p| ≤ C := by
    intro p hp
    have hb : |Y p.2-W p| ≤ C₀ := by simpa [Real.norm_eq_abs] using hC₀ p hp
    exact hb.trans (le_max_left _ _)
  have he : ∀ u ∈ Icc 0 U, ∀ v ∈ Icc lo hi,
      W (u,v) = Y v + ∫ s in 0..u, (A (s,v)*W (s,v)+G (s,v)) := by
    intro u hu v hv
    rw [hWe u hu v hv, hYe hv]
    congr 1
    apply integral_congr
    intro s hs
    rw [uIcc_of_le hu.1] at hs
    have hsp : (s,v) ∈ Icc 0 U ×ˢ Icc lo hi := ⟨⟨hs.1,hs.2.trans hu.2⟩,hv⟩
    dsimp only
    rw [hAe hsp,hGe hsp]
  intro ε hε
  have hevent := picardIterate_uniform_convergence hA hG hY hW
    (le_max_right M₀ 0) (le_max_right C₀ 0) hab hCb he ε hε
  filter_upwards [hevent] with n hn
  intro u hu v hv
  rw [picardIterate_eqOn hAe.symm hGe.symm hYe.symm n ⟨hu,hv⟩]
  exact hn u hu v hv

end CriticalCollapse.W3V3
