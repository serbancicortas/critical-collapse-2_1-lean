module

public import CriticalCollapse.Proofs.Locex161.FlatApps
public import CriticalCollapse.Proofs.Loc4.Leibniz
public import CriticalCollapse.Proofs.Loc4b.ProdExp

/-!
Calculus facts used in LOCEX-W (W-c) include
temporal iterates of sums, differences, `ρ`-multiples and zero functions, and the
commutation `∂_t^k ∂_ρ² = ∂_ρ² ∂_t^k` on the sideways trapezoid.
-/

@[expose] public section

namespace CriticalCollapse.Locex173

open Set Loc4 CriticalCollapse.LocexLean CriticalCollapse.Locex161

/-- Temporal iterates of a function vanishing on `D` vanish on `D`. -/
theorem iterate_partialV_eqOn_zero {D : Set (ℝ × ℝ)} {f : ℝ × ℝ → ℝ}
    (h : EqOn f (fun _ => 0) D) :
    ∀ n : ℕ, EqOn ((partialV D)^[n] f) (fun _ => 0) D := by
  intro n
  induction n with
  | zero => simpa using h
  | succ n ih =>
      intro p hp
      rw [Function.iterate_succ_apply', DoubleNull.partialV_congr ih hp]
      exact partialV_const 0

theorem iterate_partialV_add {D : Set (ℝ × ℝ)} (hs : UniqueDiffOn ℝ D) (n : ℕ)
    {f g : ℝ × ℝ → ℝ} (hf : ContDiffOn ℝ n f D) (hg : ContDiffOn ℝ n g D) :
    EqOn ((partialV D)^[n] (fun q => f q + g q))
      (fun q => (partialV D)^[n] f q + (partialV D)^[n] g q) D := by
  rw [Loc4b.partialV_eq_dirD]
  exact iterate_dirD_add hs n hf hg

theorem iterate_partialV_sub {D : Set (ℝ × ℝ)} (hs : UniqueDiffOn ℝ D) (n : ℕ) :
    ∀ {f g : ℝ × ℝ → ℝ}, ContDiffOn ℝ n f D → ContDiffOn ℝ n g D →
      EqOn ((partialV D)^[n] (fun q => f q - g q))
        (fun q => (partialV D)^[n] f q - (partialV D)^[n] g q) D := by
  rw [Loc4b.partialV_eq_dirD]
  induction n with
  | zero => intro f g _ _; simp [EqOn]
  | succ n ih =>
    intro f g hf hg
    simp only [Function.iterate_succ_apply]
    have hstep : EqOn (dirD D (0, 1) (fun q => f q - g q))
        (fun q => dirD D (0, 1) f q - dirD D (0, 1) g q) D := by
      intro p hp
      have df := (hf.differentiableOn (by simp)) p hp
      have dg := (hg.differentiableOn (by simp)) p hp
      simp [dirD, fderivWithin_fun_sub (hs p hp) df dg]
    intro p hp
    rw [iterate_dirD_congr n hstep hp]
    exact ih (contDiffOn_dirD hs hf) (contDiffOn_dirD hs hg) hp

/-- `∂_t^n (ρ f) = ρ ∂_t^n f`: the radial coordinate is independent of `t`. -/
theorem iterate_partialV_fst_mul {D : Set (ℝ × ℝ)} (hs : UniqueDiffOn ℝ D) (n : ℕ) :
    ∀ {f : ℝ × ℝ → ℝ}, ContDiffOn ℝ n f D →
      EqOn ((partialV D)^[n] (fun q => q.1 * f q)) (fun q => q.1 * (partialV D)^[n] f q) D := by
  induction n with
  | zero => intro f _; simp [EqOn]
  | succ n ih =>
    intro f hf
    have hstep : EqOn (partialV D (fun q => q.1 * f q)) (fun q => q.1 * partialV D f q) D := by
      intro p hp
      have df : DifferentiableWithinAt ℝ f D p := (hf.differentiableOn (by simp)) p hp
      rw [DoubleNull.partialV_mul (hs p hp) differentiableWithinAt_fst df,
        partialV_fst (hs p hp)]
      ring
    have hf' : ContDiffOn ℝ n (partialV D f) D := by
      rw [Loc4b.partialV_eq_dirD]; exact contDiffOn_dirD hs hf
    intro p hp
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply,
      iterate_partialV_congr hstep n hp]
    exact ih hf' hp

/-- `∂_ρ ∂_t^k w = ∂_t^k ∂_ρ w` on `T` for `w ∈ C^{k+1}(T)`. -/
theorem partialU_iterate_partialV_succ {u v : ℝ} (huv : u < v) :
    ∀ (k : ℕ) {w : ℝ × ℝ → ℝ}, ContDiffOn ℝ (k + 1 : ℕ) w (energyTrapezoid u v) →
      EqOn (partialU (energyTrapezoid u v) ((partialV (energyTrapezoid u v))^[k] w))
        ((partialV (energyTrapezoid u v))^[k] (partialU (energyTrapezoid u v) w))
        (energyTrapezoid u v) := by
  have hT := trapezoid_uniqueDiffOn huv
  have hcl : energyTrapezoid u v ⊆ closure (interior (energyTrapezoid u v)) := by
    rw [locexE_trapezoid_eq_deltaJ]; exact Loc4b.subset_closure_interior_deltaJ u (sub_pos.mpr huv)
  intro k
  induction k with
  | zero => intro w _ y _; rfl
  | succ k ih =>
    intro w hw
    have hw2 : ContDiffOn ℝ 2 w (energyTrapezoid u v) := hw.of_le (by
      exact_mod_cast (by omega : 2 ≤ k + 1 + 1))
    have hv' : ContDiffOn ℝ (k + 1 : ℕ) (partialV (energyTrapezoid u v) w)
        (energyTrapezoid u v) := by
      rw [Loc4b.partialV_eq_dirD]; exact contDiffOn_dirD hT hw
    intro y hy
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply]
    have e1 := ih hv' hy
    have e2 : EqOn (partialU (energyTrapezoid u v) (partialV (energyTrapezoid u v) w))
        (partialV (energyTrapezoid u v) (partialU (energyTrapezoid u v) w))
        (energyTrapezoid u v) :=
      fun z hz => DoubleNull.partialU_partialV_comm hw2 hT hz (hcl hz)
    rw [e1]
    exact iterate_partialV_congr e2 k hy

/-- `∂_t^k ∂_ρ² φ = ∂_ρ² ∂_t^k φ` on `T` for `φ ∈ C^{k+2}(T)`. -/
theorem iterate_partialV_partialUU {u v : ℝ} (huv : u < v) (k : ℕ) {φ : ℝ × ℝ → ℝ}
    (hφ : ContDiffOn ℝ (k + 2 : ℕ) φ (energyTrapezoid u v)) :
    EqOn ((partialV (energyTrapezoid u v))^[k]
        (partialU (energyTrapezoid u v) (partialU (energyTrapezoid u v) φ)))
      (partialU (energyTrapezoid u v) (partialU (energyTrapezoid u v)
        ((partialV (energyTrapezoid u v))^[k] φ))) (energyTrapezoid u v) := by
  have hT := trapezoid_uniqueDiffOn huv
  have hU : ContDiffOn ℝ (k + 1 : ℕ) (partialU (energyTrapezoid u v) φ) (energyTrapezoid u v) := by
    rw [Loc4b.partialU_eq_dirD]; exact contDiffOn_dirD hT hφ
  have hφ1 : ContDiffOn ℝ (k + 1 : ℕ) φ (energyTrapezoid u v) :=
    hφ.of_le (by exact_mod_cast (by omega : k + 1 ≤ k + 2))
  intro p hp
  rw [← partialU_iterate_partialV_succ huv k hU hp]
  exact DoubleNull.partialU_congr (partialU_iterate_partialV_succ huv k hφ1).symm hp

end CriticalCollapse.Locex173
