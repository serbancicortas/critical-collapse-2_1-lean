module

public import Mathlib

@[expose] public section

/-!
# Global existence and uniqueness for linear ODE systems (external node `EXT:picard-lindelof`)

Mathlib's Picard–Lindelöf theorem (`IsPicardLindelof.exists_eq_forall_mem_Icc_hasDerivWithinAt`)
is local: its time interval is limited by `L · T ≤ a`, which fails for a linear field on a long
interval. The graph consumers (D51#radius-ode, the lapse ODEs of Def 6.1, the triangular transport
along `V = 0` of L51, MG-W3V, CTX-GOU) use the *global* statement for linear systems
`y' = A(t) y + b(t)` with coefficients continuous on a compact interval `[t₀, t₁]`.

We prove it here for `A : ℝ → E →L[ℝ] E`, `b : ℝ → E` with `E` any real Banach space (so in
particular for `ℝ`, `ℝⁿ = Fin n → ℝ`, and triangular systems), with the initial time `τ`
anywhere in `[t₀, t₁]`: existence by chopping `[t₀, t₁]` into pieces of uniform length on
which Mathlib's local theorem applies, gluing; uniqueness from Mathlib's `ODE_solution_unique_*`.
Solutions are taken in the sense `HasDerivWithinAt y (A t (y t) + b t) (Icc t₀ t₁) t` for all
`t ∈ [t₀, t₁]` (one-sided derivatives at the endpoints).
-/

namespace CriticalCollapse
namespace Ext

open Set Filter Topology Metric
open scoped NNReal

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Gluing two solutions of `y' = F(t, y)` on adjacent closed intervals `[a, s]`, `[s, c]` that
agree at `s`. -/
lemma hasDerivWithinAt_glue {F : ℝ → E → E} {y z : ℝ → E} {a s c : ℝ} (has : a ≤ s)
    (hsc : s ≤ c)
    (hy : ∀ t ∈ Icc a s, HasDerivWithinAt y (F t (y t)) (Icc a s) t)
    (hz : ∀ t ∈ Icc s c, HasDerivWithinAt z (F t (z t)) (Icc s c) t)
    (hyz : y s = z s) :
    ∀ t ∈ Icc a c, HasDerivWithinAt (fun t => if t ≤ s then y t else z t)
      (F t (if t ≤ s then y t else z t)) (Icc a c) t := by
  set w : ℝ → E := fun t => if t ≤ s then y t else z t with hw
  have hwy : ∀ t ∈ Icc a s, w t = y t := fun t ht => by simp [hw, ht.2]
  have hwz : ∀ t ∈ Icc s c, w t = z t := by
    intro t ht
    rcases ht.1.eq_or_lt with h | h
    · subst h; simp [hw, hyz]
    · simp [hw, not_le.mpr h]
  intro t ht
  show HasDerivWithinAt w (F t (w t)) (Icc a c) t
  rw [← Icc_union_Icc_eq_Icc has hsc]
  apply HasDerivWithinAt.union
  · by_cases hts : t ∈ Icc a s
    · rw [hwy t hts]
      exact (hy t hts).congr hwy (hwy t hts)
    · apply hasDerivWithinAt_iff_hasFDerivWithinAt.mpr
      apply HasFDerivWithinAt.of_notMem_closure
      rwa [closure_Icc]
  · by_cases hts : t ∈ Icc s c
    · rw [hwz t hts]
      exact (hz t hts).congr hwz (hwz t hts)
    · apply hasDerivWithinAt_iff_hasFDerivWithinAt.mpr
      apply HasFDerivWithinAt.of_notMem_closure
      rwa [closure_Icc]

/-- Local existence with a uniform time step for the linear system `y' = A(t) y + b(t)`. -/
lemma linearODE_local [CompleteSpace E] {A : ℝ → E →L[ℝ] E} {b : ℝ → E} {t₀ t₁ : ℝ}
    (hA : ContinuousOn A (Icc t₀ t₁)) (hb : ContinuousOn b (Icc t₀ t₁)) :
    ∃ h > (0 : ℝ), ∀ s ∈ Icc t₀ t₁, ∀ x : E, ∃ y : ℝ → E, y s = x ∧
      ∀ t ∈ Icc (max (s - h) t₀) (min (s + h) t₁),
        HasDerivWithinAt y (A t (y t) + b t) (Icc (max (s - h) t₀) (min (s + h) t₁)) t := by
  obtain ⟨CA, hCA⟩ := isCompact_Icc.exists_bound_of_continuousOn hA
  obtain ⟨CB, hCB⟩ := isCompact_Icc.exists_bound_of_continuousOn hb
  set M : ℝ := max CA 0 with hM
  set B : ℝ := max CB 0 with hB
  have hM0 : 0 ≤ M := le_max_right _ _
  have hB0 : 0 ≤ B := le_max_right _ _
  have hAM : ∀ t ∈ Icc t₀ t₁, ‖A t‖ ≤ M := fun t ht => (hCA t ht).trans (le_max_left _ _)
  have hbB : ∀ t ∈ Icc t₀ t₁, ‖b t‖ ≤ B := fun t ht => (hCB t ht).trans (le_max_left _ _)
  set h : ℝ := 1 / (2 * M + B + 1) with hh
  have hpos : 0 < 2 * M + B + 1 := by positivity
  have hh0 : 0 < h := by positivity
  refine ⟨h, hh0, fun s hs x => ?_⟩
  set tmin := max (s - h) t₀ with htmin
  set tmax := min (s + h) t₁ with htmax
  have hsmem : s ∈ Icc tmin tmax :=
    ⟨max_le (by linarith) hs.1, le_min (by linarith) hs.2⟩
  have hsub : Icc tmin tmax ⊆ Icc t₀ t₁ :=
    Icc_subset_Icc (le_max_right _ _) (min_le_right _ _)
  let f : ℝ → E → E := fun t u => A t u + b t
  set X : ℝ := ‖x‖ with hX
  have hX0 : 0 ≤ X := norm_nonneg _
  let a : ℝ≥0 := ⟨X + 1, by positivity⟩
  let L : ℝ≥0 := ⟨M * (2 * X + 1) + B, by positivity⟩
  let K : ℝ≥0 := ⟨M, hM0⟩
  have hPL : IsPicardLindelof f (⟨s, hsmem⟩ : Icc tmin tmax) x a 0 L K := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro t ht
      apply LipschitzOnWith.of_dist_le_mul
      intro u _ v _
      simp only [f, dist_eq_norm]
      rw [add_sub_add_right_eq_sub, ← map_sub]
      exact ((A t).le_opNorm _).trans
        (mul_le_mul_of_nonneg_right (hAM t (hsub ht)) (norm_nonneg _))
    · intro u _
      exact ((hA.mono hsub).clm_apply continuousOn_const).add (hb.mono hsub)
    · intro t ht u hu
      simp only [f, L]
      rw [mem_closedBall, dist_eq_norm] at hu
      change ‖u - x‖ ≤ X + 1 at hu
      have hu' : ‖u‖ ≤ 2 * X + 1 := by
        have := norm_le_insert' u x
        linarith
      calc ‖A t u + b t‖ ≤ ‖A t u‖ + ‖b t‖ := norm_add_le _ _
        _ ≤ ‖A t‖ * ‖u‖ + ‖b t‖ := by gcongr; exact (A t).le_opNorm u
        _ ≤ M * (2 * X + 1) + B := by
          gcongr
          · exact hAM t (hsub ht)
          · exact hbB t (hsub ht)
    · rw [NNReal.coe_zero, sub_zero]
      change (M * (2 * X + 1) + B) * max (tmax - s) (s - tmin) ≤ X + 1
      have hmax : max (tmax - s) (s - tmin) ≤ h :=
        max_le (by rw [htmax]; have := min_le_left (s + h) t₁; linarith)
          (by rw [htmin]; have := le_max_left (s - h) t₀; linarith)
      have hmax0 : 0 ≤ max (tmax - s) (s - tmin) :=
        le_max_of_le_left (by linarith [hsmem.2])
      calc (M * (2 * X + 1) + B) * max (tmax - s) (s - tmin)
          ≤ (M * (2 * X + 1) + B) * h := by gcongr
        _ ≤ X + 1 := by
          rw [hh, mul_one_div, div_le_iff₀ hpos]
          nlinarith
  obtain ⟨y, hy0, hy⟩ := hPL.exists_eq_forall_mem_Icc_hasDerivWithinAt₀
  exact ⟨y, hy0, hy⟩

/-- Forward global existence from an initial time `τ` to the right endpoint `t₁`. -/
lemma linearODE_exists_forward [CompleteSpace E] {A : ℝ → E →L[ℝ] E} {b : ℝ → E} {t₀ t₁ : ℝ}
    (hA : ContinuousOn A (Icc t₀ t₁)) (hb : ContinuousOn b (Icc t₀ t₁))
    {τ : ℝ} (hτ : τ ∈ Icc t₀ t₁) (y₀ : E) :
    ∃ y : ℝ → E, y τ = y₀ ∧
      ∀ t ∈ Icc τ t₁, HasDerivWithinAt y (A t (y t) + b t) (Icc τ t₁) t := by
  obtain ⟨h, hh0, hloc⟩ := linearODE_local hA hb
  have P : ∀ n : ℕ, ∃ y : ℝ → E, y τ = y₀ ∧
      ∀ t ∈ Icc τ (min (τ + (n + 1) * h) t₁),
        HasDerivWithinAt y (A t (y t) + b t) (Icc τ (min (τ + (n + 1) * h) t₁)) t := by
    intro n
    induction n with
    | zero =>
      obtain ⟨y, hy0, hy⟩ := hloc τ hτ y₀
      refine ⟨y, hy0, fun t ht => ?_⟩
      have hsub : Icc τ (min (τ + ((0 : ℕ) + 1) * h) t₁) ⊆ Icc (max (τ - h) t₀) (min (τ + h) t₁) :=
        Icc_subset_Icc (max_le (by linarith) hτ.1) (by simp)
      exact (hy t (hsub ht)).mono hsub
    | succ n ih =>
      obtain ⟨y, hy0, hy⟩ := ih
      set s := min (τ + (n + 1) * h) t₁ with hs
      have hτs : τ ≤ s := le_min (by have : (0 : ℝ) ≤ (n + 1) * h := by positivity
                                     linarith) hτ.2
      have hsI : s ∈ Icc t₀ t₁ := ⟨hτ.1.trans hτs, min_le_right _ _⟩
      obtain ⟨z, hz0, hz⟩ := hloc s hsI (y s)
      have hsc : s ≤ min (s + h) t₁ := le_min (by linarith) hsI.2
      have hzsub : Icc s (min (s + h) t₁) ⊆ Icc (max (s - h) t₀) (min (s + h) t₁) :=
        Icc_subset_Icc (max_le (by linarith) hsI.1) le_rfl
      have hz' : ∀ t ∈ Icc s (min (s + h) t₁),
          HasDerivWithinAt z (A t (z t) + b t) (Icc s (min (s + h) t₁)) t :=
        fun t ht => (hz t (hzsub ht)).mono hzsub
      have hglue := hasDerivWithinAt_glue (F := fun t u => A t u + b t) hτs hsc hy hz'
        hz0.symm
      refine ⟨fun t => if t ≤ s then y t else z t, by simp [hτs, hy0], fun t ht => ?_⟩
      have hsub : Icc τ (min (τ + ((n + 1 : ℕ) + 1) * h) t₁) ⊆ Icc τ (min (s + h) t₁) := by
        apply Icc_subset_Icc le_rfl
        rcases le_total (τ + (n + 1) * h) t₁ with hle | hle
        · rw [hs, min_eq_left hle]; push_cast
          refine min_le_min ?_ le_rfl
          linarith
        · rw [hs, min_eq_right hle]
          refine le_min ?_ (min_le_right _ _)
          exact (min_le_right _ _).trans (by linarith)
      exact (hglue t (hsub ht)).mono hsub
  obtain ⟨n, hn⟩ := exists_nat_gt ((t₁ - τ) / h)
  obtain ⟨y, hy0, hy⟩ := P n
  have hmin : min (τ + (n + 1) * h) t₁ = t₁ := by
    apply min_eq_right
    rw [div_lt_iff₀ hh0] at hn
    nlinarith
  rw [hmin] at hy
  exact ⟨y, hy0, hy⟩

/-- Backward global existence from an initial time `τ` to the left endpoint `t₀`. -/
lemma linearODE_exists_backward [CompleteSpace E] {A : ℝ → E →L[ℝ] E} {b : ℝ → E} {t₀ t₁ : ℝ}
    (hA : ContinuousOn A (Icc t₀ t₁)) (hb : ContinuousOn b (Icc t₀ t₁))
    {τ : ℝ} (hτ : τ ∈ Icc t₀ t₁) (y₀ : E) :
    ∃ y : ℝ → E, y τ = y₀ ∧
      ∀ t ∈ Icc t₀ τ, HasDerivWithinAt y (A t (y t) + b t) (Icc t₀ τ) t := by
  obtain ⟨h, hh0, hloc⟩ := linearODE_local hA hb
  have P : ∀ n : ℕ, ∃ y : ℝ → E, y τ = y₀ ∧
      ∀ t ∈ Icc (max (τ - (n + 1) * h) t₀) τ,
        HasDerivWithinAt y (A t (y t) + b t) (Icc (max (τ - (n + 1) * h) t₀) τ) t := by
    intro n
    induction n with
    | zero =>
      obtain ⟨y, hy0, hy⟩ := hloc τ hτ y₀
      refine ⟨y, hy0, fun t ht => ?_⟩
      have hsub : Icc (max (τ - ((0 : ℕ) + 1) * h) t₀) τ ⊆ Icc (max (τ - h) t₀) (min (τ + h) t₁) :=
        Icc_subset_Icc (by simp) (le_min (by linarith) hτ.2)
      exact (hy t (hsub ht)).mono hsub
    | succ n ih =>
      obtain ⟨y, hy0, hy⟩ := ih
      set s := max (τ - (n + 1) * h) t₀ with hs
      have hsτ : s ≤ τ := max_le (by have : (0 : ℝ) ≤ (n + 1) * h := by positivity
                                     linarith) hτ.1
      have hsI : s ∈ Icc t₀ t₁ := ⟨le_max_right _ _, hsτ.trans hτ.2⟩
      obtain ⟨z, hz0, hz⟩ := hloc s hsI (y s)
      have hcs : max (s - h) t₀ ≤ s := max_le (by linarith) hsI.1
      have hzsub : Icc (max (s - h) t₀) s ⊆ Icc (max (s - h) t₀) (min (s + h) t₁) :=
        Icc_subset_Icc le_rfl (le_min (by linarith) hsI.2)
      have hz' : ∀ t ∈ Icc (max (s - h) t₀) s,
          HasDerivWithinAt z (A t (z t) + b t) (Icc (max (s - h) t₀) s) t :=
        fun t ht => (hz t (hzsub ht)).mono hzsub
      have hglue := hasDerivWithinAt_glue (F := fun t u => A t u + b t) hcs hsτ hz' hy hz0
      refine ⟨fun t => if t ≤ s then z t else y t, ?_, fun t ht => ?_⟩
      · rcases hsτ.eq_or_lt with heq | hlt
        · simp [← heq, hz0, heq ▸ hy0]
        · simp [not_le.mpr hlt, hy0]
      have hsub : Icc (max (τ - ((n + 1 : ℕ) + 1) * h) t₀) τ ⊆ Icc (max (s - h) t₀) τ := by
        apply Icc_subset_Icc _ le_rfl
        rcases le_total t₀ (τ - (n + 1) * h) with hle | hle
        · rw [hs, max_eq_left hle]; push_cast
          refine max_le_max ?_ le_rfl
          linarith
        · rw [hs, max_eq_right hle]
          refine max_le ?_ (le_max_right _ _)
          exact (by linarith : t₀ - h ≤ t₀).trans (le_max_right _ _)
      exact (hglue t (hsub ht)).mono hsub
  obtain ⟨n, hn⟩ := exists_nat_gt ((τ - t₀) / h)
  obtain ⟨y, hy0, hy⟩ := P n
  have hmax : max (τ - (n + 1) * h) t₀ = t₀ := by
    apply max_eq_right
    rw [div_lt_iff₀ hh0] at hn
    nlinarith
  rw [hmax] at hy
  exact ⟨y, hy0, hy⟩

/-- External node EXT:picard-lindelof (form used by D51#radius-ode, Def 6.1 lapse ODEs
(P:data-omegaepsilon-on-uepsilon-1/2), L51 triangular transport along `V = 0`, MG-W3V,
CTX-GOU): **global existence for linear ODE systems.** Let `E` be a real Banach space,
`A : ℝ → (E →L[ℝ] E)` and `b : ℝ → E` continuous on `[t₀, t₁]`, `τ ∈ [t₀, t₁]` and `y₀ ∈ E`.
Then there is `y` with `y τ = y₀` and `y'(t) = A(t) y(t) + b(t)` for all `t ∈ [t₀, t₁]`
(derivatives within `[t₀, t₁]`, one-sided at the endpoints). -/
theorem linearODE_exists [CompleteSpace E] {A : ℝ → E →L[ℝ] E} {b : ℝ → E} {t₀ t₁ : ℝ}
    (hA : ContinuousOn A (Icc t₀ t₁)) (hb : ContinuousOn b (Icc t₀ t₁))
    {τ : ℝ} (hτ : τ ∈ Icc t₀ t₁) (y₀ : E) :
    ∃ y : ℝ → E, y τ = y₀ ∧
      ∀ t ∈ Icc t₀ t₁, HasDerivWithinAt y (A t (y t) + b t) (Icc t₀ t₁) t := by
  obtain ⟨y₁, hy₁0, hy₁⟩ := linearODE_exists_backward hA hb hτ y₀
  obtain ⟨y₂, hy₂0, hy₂⟩ := linearODE_exists_forward hA hb hτ y₀
  have hglue := hasDerivWithinAt_glue (F := fun t u => A t u + b t) hτ.1 hτ.2 hy₁ hy₂
    (hy₁0.trans hy₂0.symm)
  exact ⟨fun t => if t ≤ τ then y₁ t else y₂ t, by simp [hy₁0], hglue⟩

/-- External node EXT:picard-lindelof (form used by D51#radius-ode, Def 6.1 lapse ODEs, L51
triangular transport along `V = 0`, MG-W3V, CTX-GOU): **uniqueness for linear ODE systems.**
With `A`, `b` continuous on `[t₀, t₁]` and `τ ∈ [t₀, t₁]`, two solutions of
`y' = A(t) y + b(t)` on `[t₀, t₁]` that agree at `τ` agree on `[t₀, t₁]`. -/
theorem linearODE_unique {A : ℝ → E →L[ℝ] E} {b : ℝ → E} {t₀ t₁ : ℝ}
    (hA : ContinuousOn A (Icc t₀ t₁))
    {τ : ℝ} (hτ : τ ∈ Icc t₀ t₁) {y z : ℝ → E}
    (hy : ∀ t ∈ Icc t₀ t₁, HasDerivWithinAt y (A t (y t) + b t) (Icc t₀ t₁) t)
    (hz : ∀ t ∈ Icc t₀ t₁, HasDerivWithinAt z (A t (z t) + b t) (Icc t₀ t₁) t)
    (hyz : y τ = z τ) :
    EqOn y z (Icc t₀ t₁) := by
  obtain ⟨CA, hCA⟩ := isCompact_Icc.exists_bound_of_continuousOn hA
  set M : ℝ := max CA 0 with hM
  have hM0 : 0 ≤ M := le_max_right _ _
  have hAM : ∀ t ∈ Icc t₀ t₁, ‖A t‖ ≤ M := fun t ht => (hCA t ht).trans (le_max_left _ _)
  let K : ℝ≥0 := ⟨M, hM0⟩
  have hlip : ∀ t ∈ Icc t₀ t₁, LipschitzOnWith K (fun u => A t u + b t) univ := by
    intro t ht
    apply LipschitzOnWith.of_dist_le_mul
    intro u _ v _
    simp only [dist_eq_norm, K]
    rw [add_sub_add_right_eq_sub, ← map_sub]
    exact ((A t).le_opNorm _).trans
      (mul_le_mul_of_nonneg_right (hAM t ht) (norm_nonneg _))
  have hyc : ContinuousOn y (Icc t₀ t₁) := fun t ht => (hy t ht).continuousWithinAt
  have hzc : ContinuousOn z (Icc t₀ t₁) := fun t ht => (hz t ht).continuousWithinAt
  rw [← Icc_union_Icc_eq_Icc hτ.1 hτ.2]
  apply EqOn.union
  · have hss : Ioc t₀ τ ⊆ Icc t₀ t₁ := fun t ht => ⟨ht.1.le, ht.2.trans hτ.2⟩
    have hmem : ∀ t ∈ Ioc t₀ τ, Icc t₀ t₁ ∈ 𝓝[Iic t] t := fun t ht =>
      Icc_mem_nhdsLE_of_mem ⟨ht.1, ht.2.trans hτ.2⟩
    exact ODE_solution_unique_of_mem_Icc_left (v := fun t u => A t u + b t) (s := fun _ => univ)
      (fun t ht => hlip t (hss ht))
      (hyc.mono (Icc_subset_Icc_right hτ.2))
      (fun t ht => (hy t (hss ht)).mono_of_mem_nhdsWithin (hmem t ht)) (fun _ _ => trivial)
      (hzc.mono (Icc_subset_Icc_right hτ.2))
      (fun t ht => (hz t (hss ht)).mono_of_mem_nhdsWithin (hmem t ht)) (fun _ _ => trivial) hyz
  · have hss : Ico τ t₁ ⊆ Icc t₀ t₁ := fun t ht => ⟨hτ.1.trans ht.1, ht.2.le⟩
    have hmem : ∀ t ∈ Ico τ t₁, Icc t₀ t₁ ∈ 𝓝[Ici t] t := fun t ht =>
      Icc_mem_nhdsGE_of_mem ⟨hτ.1.trans ht.1, ht.2⟩
    exact ODE_solution_unique_of_mem_Icc_right (v := fun t u => A t u + b t) (s := fun _ => univ)
      (fun t ht => hlip t (hss ht))
      (hyc.mono (Icc_subset_Icc_left hτ.1))
      (fun t ht => (hy t (hss ht)).mono_of_mem_nhdsWithin (hmem t ht)) (fun _ _ => trivial)
      (hzc.mono (Icc_subset_Icc_left hτ.1))
      (fun t ht => (hz t (hss ht)).mono_of_mem_nhdsWithin (hmem t ht)) (fun _ _ => trivial) hyz

/-- External node EXT:picard-lindelof (form used by D51#radius-ode, Def 6.1 lapse ODEs, L51,
MG-W3V, CTX-GOU), the node's SOURCE_CONCLUSION: **a linear ODE system with continuous
coefficients has a unique global solution for given initial values.** For `A`, `b` continuous on
`[t₀, t₁]`, `τ ∈ [t₀, t₁]` and `y₀ ∈ E` (a real Banach space), there is a solution `y` of
`y' = A(t) y + b(t)` on `[t₀, t₁]` with `y τ = y₀`, and every solution with this initial value
agrees with it on `[t₀, t₁]`. -/
theorem linearODE_existsUnique [CompleteSpace E] {A : ℝ → E →L[ℝ] E} {b : ℝ → E} {t₀ t₁ : ℝ}
    (hA : ContinuousOn A (Icc t₀ t₁)) (hb : ContinuousOn b (Icc t₀ t₁))
    {τ : ℝ} (hτ : τ ∈ Icc t₀ t₁) (y₀ : E) :
    ∃ y : ℝ → E, (y τ = y₀ ∧
      ∀ t ∈ Icc t₀ t₁, HasDerivWithinAt y (A t (y t) + b t) (Icc t₀ t₁) t) ∧
      ∀ z : ℝ → E, z τ = y₀ →
        (∀ t ∈ Icc t₀ t₁, HasDerivWithinAt z (A t (z t) + b t) (Icc t₀ t₁) t) →
        EqOn z y (Icc t₀ t₁) := by
  obtain ⟨y, hy0, hy⟩ := linearODE_exists hA hb hτ y₀
  exact ⟨y, ⟨hy0, hy⟩, fun z hz0 hz => linearODE_unique hA hτ hz hy (hz0.trans hy0.symm)⟩

/-- External node EXT:picard-lindelof (form used by D51#radius-ode and the scalar lapse ODEs of
Def 6.1, P:data-omegaepsilon-on-uepsilon-1/2): **scalar linear ODE** `y' = α(t) y + β(t)` with
`α, β` continuous on `[t₀, t₁]` has a unique solution on `[t₀, t₁]` with `y τ = y₀`. -/
theorem linearODE_existsUnique_scalar {α β : ℝ → ℝ} {t₀ t₁ : ℝ}
    (hα : ContinuousOn α (Icc t₀ t₁)) (hβ : ContinuousOn β (Icc t₀ t₁))
    {τ : ℝ} (hτ : τ ∈ Icc t₀ t₁) (y₀ : ℝ) :
    ∃ y : ℝ → ℝ, (y τ = y₀ ∧
      ∀ t ∈ Icc t₀ t₁, HasDerivWithinAt y (α t * y t + β t) (Icc t₀ t₁) t) ∧
      ∀ z : ℝ → ℝ, z τ = y₀ →
        (∀ t ∈ Icc t₀ t₁, HasDerivWithinAt z (α t * z t + β t) (Icc t₀ t₁) t) →
        EqOn z y (Icc t₀ t₁) := by
  have hA : ContinuousOn (fun t => α t • ContinuousLinearMap.id ℝ ℝ) (Icc t₀ t₁) :=
    hα.smul continuousOn_const
  have := linearODE_existsUnique hA hβ hτ y₀
  simpa [smul_eq_mul] using this

end Ext
end CriticalCollapse
