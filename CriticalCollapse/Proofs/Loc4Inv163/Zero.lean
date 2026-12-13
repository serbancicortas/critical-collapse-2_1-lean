module

public import CriticalCollapse.Proofs.Loc4Inv163.StartBall

@[expose] public section
namespace CriticalCollapse.Loc4Inv163
open Set Abel Loc4 Loc4b GtCt14 Loc4Tame157 Loc4D3 Flat _root_.CriticalCollapse.Inv

/-- Graph node LOC4-INV: a constant has vanishing exact-order seminorm at every
positive order. -/
theorem orderNorm_const_zero {D : Set (ℝ × ℝ)} (c : ℝ) {n : ℕ} (hn : 1 ≤ n) :
    fieldOrderNorm n D (fun _ => c) = 0 := by
  apply le_antisymm _ (fieldOrderNorm_nonneg _ _ _)
  apply Loc4D2.fieldOrderNorm_le_of_pointwise n D (fun _ => c) 0 le_rfl
  intro d p hp
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  simp only [fieldPartial, iteratedFDerivWithin_succ_const, Pi.zero_apply, zero_apply, abs_zero,
    le_refl]

/-- Graph node LOC4-INV: the polynomial `x + |Λ| x³/3` has vanishing
iterated derivatives from order four. -/
theorem iteratedDeriv_radius_zero (Λ : ℝ) (m : ℕ) (x : ℝ) :
    iteratedDeriv (m + 4) (fun x : ℝ => x + |Λ| * x ^ 3 / 3) x = 0 := by
  have h0 : ∀ x : ℝ, HasDerivAt (fun x : ℝ => x + |Λ| * x ^ 3 / 3) (1 + |Λ| * x ^ 2) x := by
    intro x
    exact ((hasDerivAt_id' x).add (((hasDerivAt_pow 3 x).const_mul |Λ|).div_const 3)).congr_deriv
      (by push_cast; ring)
  have h1 : ∀ x : ℝ, HasDerivAt (fun x : ℝ => 1 + |Λ| * x ^ 2) (2 * |Λ| * x) x := by
    intro x
    exact (((hasDerivAt_pow 2 x).const_mul |Λ|).const_add 1).congr_deriv (by push_cast; ring)
  have h2 : ∀ x : ℝ, HasDerivAt (fun x : ℝ => 2 * |Λ| * x) (2 * |Λ|) x := by
    intro x
    simpa using (hasDerivAt_id x).const_mul (2 * |Λ|)
  have h3 : ∀ x : ℝ, HasDerivAt (fun _ : ℝ => 2 * |Λ|) 0 x := fun x => hasDerivAt_const x _
  have e1 : deriv (fun x : ℝ => x + |Λ| * x ^ 3 / 3) = fun x => 1 + |Λ| * x ^ 2 :=
    funext fun x => (h0 x).deriv
  have e2 : deriv (fun x : ℝ => 1 + |Λ| * x ^ 2) = fun x => 2 * |Λ| * x :=
    funext fun x => (h1 x).deriv
  have e3 : deriv (fun x : ℝ => 2 * |Λ| * x) = fun _ => 2 * |Λ| :=
    funext fun x => (h2 x).deriv
  have e4 : deriv (fun _ : ℝ => 2 * |Λ|) = fun _ => 0 := funext fun x => (h3 x).deriv
  rw [show m + 4 = m + 3 + 1 by ring, iteratedDeriv_succ', e1, show m + 3 = m + 2 + 1 by ring,
    iteratedDeriv_succ', e2, show m + 2 = m + 1 + 1 by ring, iteratedDeriv_succ', e3,
    iteratedDeriv_succ', e4]
  simp

/-- Graph node LOC4-INV ("|r⁽⁰⁾|_{j+1} = 0"): the starting radius
`ρ + |Λ|ρ³/3` has vanishing seminorm of every order at least four on `Δ_J`. -/
theorem orderNorm_radius_zero {t₀ δ : ℝ} (hδ : 0 < δ) (Λ : ℝ) {n : ℕ} (hn : 4 ≤ n) :
    fieldOrderNorm n (deltaJ t₀ δ) (fun p : ℝ × ℝ => p.1 + |Λ| * p.1 ^ 3 / 3) = 0 := by
  apply le_antisymm _ (fieldOrderNorm_nonneg _ _ _)
  apply Loc4D2.fieldOrderNorm_le_of_pointwise n _ _ 0 le_rfl
  intro d p hp
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 4 := ⟨n - 4, by omega⟩
  have hs : ContDiff ℝ (m + 4 : ℕ) (fun x : ℝ => x + |Λ| * x ^ 3 / 3) := by fun_prop
  have hf : ContDiff ℝ (m + 4 : ℕ) (fun p : ℝ × ℝ => p.1 + |Λ| * p.1 ^ 3 / 3) := by fun_prop
  have hu := uniqueDiffOn_deltaJ t₀ hδ
  unfold fieldPartial
  rw [iteratedFDerivWithin_eq_iteratedFDeriv hu hf.contDiffAt hp]
  have hc := ContinuousLinearMap.iteratedFDeriv_comp_right (ContinuousLinearMap.fst ℝ ℝ ℝ) hs p
    (i := m + 4) le_rfl
  have hz : iteratedFDeriv ℝ (m + 4) (fun x : ℝ => x + |Λ| * x ^ 3 / 3) p.1 = 0 := by
    apply norm_eq_zero.mp
    rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, iteratedDeriv_radius_zero]
    simp
  have hf' : (fun p : ℝ × ℝ => p.1 + |Λ| * p.1 ^ 3 / 3) =
      (fun x : ℝ => x + |Λ| * x ^ 3 / 3) ∘ (ContinuousLinearMap.fst ℝ ℝ ℝ) := rfl
  rw [hf', hc, show (ContinuousLinearMap.fst ℝ ℝ ℝ) p = p.1 from rfl, hz]
  simp

end CriticalCollapse.Loc4Inv163
