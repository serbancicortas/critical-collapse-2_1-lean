module

public import CriticalCollapse.Proofs.Rho260.Reflection
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Tactic.IntervalCases

@[expose] public section
namespace CriticalCollapse.Rho260
open Set YClass Rho254

/-- E_3 of: the single four-point reflection operator. -/
noncomputable def ext3 (ρ : ℝ) (f : ℝ → ℝ) : ℝ → ℝ := reflExt ρ ext3C f

/-- The differentiated reflection coefficients d_j^(m),. -/
noncomputable def ext3D (m : ℕ) (j : Fin 4) : ℝ := ext3C j * (-ext3Lam j)^m

/-- Graph node C3-CT-MAIN#rho-extension: the differentiated
coefficients sum to one at every order through three. -/
theorem ext3D_sum {m : ℕ} (hm : m ≤ 3) : ∑ j, ext3D m j = 1 := by
  obtain ⟨h0,h1,h2,h3⟩ := ext3_moments
  unfold ext3D
  interval_cases m <;> assumption

/-- Graph node C3-CT-MAIN#rho-extension: E_3 preserves
classical C^k on the closed interval for k≤3; its m-th within-domain derivative
is T_(d^(m)) applied to the m-th old within-domain derivative. -/
theorem ext3_Ck_and_jets {ρ : ℝ} {f : ℝ → ℝ} {k : ℕ}
    (hρ : 0 < ρ) (hk : k ≤ 3) (hf : ContDiffOn ℝ k f (Icc 0 ρ)) :
    ContDiffOn ℝ k (ext3 ρ f) (Icc 0 (2*ρ)) ∧
      ∀ m ≤ k, EqOn (iteratedDerivWithin m (ext3 ρ f) (Icc 0 (2*ρ)))
        (reflExt ρ (ext3D m) (iteratedDerivWithin m f (Icc 0 ρ))) (Icc 0 (2*ρ)) := by
  let Q := fun m => reflExt ρ (ext3D m) (iteratedDerivWithin m f (Icc 0 ρ))
  have hcont (m : ℕ) (hm : m ≤ k) : ContinuousOn (Q m) (Icc 0 (2*ρ)) :=
    reflExt_continuousOn hρ (ext3D_sum (hm.trans hk))
      (hf.continuousOn_iteratedDerivWithin (by exact_mod_cast hm) (uniqueDiffOn_Icc hρ))
  have hd (m : ℕ) (hm : m < k) (x : ℝ) (hx : x ∈ Icc 0 (2*ρ)) :
      HasDerivWithinAt (Q m) (Q (m+1) x) (Icc 0 (2*ρ)) x := by
    apply reflExt_hasDerivWithinAt hρ (ext3D_sum (by omega)) (ext3D_sum (by omega))
    · intro j
      simp only [ext3D,pow_succ]
      ring
    · intro t ht
      exact hasDerivWithinAt_iter hf hρ hm ht
    · exact hx
  have hQ0 : Q 0 = ext3 ρ f := by
    have he : ext3D 0 = ext3C := funext fun j => by simp [ext3D]
    simp only [Q,he,iteratedDerivWithin_zero,ext3]
  have hu := uniqueDiffOn_Icc (show (0:ℝ) < 2*ρ by positivity)
  have hreg (j : ℕ) : ∀ m, m+j ≤ k → ContDiffOn ℝ j (Q m) (Icc 0 (2*ρ)) := by
    induction j with
    | zero => intro m hm; simpa only [Nat.cast_zero,contDiffOn_zero] using hcont m (by omega)
    | succ j ih =>
      intro m hm
      rw [show ((j+1:ℕ) : WithTop ℕ∞) = (j:WithTop ℕ∞)+1 by norm_cast,
        contDiffOn_succ_iff_derivWithin hu]
      refine ⟨fun x hx => (hd m (by omega) x hx).differentiableWithinAt,?_,?_⟩
      · simp
      · exact (ih (m+1) (by omega)).congr (fun x hx => (hd m (by omega) x hx).derivWithin (hu x hx))
  refine ⟨by rw [← hQ0]; exact hreg k 0 (by omega),?_⟩
  intro m hm
  change EqOn (iteratedDerivWithin m (ext3 ρ f) (Icc 0 (2*ρ))) (Q m) (Icc 0 (2*ρ))
  induction m with
  | zero => intro x hx; simp only [iteratedDerivWithin_zero,hQ0]
  | succ m ih =>
    have hm' : m < k := by omega
    have he := ih (by omega)
    intro x hx
    rw [iteratedDerivWithin_succ,derivWithin_congr he (he hx)]
    exact (hd m hm' x hx).derivWithin (hu x hx)

/-- Graph node C3-CT-MAIN#rho-extension: E_3 is linear. -/
theorem ext3_linear (ρ a b : ℝ) (f g : ℝ → ℝ) :
    ext3 ρ (fun x => a*f x+b*g x) = fun x => a*ext3 ρ f x+b*ext3 ρ g x := by
  funext x
  unfold ext3 reflExt
  split_ifs
  · rfl
  · simp only [mul_add,Finset.sum_add_distrib,Finset.mul_sum]
    congr 1 <;> apply Finset.sum_congr rfl <;> intro j _ <;> ring

end CriticalCollapse.Rho260
