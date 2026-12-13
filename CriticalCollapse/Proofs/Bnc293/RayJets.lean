module

public import CriticalCollapse.Proofs.Bnc293.OutgoingJets

@[expose] public section

namespace CriticalCollapse.Bnc293

open Set Finset LocexLean LocexJet2

/-- Graph node BN-06: iterating within-domain
one-dimensional differentiation adds the derivative orders. -/
theorem bn06_iteratedDerivWithin_add (I : Set ℝ) (f : ℝ → ℝ) (m n : ℕ) :
    iteratedDerivWithin m (iteratedDerivWithin n f I) I =
      iteratedDerivWithin (m+n) f I := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [iteratedDerivWithin_succ, ih, show m+1+n=m+n+1 by omega,
      iteratedDerivWithin_succ]

/-- Graph node BN-06: the jets of a
product are the source binomial convolution, for within-domain C^n functions. -/
theorem bn06_product_jets {I : Set ℝ} (hI : UniqueDiffOn ℝ I)
    {f g : ℝ → ℝ} {n : ℕ} (hf : ContDiffOn ℝ n f I) (hg : ContDiffOn ℝ n g I)
    {t : ℝ} (ht : t ∈ I) :
    iteratedDerivWithin n (fun s => f s * g s) I t =
      jetProduct (fun k => iteratedDerivWithin k f I t)
        (fun k => iteratedDerivWithin k g I t) n := by
  rw [show (fun s => f s * g s) = g * f by funext s; exact mul_comm _ _]
  rw [iteratedDerivWithin_mul ht hI (hg t ht) (hf t ht)]
  unfold jetProduct
  apply Finset.sum_congr rfl
  intro k hk
  ring

/-- Graph node BN-06: differentiating
Raychaudhuri gives an exact algebraic recursion for the outgoing log-lapse
jets, without dividing by the radius at the vertex. -/
theorem bn06_ray_jet_recursion {I : Set ℝ} (hI : UniqueDiffOn ℝ I)
    {ω r φ : ℝ → ℝ} (n : ℕ)
    (hω : ContDiffOn ℝ (n+1 : ℕ) ω I) (hr : ContDiffOn ℝ (n+2 : ℕ) r I)
    (hφ : ContDiffOn ℝ (n+1 : ℕ) φ I)
    (hRay : ∀ t ∈ I, derivWithin ω I t * derivWithin r I t =
      iteratedDerivWithin 2 r I t + r t * (derivWithin φ I t * derivWithin φ I t))
    {t : ℝ} (ht : t ∈ I) :
    jetProduct (fun k => iteratedDerivWithin (k+1) ω I t)
      (fun k => iteratedDerivWithin (k+1) r I t) n =
      iteratedDerivWithin (n+2) r I t +
      jetProduct (fun k => iteratedDerivWithin k r I t)
        (jetProduct (fun k => iteratedDerivWithin (k+1) φ I t)
          (fun k => iteratedDerivWithin (k+1) φ I t)) n := by
  have cω : ContDiffOn ℝ n (derivWithin ω I) I := hω.derivWithin hI (by norm_num)
  have cr : ContDiffOn ℝ n (derivWithin r I) I := hr.derivWithin hI
    (by exact_mod_cast (show n+1 ≤ n+2 by omega))
  have cp : ContDiffOn ℝ n (derivWithin φ I) I := hφ.derivWithin hI (by norm_num)
  have cr0 : ContDiffOn ℝ n r I := hr.of_le (by exact_mod_cast (by omega : n ≤ n+2))
  have cr2 : ContDiffOn ℝ n (iteratedDerivWithin 2 r I) I := by
    rw [iteratedDerivWithin_succ, iteratedDerivWithin_one]
    exact (hr.derivWithin hI (m := (n+1 : ℕ))
      (by exact_mod_cast (show n+1+1 ≤ n+2 by omega))).derivWithin hI (by simp)
  have he := iteratedDerivWithin_congr hRay (n := n) ht
  rw [bn06_product_jets hI cω cr ht,
    iteratedDerivWithin_fun_add ht hI (cr2 t ht) ((cr0.mul (cp.mul cp)) t ht),
    bn06_product_jets hI cr0 (cp.mul cp) ht,
    bn06_iteratedDerivWithin_add] at he
  simp only [← iteratedDerivWithin_succ'] at he
  rw [he]
  congr 1
  unfold jetProduct
  apply Finset.sum_congr rfl
  intro k hk
  dsimp only
  congr 1
  rw [bn06_product_jets hI (cp.of_le (by exact_mod_cast (show k ≤ n by have := mem_range.mp hk; omega)))
    (cp.of_le (by exact_mod_cast (show k ≤ n by have := mem_range.mp hk; omega))) ht]
  simp only [← iteratedDerivWithin_succ', jetProduct]

end CriticalCollapse.Bnc293
