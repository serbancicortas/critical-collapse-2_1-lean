module

public import CriticalCollapse.Proofs.BnChainD.BulkLowerBounds

@[expose] public section
set_option autoImplicit false
namespace CriticalCollapse.BnChainD
open Set Filter Topology GtCt14

/-- Graph node BNC09-07: the shifted bulk
coordinates (u,t) -> (u,u+delta+t) have Lipschitz constant two. -/
theorem bnc0907_shifted_strip_dist (δ : ℝ) (p q : ℝ × ℝ) :
    dist (p.1,p.1+δ+p.2) (q.1,q.1+δ+q.2) ≤ 2*dist p q := by
  have h1 : |p.1-q.1| ≤ dist p q := by
    simpa only [Prod.dist_eq,Real.dist_eq] using
      (le_max_left (dist p.1 q.1) (dist p.2 q.2))
  have h2 : |p.2-q.2| ≤ dist p q := by
    simpa only [Prod.dist_eq,Real.dist_eq] using
      (le_max_right (dist p.1 q.1) (dist p.2 q.2))
  have he : p.1+δ+p.2-(q.1+δ+q.2)=(p.1-q.1)+(p.2-q.2) := by ring
  rw [Prod.dist_eq,Real.dist_eq,Real.dist_eq,max_le_iff,he]
  constructor
  · linarith [dist_nonneg (x := p) (y := q)]
  · exact (abs_add_le _ _).trans (by linarith)

/-- Graph node BNC09-07: simultaneous
equicontinuity of the two actual transported second-u fields on a
one-sided closed bulk strip. Both lower-vector size and Lipschitz
bounds are derived from the source second-order bounds and the
three available third rows, not supplied as independent premises.
The initial limits are the BNC09-06 input. Actual source-domain
restriction, covering and predecessor instantiation remain separate. -/
theorem bnc0907_bulk_from_source_rows {a b H δ ρ C M Λ : ℝ}
    {D : ℕ → Set (ℝ × ℝ)} {Ω r φ : ℕ → ℝ × ℝ → ℝ}
    (hρ : 0 < ρ) (hC : 0 ≤ C) (hM : 0 ≤ M)
    (hs : ∀ n, IsDoubleNullSolution 3 Λ (D n) (Ω n) (r n) (φ n))
    (hconv : ∀ n, Convex ℝ (D n)) (hcl : ∀ n, D n ⊆ closure (interior (D n)))
    (hmap : ∀ n, ∀ u ∈ Icc a b,
      MapsTo (fun t => (u,u+δ+t)) (Icc 0 H) (D n))
    (hrad : ∀ n, ∀ p ∈ D n, ρ ≤ r n p)
    (hΩ : ∀ n, JetDist 2 (D n) (Ω n) (fun _ => 0) C)
    (hr : ∀ n, JetDist 2 (D n) (r n) (fun _ => 0) C)
    (hφ : ∀ n, JetDist 2 (D n) (φ n) (fun _ => 0) C)
    (hthird : ∀ n, ∀ p ∈ D n,
      |partialU (D n) (partialU (D n) (partialU (D n) (r n))) p| ≤ C ∧
      |partialU (D n) (partialV (D n) (partialV (D n) (r n))) p| ≤ C ∧
      |partialU (D n) (partialV (D n) (partialV (D n) (φ n))) p| ≤ C)
    (hsecond : ∀ n, ∀ p ∈ Icc a b ×ˢ Icc 0 H,
      |partialU (D n) (partialU (D n) (φ n)) (p.1,p.1+δ+p.2)| ≤ M ∧
      |partialU (D n) (partialU (D n) (fun z => Real.log (Ω n z)))
        (p.1,p.1+δ+p.2)| ≤ M)
    {initialφ initialω : ℝ → ℝ}
    (lφ : TendstoUniformlyOn
      (fun n u => partialU (D n) (partialU (D n) (φ n)) (u,u+δ))
      initialφ atTop (Icc a b))
    (lω : TendstoUniformlyOn
      (fun n u => partialU (D n) (partialU (D n) (fun q => Real.log (Ω n q))) (u,u+δ))
      initialω atTop (Icc a b)) :
    (∀ ε > 0, ∃ η > 0, ∀ n, ∀ p ∈ Icc a b ×ˢ Icc 0 H,
      ∀ q ∈ Icc a b ×ˢ Icc 0 H, dist p q < η →
      |partialU (D n) (partialU (D n) (φ n)) (p.1,p.1+δ+p.2)-
        partialU (D n) (partialU (D n) (φ n)) (q.1,q.1+δ+q.2)| < ε) ∧
    (∀ ε > 0, ∃ η > 0, ∀ n, ∀ p ∈ Icc a b ×ˢ Icc 0 H,
      ∀ q ∈ Icc a b ×ˢ Icc 0 H, dist p q < η →
      |partialU (D n) (partialU (D n) (fun z => Real.log (Ω n z))) (p.1,p.1+δ+p.2)-
        partialU (D n) (partialU (D n) (fun z => Real.log (Ω n z))) (q.1,q.1+δ+q.2)| < ε) := by
  let B := 1+C+3*C^2/ρ+|Λ| * C^2
  have hj (n : ℕ) := bnc0907_actual_lower_first_jets hC hρ (hs n) (hcl n)
    (hrad n) (hΩ n) (hr n) (hφ n) (hthird n)
  have hB : 0 < B := (hj 0).1
  have hv (n : ℕ) := bnc0907_lower_vector_bounds (hconv n) hB.le
    (fun i => ((hj n).2 i).1) (fun i => ((hj n).2 i).2)
  apply bnc0907_actual_bulk_from_initial_limits hρ hB.le
    (show 0 ≤ 4*B by positivity) hM hs hcl hmap
  · intro n p hp
    have hm := hmap n p.1 hp.1 hp.2
    exact ⟨(hv n).1 _ hm,hrad n _ hm⟩
  · intro n p hp q hq
    have hh := (hv n).2 _ (hmap n p.1 hp.1 hp.2) _ (hmap n q.1 hq.1 hq.2)
    calc
      _ ≤ 2*B*dist (p.1,p.1+δ+p.2) (q.1,q.1+δ+q.2) := hh
      _ ≤ 2*B*(2*dist p q) := mul_le_mul_of_nonneg_left
        (bnc0907_shifted_strip_dist δ p q) (by positivity)
      _ = (4*B)*dist p q := by ring
  · exact hsecond
  · exact lφ
  · exact lω

end CriticalCollapse.BnChainD
