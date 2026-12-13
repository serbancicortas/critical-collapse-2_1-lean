module

public import CriticalCollapse.Proofs.BnChainE.BulkNonlinearity

@[expose] public section

set_option autoImplicit false

namespace CriticalCollapse.BnChainE

open Set Filter Topology

/-- The source beta_k in: the near-
centre W error supremum plus the top-edge tangential-data error
supremum. The normed carriers can be the source finite l1 spaces. -/
noncomputable def bndBoundaryBeta {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
    (N T : ℕ → Set (ℝ × ℝ)) (near : ℕ → ℝ × ℝ → E) (top : ℕ → ℝ × ℝ → F)
    (n : ℕ) : ℝ := sSup ((fun p => ‖near n p‖) '' N n)+sSup ((fun p => ‖top n p‖) '' T n)

/-- Graph node BND-BULK, moving
suprema. Uniform errors on varying compact carriers converge to
zero in their actual supremum norm; compactness supplies boundedness.
No common carrier or quantitative modulus is assumed. -/
theorem bndBulk_moving_sup
    {E : Type*} [NormedAddCommGroup E] {S : ℕ → Set (ℝ × ℝ)}
    {f : ℕ → ℝ × ℝ → E}
    (hS : ∀ n, IsCompact (S n)) (hne : ∀ n, (S n).Nonempty)
    (hf : ∀ n, ContinuousOn (f n) (S n))
    (hl : ∀ η > 0, ∀ᶠ n in atTop, ∀ p ∈ S n, ‖f n p‖ < η) :
    (∀ n, 0 ≤ sSup ((fun p => ‖f n p‖) '' S n)) ∧
      (∀ n, ∀ p ∈ S n, ‖f n p‖ ≤ sSup ((fun p => ‖f n p‖) '' S n)) ∧
      Tendsto (fun n => sSup ((fun p => ‖f n p‖) '' S n)) atTop (𝓝 0) := by
  have hbounded (n : ℕ) : BddAbove ((fun p => ‖f n p‖) '' S n) := by
    obtain ⟨M,hM⟩ := (hS n).exists_bound_of_continuousOn (hf n)
    exact ⟨M,by rintro v ⟨p,hp,rfl⟩; exact hM p hp⟩
  have hb (n : ℕ) (p : ℝ × ℝ) (hp : p ∈ S n) :
      ‖f n p‖ ≤ sSup ((fun p => ‖f n p‖) '' S n) :=
    le_csSup (hbounded n) (mem_image_of_mem _ hp)
  have hn (n : ℕ) : 0 ≤ sSup ((fun p => ‖f n p‖) '' S n) := by
    obtain ⟨p,hp⟩ := hne n
    exact (norm_nonneg _).trans (hb n p hp)
  refine ⟨hn,hb,?_⟩
  rw [Metric.tendsto_nhds]
  intro η hη
  filter_upwards [hl (η/2) (by positivity)] with n hnp
  have hsup : sSup ((fun p => ‖f n p‖) '' S n) ≤ η/2 := by
    apply csSup_le ((hne n).image _)
    rintro v ⟨p,hp,rfl⟩
    exact (hnp p hp).le
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (hn n)]
  linarith

/-- Graph node BND-BULK, boundary
error assembly. The canonical source beta is nonnegative, dominates
both boundary errors and tends to zero. Consequently the exact
source bootstrap smallness condition holds for every sufficiently
large index. The inputs here are the full uniform norm consequences
on the near strip and top edge, not renamed predecessor fragments. -/
theorem bndBulk_boundary_beta
    {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
    {N T : ℕ → Set (ℝ × ℝ)} {near : ℕ → ℝ × ℝ → E} {top : ℕ → ℝ × ℝ → F}
    {A T₀ κ : ℝ} (hκ : 0 < κ)
    (hN : ∀ n, IsCompact (N n)) (hNne : ∀ n, (N n).Nonempty)
    (hT : ∀ n, IsCompact (T n)) (hTne : ∀ n, (T n).Nonempty)
    (hnc : ∀ n, ContinuousOn (near n) (N n)) (htc : ∀ n, ContinuousOn (top n) (T n))
    (hnear : ∀ η > 0, ∀ᶠ n in atTop, ∀ p ∈ N n, ‖near n p‖ < η)
    (htop : ∀ η > 0, ∀ᶠ n in atTop, ∀ p ∈ T n, ‖top n p‖ < η) :
    (∀ n, 0 ≤ bndBoundaryBeta N T near top n) ∧
      (∀ n, ∀ p ∈ N n, ‖near n p‖ ≤ bndBoundaryBeta N T near top n) ∧
      (∀ n, ∀ p ∈ T n, ‖top n p‖ ≤ bndBoundaryBeta N T near top n) ∧
      Tendsto (bndBoundaryBeta N T near top) atTop (𝓝 0) ∧
      ∀ᶠ n in atTop, 6*bndBoundaryBeta N T near top n*Real.exp (A*T₀) ≤ κ/2 := by
  obtain ⟨hn,hnb,hnl⟩ := bndBulk_moving_sup hN hNne hnc hnear
  obtain ⟨ht,htb,htl⟩ := bndBulk_moving_sup hT hTne htc htop
  have hl : Tendsto (bndBoundaryBeta N T near top) atTop (𝓝 0) := by
    change Tendsto (fun n => bndBoundaryBeta N T near top n) atTop (𝓝 0)
    simpa only [bndBoundaryBeta,add_zero] using hnl.add htl
  refine ⟨fun n => add_nonneg (hn n) (ht n),?_,?_,hl,?_⟩
  · intro n p hp
    exact (hnb n p hp).trans (le_add_of_nonneg_right (ht n))
  · intro n p hp
    exact (htb n p hp).trans (le_add_of_nonneg_left (hn n))
  · have hs : Tendsto (fun n => 6*bndBoundaryBeta N T near top n*Real.exp (A*T₀))
        atTop (𝓝 0) := by simpa using (hl.const_mul 6).mul_const (Real.exp (A*T₀))
    exact (hs.eventually (eventually_lt_nhds (by positivity : (0:ℝ) < κ/2))).mono (fun _ h => h.le)

end CriticalCollapse.BnChainE
