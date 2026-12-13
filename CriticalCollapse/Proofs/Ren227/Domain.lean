module

public import CriticalCollapse.Proofs.Ren227.Taylor
public import CriticalCollapse.Proofs.Data223.Main

@[expose] public section
namespace CriticalCollapse.Ren227
open Set

/-- Graph node P:main-proposition-auxiliary-exterior-region#renormalized-field-definition
(L1966, L1984, L2000–2003): the auxiliary domain contains a nondegenerate
closed strip along the full ingoing data edge. This follows from relative
openness and compactness, rather than assuming exterior continuation. -/
theorem exists_bottomStrip {a b T : ℝ} (hT : 0 < T) {D : Set (ℝ × ℝ)}
    (hrel : ∃ O, IsOpen O ∧ D = O ∩ (Icc a b ×ˢ Icc 0 T))
    (hbottom : ∀ u ∈ Icc a b, (u,0) ∈ D) :
    ∃ t : ℝ, 0 < t ∧ t ≤ T ∧ Icc a b ×ˢ Icc 0 t ⊆ D := by
  obtain ⟨O, hO, hDO⟩ := hrel
  let E : Set (ℝ × ℝ) := Icc a b ×ˢ {0}
  have hE : IsCompact E := isCompact_Icc.prod isCompact_singleton
  have hEO : E ⊆ O := by
    intro p hp
    have h0 : p.2 = 0 := hp.2
    have hd := hbottom p.1 hp.1
    rw [← h0, hDO] at hd
    exact hd.1
  obtain ⟨δ, hδ, hthick⟩ := hE.exists_cthickening_subset_open hO hEO
  refine ⟨min T δ, lt_min hT hδ, min_le_left _ _, ?_⟩
  intro p hp
  rw [hDO]
  refine ⟨hthick (Metric.mem_cthickening_of_dist_le p (p.1,0) δ E
    ⟨hp.1, rfl⟩ ?_), hp.1, hp.2.1, hp.2.2.trans (min_le_left _ _)⟩
  have hd : p.2 ≤ δ := hp.2.2.trans (min_le_right _ _)
  simpa only [Prod.dist_eq, dist_self, Real.dist_eq, sub_zero,
    abs_of_nonneg hp.2.1, max_eq_right hp.2.1] using hd

/-- Graph node P:main-proposition-auxiliary-exterior-region#renormalized-field-definition
(L1954–1956, L1996–1998): the landed outgoing Taylor datum has exactly
the coefficients of the frozen background partials used in psi. -/
theorem taylorPoly_backgroundJet_eq {k : ℕ} {uIn ε S : ℝ}
    (hab : uIn < -ε) (hS : 0 < S) {f : ℝ × ℝ → ℝ}
    (hB : UniqueDiffOn ℝ (Icc uIn (-ε) ×ˢ Icc (-S) 0))
    (hf : ContDiffOn ℝ k f (Icc uIn (-ε) ×ˢ Icc (-S) 0)) (V : ℝ) :
    Ode.taylorPoly k (Data223.backgroundJet S ε f) V =
      Ode.taylorPoly k (fun j =>
        ((partialV (Icc uIn (-ε) ×ˢ Icc (-S) 0))^[j] f) (-ε,0)) V := by
  unfold Ode.taylorPoly
  apply Finset.sum_congr rfl
  intro j hj
  rw [Data223.backgroundJet_eq_partialV hab hS hB hf
    (by simpa only [Finset.mem_range, Nat.lt_succ_iff] using hj)]

end CriticalCollapse.Ren227
