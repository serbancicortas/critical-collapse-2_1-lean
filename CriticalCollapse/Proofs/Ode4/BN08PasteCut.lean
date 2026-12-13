module

public import CriticalCollapse.Proofs.Calc.Paste
public import CriticalCollapse.Proofs.Ode3.BN08Pasting

@[expose] public section

namespace CriticalCollapse.Ode4

open Set Filter Topology Calc

/-- Graph node BN-08 (BRANCH-NEGATIVE L282): the landed B0-PASTE induction
with an arbitrary cut x0. This removes the recentering restriction of the existing
zero-interface statement while retaining its within-domain derivative conventions. -/
theorem bn08_paste_cut {I : Set ℝ} (hI : I.OrdConnected) (hInt : I.Nontrivial) {a b x0 : ℝ}
    (ha : a < x0) (hb : x0 < b) (k : ℕ) :
    ∀ {f : ℝ × ℝ → ℝ}, ContDiffOn ℝ k f (I ×ˢ Ioc a x0) → ContDiffOn ℝ k f (I ×ˢ Ico x0 b) →
      (∀ j ≤ k, ∀ u ∈ I, (partialV (I ×ˢ Ioc a x0))^[j] f (u, x0) =
        (partialV (I ×ˢ Ico x0 b))^[j] f (u, x0)) →
      ContDiffOn ℝ k f (I ×ˢ Ioo a b) := by
  set s := I ×ˢ Ioc a x0 with hs_def
  set t := I ×ˢ Ico x0 b with ht_def
  set U := I ×ˢ Ioo a b with hU_def
  have hIint := interior_nonempty_of_ordConnected hI hInt
  have hsconv : Convex ℝ s := hI.convex.prod (convex_Ioc a x0)
  have htconv : Convex ℝ t := hI.convex.prod (convex_Ico x0 b)
  have hUconv : Convex ℝ U := hI.convex.prod (convex_Ioo a b)
  have hsint : (interior s).Nonempty := by
    rw [hs_def, interior_prod_eq]
    exact hIint.prod (by rw [interior_Ioc]; exact nonempty_Ioo.2 ha)
  have htint : (interior t).Nonempty := by
    rw [ht_def, interior_prod_eq]
    exact hIint.prod (by rw [interior_Ico]; exact nonempty_Ioo.2 hb)
  have hUint : (interior U).Nonempty := by
    rw [hU_def, interior_prod_eq]
    exact hIint.prod (by rw [interior_Ioo]; exact nonempty_Ioo.2 (ha.trans hb))
  have hsU : UniqueDiffOn ℝ s := uniqueDiffOn_convex hsconv hsint
  have htU : UniqueDiffOn ℝ t := uniqueDiffOn_convex htconv htint
  have hUU : UniqueDiffOn ℝ U := uniqueDiffOn_convex hUconv hUint
  have hscl : s ⊆ closure (interior s) := by
    rw [hsconv.closure_interior_eq_closure_of_nonempty_interior hsint]; exact subset_closure
  have htcl : t ⊆ closure (interior t) := by
    rw [htconv.closure_interior_eq_closure_of_nonempty_interior htint]; exact subset_closure
  have hUst : U = s ∪ t := by
    ext ⟨x, y⟩
    simp only [hU_def, hs_def, ht_def, mem_union, mem_prod, mem_Ioo, mem_Ioc, mem_Ico]
    constructor
    · rintro ⟨hx, h1, h2⟩
      by_cases hy : y ≤ x0
      · exact Or.inl ⟨hx, h1, hy⟩
      · exact Or.inr ⟨hx, by linarith, h2⟩
    · rintro (⟨hx, h1, h2⟩ | ⟨hx, h1, h2⟩)
      · exact ⟨hx, h1, by linarith⟩
      · exact ⟨hx, by linarith, h2⟩
  have hclt : closure t ⊆ {p | x0 ≤ p.2} :=
    closure_minimal (fun p hp => hp.2.1) (isClosed_le continuous_const continuous_snd)
  have hcls : closure s ⊆ {p | p.2 ≤ x0} :=
    closure_minimal (fun p hp => hp.2.2) (isClosed_le continuous_snd continuous_const)
  have hs_not : ∀ x ∈ s, x ∉ t → x ∉ closure t := by
    intro x hx hxt hcl
    exact hxt ⟨hx.1, hclt hcl, by linarith [hx.2.2]⟩
  have ht_not : ∀ x ∈ t, x ∉ s → x ∉ closure s := by
    intro x hx hxs hcl
    exact hxs ⟨hx.1, by linarith [hx.2.1], hcls hcl⟩
  induction k with
  | zero =>
    intro f hfs hft _
    simp only [CharP.cast_eq_zero, contDiffOn_zero] at hfs hft ⊢
    intro x hxU
    rw [hUst] at hxU ⊢
    rcases hxU with hxs | hxt
    · refine (hfs x hxs).union ?_
      by_cases hxt : x ∈ t
      · exact hft x hxt
      · exact continuousWithinAt_of_notMem_closure (hs_not x hxs hxt)
    · refine ContinuousWithinAt.union ?_ (hft x hxt)
      by_cases hxs : x ∈ s
      · exact hfs x hxs
      · exact continuousWithinAt_of_notMem_closure (ht_not x hxt hxs)
  | succ k ih =>
    intro f hfs hft htr
    have hfs1 : ContDiffOn ℝ ((k : WithTop ℕ∞) + 1) f s := by exact_mod_cast hfs
    have hft1 : ContDiffOn ℝ ((k : WithTop ℕ∞) + 1) f t := by exact_mod_cast hft
    have hDs : DifferentiableOn ℝ f s := ((contDiffOn_succ_iff_fderivWithin hsU).1 hfs1).1
    have hDt : DifferentiableOn ℝ f t := ((contDiffOn_succ_iff_fderivWithin htU).1 hft1).1
    -- the two one-sided derivatives agree on the edge `V = x0`
    have hedgeD : ∀ x ∈ s, x ∈ t → fderivWithin ℝ f s x = fderivWithin ℝ f t x := by
      rintro ⟨u, V⟩ hxs hxt
      have hV : V = x0 := le_antisymm hxs.2.2 hxt.2.1
      subst V
      apply clm_prod_ext
      · change partialU s f (u, x0) = partialU t f (u, x0)
        exact partialU_edge_eq hI hInt hxs.1 ⟨ha, le_rfl⟩ ⟨le_rfl, hb⟩ (hDs _ hxs) (hDt _ hxt)
          (fun _ _ => rfl)
      · change partialV s f (u, x0) = partialV t f (u, x0)
        simpa using htr 1 (by omega) u hxs.1
    have hdiffS : ∀ x ∈ s, HasFDerivWithinAt f (fderivWithin ℝ f s x) U x := by
      intro x hxs
      rw [hUst]
      refine (hDs x hxs).hasFDerivWithinAt.union ?_
      by_cases hxt : x ∈ t
      · rw [hedgeD x hxs hxt]; exact (hDt x hxt).hasFDerivWithinAt
      · exact HasFDerivWithinAt.of_notMem_closure (hs_not x hxs hxt)
    have hdiffT : ∀ x ∈ t, HasFDerivWithinAt f (fderivWithin ℝ f t x) U x := by
      intro x hxt
      rw [hUst]
      refine HasFDerivWithinAt.union ?_ (hDt x hxt).hasFDerivWithinAt
      by_cases hxs : x ∈ s
      · rw [← hedgeD x hxs hxt]; exact (hDs x hxs).hasFDerivWithinAt
      · exact HasFDerivWithinAt.of_notMem_closure (ht_not x hxt hxs)
    have hsU' : s ⊆ U := hUst ▸ subset_union_left
    have htU' : t ⊆ U := hUst ▸ subset_union_right
    have hDU : DifferentiableOn ℝ f U := by
      intro x hx
      rw [hUst] at hx
      rcases hx with h | h
      · exact (hdiffS x h).differentiableWithinAt
      · exact (hdiffT x h).differentiableWithinAt
    have hfdS : EqOn (fderivWithin ℝ f U) (fderivWithin ℝ f s) s :=
      fun x hx => (hdiffS x hx).fderivWithin (hUU x (hsU' hx))
    have hfdT : EqOn (fderivWithin ℝ f U) (fderivWithin ℝ f t) t :=
      fun x hx => (hdiffT x hx).fderivWithin (hUU x (htU' hx))
    have hUs : EqOn (partialU U f) (partialU s f) s := fun x hx => by
      unfold partialU; rw [hfdS hx]
    have hUt : EqOn (partialU U f) (partialU t f) t := fun x hx => by
      unfold partialU; rw [hfdT hx]
    have hVs : EqOn (partialV U f) (partialV s f) s := fun x hx => by
      unfold partialV; rw [hfdS hx]
    have hVt : EqOn (partialV U f) (partialV t f) t := fun x hx => by
      unfold partialV; rw [hfdT hx]
    have h0s : ∀ u ∈ I, ((u, x0) : ℝ × ℝ) ∈ s := fun u hu => ⟨hu, ha, le_rfl⟩
    have h0t : ∀ u ∈ I, ((u, x0) : ℝ × ℝ) ∈ t := fun u hu => ⟨hu, le_rfl, hb⟩
    -- induction hypothesis for `∂_u f`
    have hgU : ContDiffOn ℝ k (partialU U f) U := by
      apply ih
      · exact (contDiffOn_partialU hsU hfs).congr hUs
      · exact (contDiffOn_partialU htU hft).congr hUt
      · intro j hj u hu
        rw [iterate_partialV_congr j hUs (h0s u hu), iterate_partialV_congr j hUt (h0t u hu),
          iterate_partialV_partialU_comm hsU hscl j (hfs.of_le (by norm_cast; omega)) (h0s u hu),
          iterate_partialV_partialU_comm htU htcl j (hft.of_le (by norm_cast; omega)) (h0t u hu)]
        have hds : DifferentiableOn ℝ ((partialV s)^[j] f) s :=
          (contDiffOn_iterate_partialV hsU j 1
            (hfs.of_le (by norm_cast; omega))).differentiableOn one_ne_zero
        have hdt : DifferentiableOn ℝ ((partialV t)^[j] f) t :=
          (contDiffOn_iterate_partialV htU j 1
            (hft.of_le (by norm_cast; omega))).differentiableOn one_ne_zero
        exact partialU_edge_eq hI hInt hu ⟨ha, le_rfl⟩ ⟨le_rfl, hb⟩ (hds _ (h0s u hu))
          (hdt _ (h0t u hu)) (fun u' hu' => htr j (by omega) u' hu')
    -- induction hypothesis for `∂_V f`
    have hgV : ContDiffOn ℝ k (partialV U f) U := by
      apply ih
      · exact (contDiffOn_partialV hsU hfs).congr hVs
      · exact (contDiffOn_partialV htU hft).congr hVt
      · intro j hj u hu
        rw [iterate_partialV_congr j hVs (h0s u hu), iterate_partialV_congr j hVt (h0t u hu),
          ← Function.iterate_succ_apply (partialV s), ← Function.iterate_succ_apply (partialV t)]
        exact htr (j + 1) (by omega) u hu
    have hgoal : ContDiffOn ℝ ((k : WithTop ℕ∞) + 1) f U := by
      refine (contDiffOn_succ_iff_fderivWithin hUU).2 ⟨hDU, by simp, ?_⟩
      have heq : EqOn (fderivWithin ℝ f U) (fun x => partialU U f x •
          ContinuousLinearMap.fst ℝ ℝ ℝ + partialV U f x • ContinuousLinearMap.snd ℝ ℝ ℝ) U :=
        fun x _ => fderivWithin_eq_partials U f x
      exact ((hgU.smul contDiffOn_const).add (hgV.smul contDiffOn_const)).congr heq
    exact_mod_cast hgoal


/-- Graph node BN-08 (BRANCH-NEGATIVE L282): piecewise fields with matching
normal traces through order k are Ck across an arbitrary null-coordinate cut. -/
theorem bn08_piecewise_paste_cut {I : Set ℝ} (hI : I.OrdConnected) (hIn : I.Nontrivial)
    {a b x0 : ℝ} (ha : a < x0) (hb : x0 < b) (k : ℕ) {left right : ℝ × ℝ → ℝ}
    (hleft : ContDiffOn ℝ k left (I ×ˢ Ioc a x0))
    (hright : ContDiffOn ℝ k right (I ×ˢ Ico x0 b))
    (htr : ∀ j ≤ k, ∀ y ∈ I, (partialV (I ×ˢ Ioc a x0))^[j] left (y, x0) =
      (partialV (I ×ˢ Ico x0 b))^[j] right (y, x0)) :
    ContDiffOn ℝ k (Ode3.bn08Glue x0 left right) (I ×ˢ Ioo a b) := by
  have hmatch : ∀ y ∈ I, left (y, x0) = right (y, x0) := fun y hy => htr 0 (Nat.zero_le _) y hy
  have hEqL : EqOn (Ode3.bn08Glue x0 left right) left (I ×ˢ Ioc a x0) := by
    rintro ⟨y, x⟩ hp
    simp [Ode3.bn08Glue, hp.2.2]
  have hEqR : EqOn (Ode3.bn08Glue x0 left right) right (I ×ˢ Ico x0 b) := by
    rintro ⟨y, x⟩ hp
    by_cases hx : x = x0
    · subst x
      simp [Ode3.bn08Glue, hmatch y hp.1]
    · have hxpos : x0 < x := lt_of_le_of_ne hp.2.1 (Ne.symm hx)
      simp [Ode3.bn08Glue, not_le.mpr hxpos]
  apply bn08_paste_cut hI hIn ha hb k (hleft.congr hEqL) (hright.congr hEqR)
  intro j hj y hy
  rw [Calc.iterate_partialV_congr j hEqL ⟨hy, ha, le_rfl⟩,
    Calc.iterate_partialV_congr j hEqR ⟨hy, le_rfl, hb⟩]
  exact htr j hj y hy

end CriticalCollapse.Ode4
