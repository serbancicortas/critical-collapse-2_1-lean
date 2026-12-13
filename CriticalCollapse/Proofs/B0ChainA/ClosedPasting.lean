module

public import CriticalCollapse.Proofs.Calc.Paste

@[expose] public section

set_option autoImplicit false

namespace CriticalCollapse.B0ChainA

open Set Filter Topology Calc

/-- Graph node B0-SOL, finite-order pasting
including the closed outer V edges. Pure transverse jet matching suffices;
the mixed traces are obtained by tangential differentiation. The u interval
may include its initial endpoint. This is the closed-edge version of the
landed B0-PASTE induction. -/
theorem paste_closed_aux {I : Set ℝ} (hI : I.OrdConnected) (hInt : I.Nontrivial) {a b : ℝ}
    (ha : a < 0) (hb : 0 < b) (k : ℕ) :
    ∀ {f : ℝ × ℝ → ℝ}, ContDiffOn ℝ k f (I ×ˢ Icc a 0) → ContDiffOn ℝ k f (I ×ˢ Icc 0 b) →
      (∀ j ≤ k, ∀ u ∈ I, (partialV (I ×ˢ Icc a 0))^[j] f (u, 0) =
        (partialV (I ×ˢ Icc 0 b))^[j] f (u, 0)) →
      ContDiffOn ℝ k f (I ×ˢ Icc a b) := by
  set s := I ×ˢ Icc a 0 with hs_def
  set t := I ×ˢ Icc 0 b with ht_def
  set U := I ×ˢ Icc a b with hU_def
  have hIint := interior_nonempty_of_ordConnected hI hInt
  have hsconv : Convex ℝ s := hI.convex.prod (convex_Icc a 0)
  have htconv : Convex ℝ t := hI.convex.prod (convex_Icc 0 b)
  have hUconv : Convex ℝ U := hI.convex.prod (convex_Icc a b)
  have hsint : (interior s).Nonempty := by
    rw [hs_def, interior_prod_eq]
    exact hIint.prod (by rw [interior_Icc]; exact nonempty_Ioo.2 ha)
  have htint : (interior t).Nonempty := by
    rw [ht_def, interior_prod_eq]
    exact hIint.prod (by rw [interior_Icc]; exact nonempty_Ioo.2 hb)
  have hUint : (interior U).Nonempty := by
    rw [hU_def, interior_prod_eq]
    exact hIint.prod (by rw [interior_Icc]; exact nonempty_Ioo.2 (ha.trans hb))
  have hsU : UniqueDiffOn ℝ s := uniqueDiffOn_convex hsconv hsint
  have htU : UniqueDiffOn ℝ t := uniqueDiffOn_convex htconv htint
  have hUU : UniqueDiffOn ℝ U := uniqueDiffOn_convex hUconv hUint
  have hscl : s ⊆ closure (interior s) := by
    rw [hsconv.closure_interior_eq_closure_of_nonempty_interior hsint]; exact subset_closure
  have htcl : t ⊆ closure (interior t) := by
    rw [htconv.closure_interior_eq_closure_of_nonempty_interior htint]; exact subset_closure
  have hUst : U = s ∪ t := by
    ext ⟨x, y⟩
    simp only [hU_def, hs_def, ht_def, mem_union, mem_prod, mem_Icc]
    constructor
    · rintro ⟨hx, h1, h2⟩
      by_cases hy : y ≤ 0
      · exact Or.inl ⟨hx, h1, hy⟩
      · exact Or.inr ⟨hx, by linarith, h2⟩
    · rintro (⟨hx, h1, h2⟩ | ⟨hx, h1, h2⟩)
      · exact ⟨hx, h1, by linarith⟩
      · exact ⟨hx, by linarith, h2⟩
  have hclt : closure t ⊆ {p | 0 ≤ p.2} :=
    closure_minimal (fun p hp => hp.2.1) (isClosed_le continuous_const continuous_snd)
  have hcls : closure s ⊆ {p | p.2 ≤ 0} :=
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
    -- the two one-sided derivatives agree on the edge `V = 0`
    have hedgeD : ∀ x ∈ s, x ∈ t → fderivWithin ℝ f s x = fderivWithin ℝ f t x := by
      rintro ⟨u, V⟩ hxs hxt
      have hV : V = 0 := le_antisymm hxs.2.2 hxt.2.1
      subst hV
      apply clm_prod_ext
      · change partialU s f (u, 0) = partialU t f (u, 0)
        exact partialU_edge_eq hI hInt hxs.1 ⟨ha.le, le_rfl⟩ ⟨le_rfl, hb.le⟩ (hDs _ hxs) (hDt _ hxt)
          (fun _ _ => rfl)
      · change partialV s f (u, 0) = partialV t f (u, 0)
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
    have h0s : ∀ u ∈ I, ((u, 0) : ℝ × ℝ) ∈ s := fun u hu => ⟨hu, ha.le, le_rfl⟩
    have h0t : ∀ u ∈ I, ((u, 0) : ℝ × ℝ) ∈ t := fun u hu => ⟨hu, le_rfl, hb.le⟩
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
        exact partialU_edge_eq hI hInt hu ⟨ha.le, le_rfl⟩ ⟨le_rfl, hb.le⟩ (hds _ (h0s u hu))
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

/-- Graph node B0-SOL: actual piecewise
pasting of two Ck fields on closed one-sided rectangles, retaining equality
with each source and regularity on every outer edge. No mixed-jet matching
hypothesis is added to the source pure-V matching condition. -/
theorem paste_closed_fields {I : Set ℝ} (hI : I.OrdConnected)
    (hInt : I.Nontrivial) {a b : ℝ} (ha : a < 0) (hb : 0 < b) (k : ℕ)
    {fminus fplus : ℝ × ℝ → ℝ}
    (hm : ContDiffOn ℝ k fminus (I ×ˢ Icc a 0))
    (hp : ContDiffOn ℝ k fplus (I ×ˢ Icc 0 b))
    (hjets : ∀ j ≤ k, ∀ u ∈ I,
      (partialV (I ×ˢ Icc a 0))^[j] fminus (u,0) =
        (partialV (I ×ˢ Icc 0 b))^[j] fplus (u,0)) :
    ∃ f : ℝ × ℝ → ℝ,
      EqOn f fminus (I ×ˢ Icc a 0) ∧ EqOn f fplus (I ×ˢ Icc 0 b) ∧
      ContDiffOn ℝ k f (I ×ˢ Icc a b) := by
  classical
  let f := (I ×ˢ Icc a 0).piecewise fminus fplus
  have he1 : EqOn f fminus (I ×ˢ Icc a 0) :=
    fun _ h => piecewise_eq_of_mem _ _ _ h
  have he2 : EqOn f fplus (I ×ˢ Icc 0 b) := by
    intro p hp
    by_cases hm : p ∈ I ×ˢ Icc a 0
    · have hV : p.2 = 0 := le_antisymm hm.2.2 hp.2.1
      have hh := hjets 0 (by omega) p.1 hp.1
      have hvp : (p.1, (0 : ℝ)) = p := Prod.ext rfl hV.symm
      have hh' : fminus p = fplus p := by
        simpa only [Function.iterate_zero_apply, hvp] using hh
      exact (he1 hm).trans hh'
    · exact piecewise_eq_of_notMem _ _ _ hm
  refine ⟨f,he1,he2,?_⟩
  apply paste_closed_aux hI hInt ha hb k (hm.congr he1) (hp.congr he2)
  intro j hj u hu
  rw [iterate_partialV_congr j he1 ⟨hu,ha.le,le_rfl⟩,
    iterate_partialV_congr j he2 ⟨hu,le_rfl,hb.le⟩]
  exact hjets j hj u hu

end CriticalCollapse.B0ChainA
