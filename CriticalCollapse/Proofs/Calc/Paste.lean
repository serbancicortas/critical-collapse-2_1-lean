module

public import CriticalCollapse.Proofs.Calc.PartialCalc
public import CriticalCollapse.Proofs.Calc.Schwarz

@[expose] public section

/-!
# B0-PASTE: gluing across `V = 0`

Source: L.377-383 (B0-PASTE, analysis lemma).

`C^k` on a closed or half-closed set is `ContDiffOn ℝ k` with within-set derivatives, and
the one-sided traces `∂_V^j f(u, 0^±)` are the iterated partials `partialV` within the two
closed half-strips.
-/

namespace CriticalCollapse.Calc

open Set Filter Topology

/-- On the common edge `V` of two product sets `I × J` and `I × J'`, the `u`-partials of two
functions that agree along the edge coincide. -/
theorem partialU_edge_eq {I J J' : Set ℝ} (hI : I.OrdConnected) (hInt : I.Nontrivial)
    {G G' : ℝ × ℝ → ℝ} {u V : ℝ} (hu : u ∈ I) (hV : V ∈ J) (hV' : V ∈ J')
    (hG : DifferentiableWithinAt ℝ G (I ×ˢ J) (u, V))
    (hG' : DifferentiableWithinAt ℝ G' (I ×ˢ J') (u, V))
    (heq : ∀ u' ∈ I, G (u', V) = G' (u', V)) :
    partialU (I ×ˢ J) G (u, V) = partialU (I ×ˢ J') G' (u, V) := by
  have h1 := hasDerivWithinAt_slice_partialU (p := (u, V)) hV hG
  have h2 := hasDerivWithinAt_slice_partialU (p := (u, V)) hV' hG'
  simp only at h1 h2
  have h2' : HasDerivWithinAt (fun s => G (s, V)) (partialU (I ×ˢ J') G' (u, V)) I u :=
    h2.congr (fun y hy => heq y hy) (heq u hu)
  exact (uniqueDiffOn_of_ordConnected hI hInt u hu).eq_deriv _ h1 h2'

/-- B0-PASTE in the nondegenerate case `a < 0 < b` (induction on the order). -/
theorem b0Paste_aux {I : Set ℝ} (hI : I.OrdConnected) (hInt : I.Nontrivial) {a b : ℝ}
    (ha : a < 0) (hb : 0 < b) (k : ℕ) :
    ∀ {f : ℝ × ℝ → ℝ}, ContDiffOn ℝ k f (I ×ˢ Ioc a 0) → ContDiffOn ℝ k f (I ×ˢ Ico 0 b) →
      (∀ j ≤ k, ∀ u ∈ I, (partialV (I ×ˢ Ioc a 0))^[j] f (u, 0) =
        (partialV (I ×ˢ Ico 0 b))^[j] f (u, 0)) →
      ContDiffOn ℝ k f (I ×ˢ Ioo a b) := by
  set s := I ×ˢ Ioc a 0 with hs_def
  set t := I ×ˢ Ico 0 b with ht_def
  set U := I ×ˢ Ioo a b with hU_def
  have hIint := interior_nonempty_of_ordConnected hI hInt
  have hsconv : Convex ℝ s := hI.convex.prod (convex_Ioc a 0)
  have htconv : Convex ℝ t := hI.convex.prod (convex_Ico 0 b)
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
        exact partialU_edge_eq hI hInt hxs.1 ⟨ha, le_rfl⟩ ⟨le_rfl, hb⟩ (hDs _ hxs) (hDt _ hxt)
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
    have h0s : ∀ u ∈ I, ((u, 0) : ℝ × ℝ) ∈ s := fun u hu => ⟨hu, ha, le_rfl⟩
    have h0t : ∀ u ∈ I, ((u, 0) : ℝ × ℝ) ∈ t := fun u hu => ⟨hu, le_rfl, hb⟩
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

/-- B0-PASTE: let `I` be a nondegenerate
interval (open, closed or half-closed; e.g. closed at `u_in`) and `k : ℕ`. If `f` is `C^k` on
`I × (a, 0]` and on `I × [0, b)` (one-sided, within-set derivatives), and the one-sided traces
`∂_V^j f(u, 0^-) = ∂_V^j f(u, 0^+)` agree for all `j ≤ k` and `u ∈ I`, then `f ∈ C^k(I × (a, b))`.

(`C^∞` gluing follows by applying this for every `k`, via `contDiffOn_infty`.) -/
theorem b0Paste_contDiffOn {I : Set ℝ} (hI : I.OrdConnected) (hInt : I.Nontrivial) {a b : ℝ}
    (k : ℕ) {f : ℝ × ℝ → ℝ}
    (hfs : ContDiffOn ℝ k f (I ×ˢ Ioc a 0)) (hft : ContDiffOn ℝ k f (I ×ˢ Ico 0 b))
    (htr : ∀ j ≤ k, ∀ u ∈ I, (partialV (I ×ˢ Ioc a 0))^[j] f (u, 0) =
      (partialV (I ×ˢ Ico 0 b))^[j] f (u, 0)) :
    ContDiffOn ℝ k f (I ×ˢ Ioo a b) := by
  by_cases ha : a < 0
  swap
  · exact hft.mono (prod_mono subset_rfl fun x hx => ⟨by linarith [hx.1], hx.2⟩)
  by_cases hb : 0 < b
  swap
  · exact hfs.mono (prod_mono subset_rfl fun x hx => ⟨hx.1, by linarith [hx.2]⟩)
  exact b0Paste_aux hI hInt ha hb k hfs hft htr

end CriticalCollapse.Calc
