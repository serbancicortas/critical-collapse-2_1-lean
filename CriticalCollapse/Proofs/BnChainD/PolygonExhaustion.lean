module

public import CriticalCollapse.Proofs.Cext206.MixedGeometry
public import Mathlib

@[expose] public section

set_option autoImplicit false

namespace CriticalCollapse.BnChainD

open Set Filter Topology Bnc181

/--: the retained polygon with only its two
moving upper faces removed. The initial edge and centre are retained. -/
def bnc05OpenPolygon (a u X : ℝ) : Set (ℝ × ℝ) :=
  {p | a ≤ p.1 ∧ p.1 < u ∧ p.1 ≤ p.2 ∧ p.2 < X}

/--: a compact polygonal exhaustion, obtained
by moving both upper faces inward by (u-a)/(m+2). -/
def bnc05Exhaustion (a u X : ℝ) (m : ℕ) : Set (ℝ × ℝ) :=
  bnc04Domain a (u-(u-a)/((m:ℝ)+2)) (X-(u-a)/((m:ℝ)+2))

/-- Graph node BNC-05#compactness:
the actual closed polygons are compact, including their initial edge
and centre, without imposing strict inequalities on those faces. -/
theorem bnc05_polygon_compact (a u X : ℝ) : IsCompact (bnc04Domain a u X) := by
  have he : bnc04Domain a u X =
      (Icc a u ×ˢ Icc a X) ∩ {p : ℝ × ℝ | p.1 ≤ p.2} := by
    ext p
    simp only [bnc04Domain,mem_ofPred_eq,mem_inter_iff,mem_prod,mem_Icc]
    constructor
    · rintro ⟨h1,h2,h3,h4⟩
      exact ⟨⟨⟨h1,h2⟩,⟨h1.trans h3,h4⟩⟩,h3⟩
    · rintro ⟨⟨⟨h1,h2⟩,⟨_,h4⟩⟩,h3⟩
      exact ⟨h1,h2,h3,h4⟩
  rw [he]
  exact (isCompact_Icc.prod isCompact_Icc).inter_right
    (isClosed_le continuous_fst continuous_snd)

/-- Graph node BNC-05#compactness: every
compact subset of the retained polygon is eventually contained in
each moving polygon. Compact sets touching the initial edge or Gamma
are allowed. The proof uses maxima of both coordinates, so the
index is uniform over the compact set. -/
theorem bnc05_compact_eventually_in_polygons {a u X : ℝ}
    {un Xn : ℕ → ℝ} (hu : Tendsto un atTop (𝓝 u))
    (hX : Tendsto Xn atTop (𝓝 X))
    {Q : Set (ℝ × ℝ)} (hQ : IsCompact Q) (hsub : Q ⊆ bnc05OpenPolygon a u X) :
    ∀ᶠ n in atTop, Q ⊆ bnc04Domain a (un n) (Xn n) := by
  by_cases hne : Q.Nonempty
  · obtain ⟨p,hp,hmaxu⟩ := hQ.exists_isMaxOn hne continuous_fst.continuousOn
    obtain ⟨q,hq,hmaxX⟩ := hQ.exists_isMaxOn hne continuous_snd.continuousOn
    filter_upwards [hu.eventually (eventually_gt_nhds (hsub hp).2.1),
      hX.eventually (eventually_gt_nhds (hsub hq).2.2.2)] with n hnu hnX z hz
    exact ⟨(hsub hz).1,(hmaxu hz).trans hnu.le,(hsub hz).2.2.1,
      (hmaxX hz).trans hnX.le⟩
  · simp only [not_nonempty_iff_eq_empty] at hne
    simp [hne]

/-- Graph node BNC-05#compactness:
the explicit exhaustion consists of nondegenerate compact convex
polygons, increases to K0-minus, and eventually contains every compact
subset of K0-minus. In particular its members retain Gamma and the
initial edge rather than exhausting only the Euclidean interior. -/
theorem bnc05_exhaustion {a u X : ℝ} (hu : a < u) (hX : u < X) :
    (∀ m, IsCompact (bnc05Exhaustion a u X m) ∧
      Convex ℝ (bnc05Exhaustion a u X m) ∧
      UniqueDiffOn ℝ (bnc05Exhaustion a u X m) ∧
      bnc05Exhaustion a u X m ⊆ closure (interior (bnc05Exhaustion a u X m))) ∧
    Monotone (bnc05Exhaustion a u X) ∧
    (⋃ m, bnc05Exhaustion a u X m) = bnc05OpenPolygon a u X ∧
    ∀ Q : Set (ℝ × ℝ), IsCompact Q → Q ⊆ bnc05OpenPolygon a u X →
      ∀ᶠ m in atTop, Q ⊆ bnc05Exhaustion a u X m := by
  have hpos (m : ℕ) : 0 < (u-a)/((m:ℝ)+2) := by positivity
  have hsmall (m : ℕ) : (u-a)/((m:ℝ)+2) < u-a := by
    apply (div_lt_iff₀ (by positivity : 0 < (m:ℝ)+2)).mpr
    have hn : 0 ≤ (m:ℝ) := Nat.cast_nonneg m
    nlinarith
  have hl : Tendsto (fun m : ℕ => (u-a)/((m:ℝ)+2)) atTop (𝓝 0) := by
    have hi : Tendsto (fun m : ℕ => 1/((m:ℝ)+2)) atTop (𝓝 0) := by
      simpa [Function.comp_def,Nat.cast_add,add_assoc,show (1:ℝ)+1=2 by norm_num] using
        (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 1)
    simpa [div_eq_mul_inv] using tendsto_const_nhds.mul hi
  have hlimu : Tendsto (fun m : ℕ => u-(u-a)/((m:ℝ)+2)) atTop (𝓝 u) := by
    simpa using tendsto_const_nhds.sub hl
  have hlimX : Tendsto (fun m : ℕ => X-(u-a)/((m:ℝ)+2)) atTop (𝓝 X) := by
    simpa using tendsto_const_nhds.sub hl
  have hcompact (Q : Set (ℝ × ℝ)) (hQ : IsCompact Q)
      (hs : Q ⊆ bnc05OpenPolygon a u X) :
      ∀ᶠ m in atTop, Q ⊆ bnc05Exhaustion a u X m :=
    bnc05_compact_eventually_in_polygons hlimu hlimX hQ hs
  refine ⟨?_,?_,?_,hcompact⟩
  · intro m
    have hu' : a < u-(u-a)/((m:ℝ)+2) := by linarith [hsmall m]
    have hX' : u-(u-a)/((m:ℝ)+2) < X-(u-a)/((m:ℝ)+2) := by linarith
    exact ⟨bnc05_polygon_compact _ _ _,Cext206.bn17_convex _ _ _,
      Cext206.bn17_uniqueDiff hu' hX',Cext206.bn17_mem_closure_interior hu' hX'⟩
  · intro i j hij p hp
    have hd : (u-a)/((j:ℝ)+2) ≤ (u-a)/((i:ℝ)+2) := by
      exact div_le_div_of_nonneg_left (sub_nonneg.mpr hu.le) (by positivity)
        (by exact_mod_cast Nat.add_le_add_right hij 2)
    exact ⟨hp.1,by linarith [hp.2.1],hp.2.2.1,by linarith [hp.2.2.2]⟩
  · ext p
    constructor
    · intro hp
      obtain ⟨m,hm⟩ := mem_iUnion.mp hp
      exact ⟨hm.1,lt_of_le_of_lt hm.2.1 (by linarith [hpos m]),
        hm.2.2.1,lt_of_le_of_lt hm.2.2.2 (by linarith [hpos m])⟩
    · intro hp
      obtain ⟨m,hm⟩ := eventually_atTop.mp
        (hcompact {p} isCompact_singleton (singleton_subset_iff.mpr hp))
      exact mem_iUnion.mpr ⟨m,hm m le_rfl (mem_singleton p)⟩

/-- Graph node BNC-05#extension:
K0-minus is convex and dense in the actual closed polygon, including
the top-edge vertex. This establishes the geometry needed by the
one-sided extension argument. -/
theorem bnc05_polygon_dense {a u X : ℝ} (hu : a < u) (hX : u < X) :
    Convex ℝ (bnc05OpenPolygon a u X) ∧
      closure (bnc05OpenPolygon a u X) = bnc04Domain a u X := by
  have hconv : Convex ℝ (bnc05OpenPolygon a u X) := by
    rintro p hp q hq s t hs ht hst
    change a ≤ s*p.1+t*q.1 ∧ s*p.1+t*q.1 < u ∧
      s*p.1+t*q.1 ≤ s*p.2+t*q.2 ∧ s*p.2+t*q.2 < X
    refine ⟨?_,?_,add_le_add (mul_le_mul_of_nonneg_left hp.2.2.1 hs)
      (mul_le_mul_of_nonneg_left hq.2.2.1 ht),?_⟩
    · calc
        a = s*a+t*a := by rw [← add_mul,hst,one_mul]
        _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left hp.1 hs)
          (mul_le_mul_of_nonneg_left hq.1 ht)
    · exact (convex_Iio u) hp.2.1 hq.2.1 hs ht hst
    · exact (convex_Iio X) hp.2.2.2 hq.2.2.2 hs ht hst
  refine ⟨hconv,Subset.antisymm ?_ ?_⟩
  · apply closure_minimal (fun (p : ℝ × ℝ) (hp : p ∈ bnc05OpenPolygon a u X) =>
      show p ∈ bnc04Domain a u X from ⟨hp.1,hp.2.1.le,hp.2.2.1,hp.2.2.2.le⟩)
    exact (bnc05_polygon_compact a u X).isClosed
  · intro p hp
    let d (n : ℕ) : ℝ := 1/((n:ℝ)+2)
    let pn (n : ℕ) : ℝ × ℝ := (d n*a+(1-d n)*p.1,d n*a+(1-d n)*p.2)
    have hd : Tendsto d atTop (𝓝 0) := by
      simpa [d,Function.comp_def,Nat.cast_add,add_assoc,show (1:ℝ)+1=2 by norm_num] using
        (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 1)
    have hlim : Tendsto pn atTop (𝓝 p) := by
      have h1 := (hd.mul_const a).add (((tendsto_const_nhds (x := (1:ℝ))).sub hd).mul_const p.1)
      have h2 := (hd.mul_const a).add (((tendsto_const_nhds (x := (1:ℝ))).sub hd).mul_const p.2)
      simpa [pn] using h1.prodMk_nhds h2
    apply mem_closure_of_tendsto hlim
    apply Eventually.of_forall
    intro n
    have hdn : 0 < d n := by dsimp [d]; positivity
    have hd1 : d n ≤ 1 := by
      dsimp [d]
      apply (div_le_one (by positivity : 0 < (n:ℝ)+2)).mpr
      have hn : 0 ≤ (n:ℝ) := Nat.cast_nonneg n
      linarith
    change a ≤ d n*a+(1-d n)*p.1 ∧ d n*a+(1-d n)*p.1 < u ∧
      d n*a+(1-d n)*p.1 ≤ d n*a+(1-d n)*p.2 ∧ d n*a+(1-d n)*p.2 < X
    rcases hp with ⟨h1,h2,h3,h4⟩
    refine ⟨?_,?_,?_,?_⟩
    · nlinarith [mul_nonneg (sub_nonneg.mpr hd1) (sub_nonneg.mpr h1)]
    · nlinarith [mul_nonneg (sub_nonneg.mpr hd1) (sub_nonneg.mpr h2),mul_pos hdn (sub_pos.mpr hu)]
    · nlinarith [mul_nonneg (sub_nonneg.mpr hd1) (sub_nonneg.mpr h3)]
    · nlinarith [mul_nonneg (sub_nonneg.mpr hd1) (sub_nonneg.mpr h4),
        mul_pos hdn (sub_pos.mpr (hu.trans hX))]

end CriticalCollapse.BnChainD
