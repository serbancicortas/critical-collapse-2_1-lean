module

public import Mathlib

@[expose] public section

namespace CriticalCollapse.SmallB151

open Set

/-- Abstract curvilinear triangle `{a ≤ x ≤ b, f x ≤ y ≤ V}` (the shape of `ℛ^II_{u,V}`,
arXiv v1 L.1553, with `f = V_𝒞` and `b = u_𝒞(V)`). -/
def curviTriangle (f : ℝ → ℝ) (a b V : ℝ) : Set (ℝ × ℝ) :=
  {q | a ≤ q.1 ∧ q.1 ≤ b ∧ f q.1 ≤ q.2 ∧ q.2 ≤ V}

theorem convex_curviTriangle {f : ℝ → ℝ} {a b V : ℝ} (hf : ConvexOn ℝ (Icc a b) f) :
    Convex ℝ (curviTriangle f a b V) := by
  intro x hx y hy s t hs ht hst
  obtain ⟨hxa, hxb, hxf, hxV⟩ := hx
  obtain ⟨hya, hyb, hyf, hyV⟩ := hy
  have hxm : x.1 ∈ Icc a b := ⟨hxa, hxb⟩
  have hym : y.1 ∈ Icc a b := ⟨hya, hyb⟩
  have hc := hf.2 hxm hym hs ht hst
  simp only [curviTriangle, mem_setOf_eq, Prod.fst_add, Prod.smul_fst, smul_eq_mul, Prod.snd_add,
    Prod.smul_snd]
  simp only [smul_eq_mul] at hc
  have ha : s * a + t * a = a := by rw [← add_mul, hst, one_mul]
  have hb : s * b + t * b = b := by rw [← add_mul, hst, one_mul]
  have hV : s * V + t * V = V := by rw [← add_mul, hst, one_mul]
  have h1 := mul_le_mul_of_nonneg_left hxa hs
  have h2 := mul_le_mul_of_nonneg_left hya ht
  have h3 := mul_le_mul_of_nonneg_left hxb hs
  have h4 := mul_le_mul_of_nonneg_left hyb ht
  have h5 := mul_le_mul_of_nonneg_left hxf hs
  have h6 := mul_le_mul_of_nonneg_left hyf ht
  have h7 := mul_le_mul_of_nonneg_left hxV hs
  have h8 := mul_le_mul_of_nonneg_left hyV ht
  refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith

theorem isClosed_curviTriangle {f : ℝ → ℝ} (hf : Continuous f) (a b V : ℝ) :
    IsClosed (curviTriangle f a b V) := by
  have h1 : IsClosed {q : ℝ × ℝ | a ≤ q.1} := isClosed_le continuous_const continuous_fst
  have h2 : IsClosed {q : ℝ × ℝ | q.1 ≤ b} := isClosed_le continuous_fst continuous_const
  have h3 : IsClosed {q : ℝ × ℝ | f q.1 ≤ q.2} :=
    isClosed_le (hf.comp continuous_fst) continuous_snd
  have h4 : IsClosed {q : ℝ × ℝ | q.2 ≤ V} := isClosed_le continuous_snd continuous_const
  have e : curviTriangle f a b V = (({q : ℝ × ℝ | a ≤ q.1} ∩ {q : ℝ × ℝ | q.1 ≤ b}) ∩
      {q : ℝ × ℝ | f q.1 ≤ q.2}) ∩ {q : ℝ × ℝ | q.2 ≤ V} := by
    ext q; simp [curviTriangle, and_assoc]
  rw [e]
  exact ((h1.inter h2).inter h3).inter h4

/-- The open core `{a < x < b, f x < y < V}` lies in the interior. -/
theorem interior_curviTriangle_nonempty {f : ℝ → ℝ} (hf : Continuous f) {a b V : ℝ}
    (hab : a < b) (hfm : f ((a + b) / 2) < V) :
    (interior (curviTriangle f a b V)).Nonempty := by
  let U : Set (ℝ × ℝ) := (({q : ℝ × ℝ | a < q.1} ∩ {q : ℝ × ℝ | q.1 < b}) ∩
      {q : ℝ × ℝ | f q.1 < q.2}) ∩ {q : ℝ × ℝ | q.2 < V}
  have hU : IsOpen U := by
    have h1 : IsOpen {q : ℝ × ℝ | a < q.1} := isOpen_lt continuous_const continuous_fst
    have h2 : IsOpen {q : ℝ × ℝ | q.1 < b} := isOpen_lt continuous_fst continuous_const
    have h3 : IsOpen {q : ℝ × ℝ | f q.1 < q.2} :=
      isOpen_lt (hf.comp continuous_fst) continuous_snd
    have h4 : IsOpen {q : ℝ × ℝ | q.2 < V} := isOpen_lt continuous_snd continuous_const
    exact ((h1.inter h2).inter h3).inter h4
  have hsub : U ⊆ curviTriangle f a b V := fun q hq => ⟨(hq.1.1.1 : a < q.1).le,
    (hq.1.1.2 : q.1 < b).le, (hq.1.2 : f q.1 < q.2).le, (hq.2 : q.2 < V).le⟩
  have hm : (((a + b) / 2, (f ((a + b) / 2) + V) / 2) : ℝ × ℝ) ∈ U := by
    refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩ <;> simp only [mem_setOf_eq] <;> linarith
  exact ⟨_, interior_maximal hsub hU hm⟩

theorem uniqueDiffOn_curviTriangle {f : ℝ → ℝ} (hf : Continuous f) {a b V : ℝ}
    (hconv : ConvexOn ℝ (Icc a b) f) (hab : a < b) (hfm : f ((a + b) / 2) < V) :
    UniqueDiffOn ℝ (curviTriangle f a b V) :=
  uniqueDiffOn_convex (convex_curviTriangle hconv) (interior_curviTriangle_nonempty hf hab hfm)

theorem subset_closure_interior_curviTriangle {f : ℝ → ℝ} (hf : Continuous f) {a b V : ℝ}
    (hconv : ConvexOn ℝ (Icc a b) f) (hab : a < b) (hfm : f ((a + b) / 2) < V) :
    curviTriangle f a b V ⊆ closure (interior (curviTriangle f a b V)) := by
  have hc := convex_curviTriangle (V := V) hconv
  have h := hc.closure_interior_eq_closure_of_nonempty_interior
    (interior_curviTriangle_nonempty hf hab hfm)
  rw [h, (isClosed_curviTriangle hf a b V).closure_eq]

end CriticalCollapse.SmallB151
