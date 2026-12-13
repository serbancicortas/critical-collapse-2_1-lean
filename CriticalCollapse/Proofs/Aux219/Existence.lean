module

public import CriticalCollapse.Proofs.C3xCont212.Collar

@[expose] public section
namespace CriticalCollapse.Aux219
open Set C3xCont212 LocRi191

/-- Graph node P:data-on-v-0-ext#aux-solution-existence-uniqueness
(main-2026-12-04.tex L.1951–1966): a backward development takes exactly the prescribed ingoing
and outgoing characteristic data, including at their common corner.
The triple order is `(r, log Omega squared, phi)`. -/
theorem dataOnV0Ext_auxSolution_traces {k : ℕ} {Λ uIn ε V₀ : ℝ}
    {XB XL : ℝ → ℝ × ℝ × ℝ}
    (h : RectangleData k uIn (-ε) 0 V₀ XB XL)
    (d : BackwardDevelopment k Λ (Geom.kR uIn (-ε) 0 V₀)
      (Geom.dataR uIn (-ε) 0 V₀) ∅ (fun _ => 0)
      (fun p => Real.exp (rectangleDatum (-ε) XB XL p).2.1)
      (fun p => (rectangleDatum (-ε) XB XL p).1)
      (fun p => (rectangleDatum (-ε) XB XL p).2.2)) :
    (∀ u ∈ Icc uIn (-ε), d.radius (u,0) = (XB u).1 ∧
      d.lapse (u,0) = Real.exp (XB u).2.1 ∧ d.scalar (u,0) = (XB u).2.2) ∧
    (∀ V ∈ Icc 0 V₀, d.radius (-ε,V) = (XL V).1 ∧
      d.lapse (-ε,V) = Real.exp (XL V).2.1 ∧ d.scalar (-ε,V) = (XL V).2.2) := by
  constructor
  · intro u hu
    have hp : (u,0) ∈ Geom.dataR uIn (-ε) 0 V₀ := Or.inr ⟨hu,rfl⟩
    have he : rectangleDatum (-ε) XB XL (u,0) = XB u := by
      by_cases hh : u = -ε
      · subst u
        simpa only [rectangleDatum,ite_true] using h.corner.symm
      · exact ite_eq_right hh
    exact ⟨by simpa only [he] using d.data.2.1 hp,
      by simpa only [he] using d.data.1 hp,
      by simpa only [he] using d.data.2.2 hp⟩
  · intro V hV
    have hp : (-ε,V) ∈ Geom.dataR uIn (-ε) 0 V₀ := Or.inl ⟨rfl,hV⟩
    have he : rectangleDatum (-ε) XB XL (-ε,V) = XL V := ite_eq_left rfl
    exact ⟨by simpa only [he] using d.data.2.1 hp,
      by simpa only [he] using d.data.1 hp,
      by simpa only [he] using d.data.2.2 hp⟩

/-- Graph node P:data-on-v-0-ext#aux-solution-existence-uniqueness
(main-2026-12-04.tex L.1966, L.1984): the completed characteristic data have a unique maximal
classical auxiliary solution in the backward quadrant. Its domain lies
in the exterior rectangle and contains a positive-width neighbourhood
of both entire data segments. Every backward development is its restriction;
every maximal one has the same domain and fields on that domain.

`RectangleData` is the landed source carrier (DR): within-interval
classical regularity, the two tangential Ray constraints, corner agreement,
and positive area radius. It contains no existence premise. The radius
ODE supplies the outgoing radius before this theorem is applied. -/
theorem dataOnV0Ext_auxSolutionExistenceUniqueness {k : ℕ} {Λ uIn ε V₀ : ℝ}
    {XB XL : ℝ → ℝ × ℝ × ℝ}
    (h : RectangleData k uIn (-ε) 0 V₀ XB XL) :
    ∃ m : BackwardDevelopment k Λ (Geom.kR uIn (-ε) 0 V₀)
      (Geom.dataR uIn (-ε) 0 V₀) ∅ (fun _ => 0)
      (fun p => Real.exp (rectangleDatum (-ε) XB XL p).2.1)
      (fun p => (rectangleDatum (-ε) XB XL p).1)
      (fun p => (rectangleDatum (-ε) XB XL p).2.2),
      IsDoubleNullSolution k Λ m.domain m.lapse m.radius m.scalar ∧
      m.domain ⊆ Icc uIn (-ε) ×ˢ Icc 0 V₀ ∧
      (∃ aL > 0, ∃ aB > 0,
        rectangleCollar uIn (-ε) 0 V₀ (-ε-aL) aB ⊆ m.domain) ∧
      (∀ u ∈ Icc uIn (-ε), m.radius (u,0) = (XB u).1 ∧
        m.lapse (u,0) = Real.exp (XB u).2.1 ∧ m.scalar (u,0) = (XB u).2.2) ∧
      (∀ V ∈ Icc 0 V₀, m.radius (-ε,V) = (XL V).1 ∧
        m.lapse (-ε,V) = Real.exp (XL V).2.1 ∧ m.scalar (-ε,V) = (XL V).2.2) ∧
      m.domain = backwardUnionDomain k Λ (Geom.kR uIn (-ε) 0 V₀)
        (Geom.dataR uIn (-ε) 0 V₀) ∅ (fun _ => 0)
        (fun p => Real.exp (rectangleDatum (-ε) XB XL p).2.1)
        (fun p => (rectangleDatum (-ε) XB XL p).1)
        (fun p => (rectangleDatum (-ε) XB XL p).2.2) ∧
      IsMaximalBackwardDevelopment m ∧
      (∀ d : BackwardDevelopment k Λ (Geom.kR uIn (-ε) 0 V₀)
        (Geom.dataR uIn (-ε) 0 V₀) ∅ (fun _ => 0)
        (fun p => Real.exp (rectangleDatum (-ε) XB XL p).2.1)
        (fun p => (rectangleDatum (-ε) XB XL p).1)
        (fun p => (rectangleDatum (-ε) XB XL p).2.2),
        d.domain ⊆ m.domain ∧ EqOn m.lapse d.lapse d.domain ∧
          EqOn m.radius d.radius d.domain ∧ EqOn m.scalar d.scalar d.domain) ∧
      (∀ d : BackwardDevelopment k Λ (Geom.kR uIn (-ε) 0 V₀)
        (Geom.dataR uIn (-ε) 0 V₀) ∅ (fun _ => 0)
        (fun p => Real.exp (rectangleDatum (-ε) XB XL p).2.1)
        (fun p => (rectangleDatum (-ε) XB XL p).1)
        (fun p => (rectangleDatum (-ε) XB XL p).2.2),
        IsMaximalBackwardDevelopment d → d.domain = m.domain ∧
          EqOn d.lapse m.lapse d.domain ∧ EqOn d.radius m.radius d.domain ∧
          EqOn d.scalar m.scalar d.domain) := by
  obtain ⟨aL,haL,aB,haB,d,hd,_⟩ := gtContR0 (Λ := Λ) h
  obtain ⟨_,m,hmU,hmMax,hmAll,hmUnique⟩ := gtContU_rectangle_of_nonempty d
  obtain ⟨hB,hL⟩ := dataOnV0Ext_auxSolution_traces h m
  refine ⟨m,m.solution,m.sub,?_,hB,hL,hmU,hmMax,hmAll,hmUnique⟩
  refine ⟨aL,haL,aB,haB,?_⟩
  have hc : rectangleCollar uIn (-ε) 0 V₀ (-ε-aL) aB = d.domain := by
    simpa only [zero_add] using hd.symm
  rw [hc]
  exact (hmAll d).1

end CriticalCollapse.Aux219
