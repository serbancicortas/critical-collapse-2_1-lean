module

public import CriticalCollapse.Proofs.Rm267.RootR

@[expose] public section
namespace CriticalCollapse.ExtOwnerD
open Set Geom LocRi191 C3xCont212

/-- Graph node P52P-TOP, classical regularity step: qualitative higher-class data on both edges and the radius/lapse
bounds of an existing full C2 development give the higher-class solution
on the same entire rectangle. The higher development is constructed from
bare edge data, compared by uniqueness, and continued by GT-CONT-R. -/
theorem higher_class_of_bounded_full_development {k : ℕ} {Λ a b T r₀ M : ℝ}
    {XB XL : ℝ → ℝ × ℝ × ℝ}
    (hdata : RectangleData k a b 0 T XB XL) (hΛ : Λ < 0)
    (d : BackwardDevelopment 2 Λ (kR a b 0 T) (dataR a b 0 T) ∅ (fun _ => 0)
      (fun p => Real.exp (rectangleDatum b XB XL p).2.1)
      (fun p => (rectangleDatum b XB XL p).1)
      (fun p => (rectangleDatum b XB XL p).2.2))
    (hfull : d.domain = kR a b 0 T) (hr₀ : 0 < r₀)
    (hbound : ∀ p ∈ kR a b 0 T, r₀ ≤ d.radius p ∧ d.lapse p ≤ M) :
    IsDoubleNullSolution k Λ (kR a b 0 T) d.lapse d.radius d.scalar := by
  obtain ⟨e,_,_,heCont⟩ := Rm267.gtContR_of_data hdata hΛ
  let e2 : BackwardDevelopment 2 Λ (kR a b 0 T) (dataR a b 0 T) ∅ (fun _ => 0)
      (fun p => Real.exp (rectangleDatum b XB XL p).2.1)
      (fun p => (rectangleDatum b XB XL p).1)
      (fun p => (rectangleDatum b XB XL p).2.2) :=
    { domain := e.domain, lapse := e.lapse, radius := e.radius, scalar := e.scalar,
      sub := e.sub, relativeOpen := e.relativeOpen, past := e.past, contains := e.contains,
      solution := gtContU_solution_two e.solution, data := e.data,
      positive := e.positive, centre := e.centre }
  have heq := gtContU_rectangle_overlap e2 d
  have hcompare : EqOn e.lapse d.lapse e.domain ∧
      EqOn e.radius d.radius e.domain ∧ EqOn e.scalar d.scalar e.domain := by
    refine ⟨?_,?_,?_⟩ <;> intro p hp
    · exact heq.1 ⟨hp,by rw [hfull]; exact e.sub hp⟩
    · exact heq.2.1 ⟨hp,by rw [hfull]; exact e.sub hp⟩
    · exact heq.2.2 ⟨hp,by rw [hfull]; exact e.sub hp⟩
  have hbp : IsBPast (kR a b 0 T) (kR a b 0 T) :=
    ⟨Subset.rfl,by intro p hp q hq _; exact hq⟩
  have hlocal : ∀ p ∈ e.domain ∩ kR a b 0 T, r₀ ≤ e.radius p ∧ e.lapse p ≤ M := by
    intro p hp
    rw [hcompare.1 hp.1,hcompare.2.1 hp.1]
    exact hbound p hp.2
  obtain ⟨hsub,hΩ,hr,hφ⟩ := heCont (kR a b 0 T) r₀ M (isCompact_kR a b 0 T) hbp hr₀ hlocal
  have hefull : e.domain = kR a b 0 T := subset_antisymm e.sub hsub
  rw [hefull] at hcompare
  have hd : IsDoubleNullSolution 2 Λ (kR a b 0 T) d.lapse d.radius d.scalar := by
    simpa only [hfull] using d.solution
  refine ⟨hdata.order,hd.2.1,?_,?_,?_,hd.2.2.2.2.2⟩
  · exact hΩ.congr hcompare.1.symm
  · exact hr.congr hcompare.2.1.symm
  · exact hφ.congr hcompare.2.2.symm

end CriticalCollapse.ExtOwnerD
