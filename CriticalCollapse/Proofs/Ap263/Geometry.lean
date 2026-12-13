module

public import CriticalCollapse.Proofs.Ap263.Basic
public import CriticalCollapse.Proofs.Gcc258.Geometry

@[expose] public section
namespace CriticalCollapse.Ap263
open Set Geom LocRi191

/-- Graph node GT-CONT-AP: intersections of backward
past domains are backward past. -/
theorem bPast_inter {K S P : Set (ℝ × ℝ)} (hS : IsBPast K S) (hP : IsBPast K P) :
    IsBPast K (S ∩ P) :=
  ⟨fun _ hp => hS.1 hp.1, fun p hp q hq hqp =>
    ⟨hS.2 p hp.1 q hq hqp,hP.2 p hp.2 q hq hqp⟩⟩

/-- Graph node GT-CONT-AP: the rectangle data edges
form a backward past set. -/
theorem dataR_bPast {u₁ u₂ v₁ v₂ : ℝ} (hu : u₁ ≤ u₂) (hv : v₁ ≤ v₂) : IsBPast (kR u₁ u₂ v₁ v₂) (dataR u₁ u₂ v₁ v₂) := by
  refine ⟨?_,?_⟩
  · intro p hp
    rcases hp with hp | hp
    · have he : p.1 = u₂ := hp.1
      exact ⟨⟨he ▸ hu,he.le⟩,hp.2⟩
    · have he : p.2 = v₁ := hp.2
      exact ⟨hp.1,⟨he.ge,he ▸ hv⟩⟩
  · intro p hp q hq hqp
    rcases hp with hp | hp
    · exact Or.inl ⟨le_antisymm hq.1.2 (by simpa only [mem_singleton_iff.mp hp.1] using hqp.1),hq.2⟩
    · exact Or.inr ⟨hq.1,le_antisymm (by simpa only [mem_singleton_iff.mp hp.2] using hqp.2) hq.2.1⟩

/-- Graph node GT-CONT-AP: source rectangle development
points are accumulated by interior points, discharging mixed-partial symmetry. -/
theorem rectangle_accumulation {D : Set (ℝ × ℝ)} {u₁ u₂ v₁ v₂ : ℝ}
    (hu : u₁ < u₂) (hv : v₁ < v₂)
    (ho : ∃ O, IsOpen O ∧ D = O ∩ kR u₁ u₂ v₁ v₂) :
    D ⊆ closure (interior D) := by
  obtain ⟨O,hO,rfl⟩ := ho
  have hi : (interior (kR u₁ u₂ v₁ v₂)).Nonempty := by
    rw [kR,interior_prod_eq,interior_Icc,interior_Icc]
    exact (nonempty_Ioo.mpr hu).prod (nonempty_Ioo.mpr hv)
  exact fun _ hp => GT03.mem_closure_interior_of_convex_inter_open
    ((convex_Icc u₁ u₂).prod (convex_Icc v₁ v₂)) hi hO hp

/-- Graph node GT-CONT-AP: the same accumulation
property on a relatively open mixed centre/cone development. -/
theorem mixed_accumulation {D : Set (ℝ × ℝ)} {u₁ uS X₂ : ℝ}
    (hu : u₁ < uS) (hv : uS < X₂)
    (ho : ∃ O, IsOpen O ∧ D = O ∩ kM u₁ uS X₂) :
    D ⊆ closure (interior D) := by
  have e : kM u₁ uS X₂ = {q : ℝ × ℝ |
      u₁ ≤ q.1 ∧ q.1 ≤ uS ∧ u₁ ≤ q.2 ∧ q.2 ≤ X₂ ∧ q.1 ≤ q.2} := by
    ext q
    constructor
    · rintro ⟨h1,h2,h3,h4⟩
      exact ⟨h1,h2,h1.trans h3,h4,h3⟩
    · rintro ⟨h1,h2,_,h4,h3⟩
      exact ⟨h1,h2,h3,h4⟩
  obtain ⟨O,hO,rfl⟩ := ho
  rw [e]
  exact fun _ hp => GT03.mem_closure_interior_triangleBox hu (hu.trans hv) (hu.trans hv) hO hp

end CriticalCollapse.Ap263
