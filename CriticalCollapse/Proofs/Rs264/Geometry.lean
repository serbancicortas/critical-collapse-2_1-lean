module

public import CriticalCollapse.Model.IsDevelopment
public import CriticalCollapse.Proofs.CentreExt.RhoTCoordinates

@[expose] public section
namespace CriticalCollapse.Rs264
open Set CentreExt

/-- The restart domain D' of,603–605:
the old domain together with the relatively open upper restart triangle. -/
def restartDomain (D : Set (ℝ × ℝ)) (R a b : ℝ) : Set (ℝ × ℝ) :=
  D ∪ (domainOfDependence R ∩ {p | a ≤ p.1 ∧ p.2 < b})

/-- Graph node GT-CT-RS: the old past
contains every point below the outgoing segment's top with u at most its vertex. -/
theorem gtCtRs_oldBelow {Λ R a l : ℝ} {d : ℝ → ℝ}
    {D : Set (ℝ × ℝ)} {Ω r φ : ℝ × ℝ → ℝ}
    (hd : IsDevelopment 2 Λ R d D Ω r φ)
    (hS : ∀ v ∈ Icc a (a+l), (a,v) ∈ D)
    (hl : 0 ≤ l) {p : ℝ × ℝ} (hp : p ∈ domainOfDependence R)
    (hu : p.1 ≤ a) (hv : p.2 ≤ a+l) : p ∈ D :=
  hd.2.2.2.1 (a,a+l) (hS _ ⟨by linarith,le_rfl⟩) p hp hu hv

/-- Graph node GT-CT-RS: the
extension domain is simply D union the full ambient truncation v<b. -/
theorem gtCtRs_domain_eq {Λ R a l b : ℝ} {d : ℝ → ℝ}
    {D : Set (ℝ × ℝ)} {Ω r φ : ℝ × ℝ → ℝ}
    (hd : IsDevelopment 2 Λ R d D Ω r φ)
    (hS : ∀ v ∈ Icc a (a+l), (a,v) ∈ D)
    (hl : 0 ≤ l) (hb : b ≤ a+l) :
    restartDomain D R a b = D ∪ (domainOfDependence R ∩ {p | p.2 < b}) := by
  ext p
  constructor
  · rintro (hp | ⟨hp,hu,hv⟩)
    · exact Or.inl hp
    · exact Or.inr ⟨hp,hv⟩
  · rintro (hp | ⟨hp,hv⟩)
    · exact Or.inl hp
    · by_cases hu : a ≤ p.1
      · exact Or.inr ⟨hp,hu,hv⟩
      · exact Or.inl (gtCtRs_oldBelow hd hS hl hp (le_of_not_ge hu) (hv.le.trans hb))

/-- Graph node GT-CT-RS: D' lies
in T, is relatively open and past in T, and contains the original cone and D. -/
theorem gtCtRs_domain {Λ R a l b : ℝ} {d : ℝ → ℝ}
    {D : Set (ℝ × ℝ)} {Ω r φ : ℝ × ℝ → ℝ}
    (hd : IsDevelopment 2 Λ R d D Ω r φ)
    (hS : ∀ v ∈ Icc a (a+l), (a,v) ∈ D)
    (hl : 0 ≤ l) (hb : b ≤ a+l) :
    let E := restartDomain D R a b
    D ⊆ E ∧ E ⊆ domainOfDependence R ∧
    (∃ U : Set (ℝ × ℝ), IsOpen U ∧ E = U ∩ domainOfDependence R) ∧
    (∀ p ∈ E, ∀ q ∈ domainOfDependence R, q.1 ≤ p.1 → q.2 ≤ p.2 → q ∈ E) ∧
    initialCone R ⊆ E := by
  dsimp only
  rw [gtCtRs_domain_eq hd hS hl hb]
  obtain ⟨U,hU,hDU⟩ := hd.2.2.1
  refine ⟨subset_union_left,union_subset hd.2.1 inter_subset_left,?_,?_,
    hd.2.2.2.2.1.trans subset_union_left⟩
  · refine ⟨U ∪ {p : ℝ × ℝ | p.2 < b},hU.union (isOpen_lt continuous_snd continuous_const),?_⟩
    rw [hDU]
    ext p
    simp only [mem_union,mem_inter_iff,mem_ofPred_eq]
    tauto
  · intro p hp q hq hu hv
    rcases hp with hp | ⟨hp,hpb⟩
    · exact Or.inl (hd.2.2.2.1 p hp q hq hu hv)
    · exact Or.inr ⟨hq,hv.trans_lt hpb⟩

/-- Graph node GT-CT-RS: a new
point of D' is strictly above the restart cone and strictly below its top. -/
theorem gtCtRs_newPoint {Λ R a l b : ℝ} {d : ℝ → ℝ}
    {D : Set (ℝ × ℝ)} {Ω r φ : ℝ × ℝ → ℝ}
    (hd : IsDevelopment 2 Λ R d D Ω r φ)
    (hS : ∀ v ∈ Icc a (a+l), (a,v) ∈ D)
    (hl : 0 ≤ l) (hb : b ≤ a+l)
    {p : ℝ × ℝ} (hp : p ∈ restartDomain D R a b) (hn : p ∉ D) :
    a < p.1 ∧ p.2 < b := by
  rcases hp with hp | ⟨hp,hu,hv⟩
  · exact False.elim (hn hp)
  · refine ⟨lt_of_not_ge ?_,hv⟩
    intro hpa
    exact hn (gtCtRs_oldBelow hd hS hl hp hpa (hv.le.trans hb))

end CriticalCollapse.Rs264
