module

public import CriticalCollapse.Model.IsDevelopment
public import CriticalCollapse.Proofs.GT03.Triangle

@[expose] public section
namespace CriticalCollapse.Ap263
open Set

/--: the open corner-plus-strip set U. -/
def cornerStripOpen (δ η : ℝ) : Set (ℝ × ℝ) :=
  {p | p.2 < δ} ∪ {p | p.1 < η ∧ δ / 2 < p.2}

/--: the corrected relatively open domain D'. -/
def cornerStripDomain (rIn δ η : ℝ) : Set (ℝ × ℝ) :=
  cornerStripOpen δ η ∩ domainOfDependence rIn

/-- Graph node GT-LE-OPEN: D' is relatively
open, is a past set, and contains the full initial cone. -/
theorem gtLeOpen_geometry {rIn δ η : ℝ} (hδ : 0 < δ) (hη : 0 < η) :
    (∃ U : Set (ℝ × ℝ), IsOpen U ∧ cornerStripDomain rIn δ η = U ∩ domainOfDependence rIn) ∧
    (∀ p ∈ cornerStripDomain rIn δ η, ∀ q ∈ domainOfDependence rIn,
      q.1 ≤ p.1 → q.2 ≤ p.2 → q ∈ cornerStripDomain rIn δ η) ∧
    initialCone rIn ⊆ cornerStripDomain rIn δ η := by
  have hO : IsOpen (cornerStripOpen δ η) :=
    (isOpen_lt continuous_snd continuous_const).union
      ((isOpen_lt continuous_fst continuous_const).inter (isOpen_lt continuous_const continuous_snd))
  refine ⟨⟨cornerStripOpen δ η,hO,rfl⟩,?_,?_⟩
  · intro p hp q hq hu hv
    refine ⟨?_,hq⟩
    rcases hp.1 with hp | hp
    · exact Or.inl (lt_of_le_of_lt hv hp)
    · by_cases hqv : q.2 < δ
      · exact Or.inl hqv
      · exact Or.inr ⟨lt_of_le_of_lt hu hp.1,by push Not at hqv; linarith⟩
  · intro p hp
    have hp0 : p.1 = 0 := hp.1
    have hpT : p ∈ domainOfDependence rIn := by
      exact ⟨by rw [hp0],by rw [hp0]; exact hp.2.1,hp.2.2⟩
    refine ⟨?_,hpT⟩
    by_cases hv : p.2 < δ
    · exact Or.inl hv
    · exact Or.inr ⟨by rw [hp0]; exact hη,by push Not at hv; linarith⟩

/-- Graph node GT-LE-OPEN: D' has unique
within-domain derivatives, inherited from the convex nondegenerate triangle. -/
theorem gtLeOpen_uniqueDiff {rIn : ℝ} (hr : 0 < rIn) (δ η : ℝ) :
    UniqueDiffOn ℝ (cornerStripDomain rIn δ η) := by
  have hT : UniqueDiffOn ℝ (domainOfDependence rIn) :=
    uniqueDiffOn_convex (GT03.convex_centreTriangle 0 (2*rIn))
      (GT03.interior_centreTriangle_nonempty (by linarith))
  have hO : IsOpen (cornerStripOpen δ η) :=
    (isOpen_lt continuous_snd continuous_const).union
      ((isOpen_lt continuous_fst continuous_const).inter (isOpen_lt continuous_const continuous_snd))
  simpa only [cornerStripDomain,inter_comm] using hT.inter hO

end CriticalCollapse.Ap263
