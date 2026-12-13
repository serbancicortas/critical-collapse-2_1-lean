module

public import CriticalCollapse.Proofs.Mgp282.Carriers

@[expose] public section
namespace CriticalCollapse.Mgp282
open Set Filter Topology

/-- Graph node MG-PSI-REG#stepE (MASS-GAP L636–641): once the integrated
transport identity extends to a closed generator interval, the classical
transport derivative exists even at its endpoints, within that interval. -/
lemma transport_derivative_of_integrated {a b : ℝ} {g h : ℝ → ℝ}
    (_hab : a < b) (hh : ContinuousOn h (Icc a b))
    (hid : ∀ s ∈ Icc a b, g s - g a = ∫ t in a..s, h t) :
    ∀ s ∈ Icc a b, HasDerivWithinAt g (h s) (Icc a b) s := by
  intro s hs
  have : Fact (s ∈ Icc a b) := ⟨hs⟩
  have hsub : uIcc a s ⊆ Icc a b := by
    rw [uIcc_of_le hs.1]
    exact Icc_subset_Icc le_rfl hs.2
  have hd := intervalIntegral.integral_hasDerivWithinAt_right (s := Icc a b) (t := Icc a b)
    ((hh.mono hsub).intervalIntegrable)
    (hh.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc s) (hh s hs)
  have he : EqOn g (fun s => g a + ∫ t in a..s, h t) (Icc a b) := by
    intro s hs
    have hh := hid s hs
    linarith
  exact (hd.const_add (g a)).congr (fun t ht => he ht) (he hs)

/-- Graph node MG-PSI-REG (MASS-GAP L572): the square of the transported
jet has the source energy derivative g H if g' = H/2. -/
lemma transport_square {I : Set ℝ} {g H : ℝ → ℝ} {s : ℝ}
    (hg : HasDerivWithinAt g (H s / 2) I s) :
    HasDerivWithinAt (fun t => g t ^ 2) (g s * H s) I s := by
  convert hg.pow 2 using 1
  ring

end CriticalCollapse.Mgp282
