module

public import CriticalCollapse.Proofs.Ria279.Errors
public import CriticalCollapse.Proofs.Rie278.FrozenIntegrated

@[expose] public section
namespace CriticalCollapse.Ria279
open Set MeasureTheory DoubleNull CentreExt GarfExact LocRi191 Ri211

/-- Graph node P:main-proposition-region-i#improve-A1-error-bounds
(arXiv v1 L.1156–1164): source triangle integrals preserve pointwise equality
on their closed integration domain. -/
theorem improveA1_triangle_congr {u v : ℝ} (huv : u ≤ v)
    {f g : ℝ × ℝ → ℝ} (he : EqOn f g (centreTriangle u v)) :
    (∫ s in u..v, ∫ t in s..v, f (s,t)) = ∫ s in u..v, ∫ t in s..v, g (s,t) := by
  apply intervalIntegral.integral_congr
  intro s hs
  rw [uIcc_of_le huv] at hs
  apply intervalIntegral.integral_congr
  intro t ht
  rw [uIcc_of_le hs.2] at ht
  exact he ⟨hs.1,ht.1,ht.2⟩

/-- Graph node P:main-proposition-region-i#improve-A1-error-bounds
(arXiv v1 L.1156–1164): all scalar-error fluxes and source errors are unchanged
by replacing a function by its equal restriction to the derivative domain. -/
theorem improveA1_errors_congr {D : Set (ℝ × ℝ)} {f g r : ℝ × ℝ → ℝ}
    {c : ℝ} (he : EqOn f g D) {p : ℝ × ℝ} (hp : p ∈ D) :
    riaErrorI D r f p = riaErrorI D r g p ∧
      incomingII D r f c p = incomingII D r g c p ∧
      outgoingII1 D r f c p = outgoingII1 D r g c p ∧
      outgoingII2 D r f c p = outgoingII2 D r g c p := by
  have hu := partialU_congr he hp
  have hv := partialV_congr he hp
  simp only [riaErrorI,incomingII,outgoingII1,outgoingII2,hu,hv,and_self]

/-- Graph node P:main-proposition-region-i#improve-A1-error-bounds
(arXiv v1 L.1099,L1050,L1097): the frozen Garfinkle scalar gives exactly the
landed source flux, on every contained centre triangle. -/
theorem improveA1_energy_frozen {D : Set (ℝ × ℝ)} {φ : ℝ × ℝ → ℝ}
    {c : ℝ} (hD0 : D ⊆ garfinkleDomain) {p : ℝ × ℝ} (huv : p.1 ≤ p.2)
    (hT : centreTriangle p.1 p.2 ⊆ D) :
    energy D (fun q => φ q-garfinklePhi c q) p = energy D (fun q => φ q-phi c q) p := by
  have he : EqOn (fun q => φ q-garfinklePhi c q) (fun q => φ q-phi c q) D := by
    intro q hq
    change φ q-garfinklePhi c q = φ q-phi c q
    rw [GarfProv.phi_eq c (hD0 hq)]
  unfold energy
  congr 1
  · apply intervalIntegral.integral_congr
    intro t ht
    rw [uIcc_of_le huv] at ht
    exact congrArg (fun x : ℝ => x^2)
      (partialV_congr (p := (p.1,t)) he (hT ⟨le_rfl,ht.1,ht.2⟩))
  · apply intervalIntegral.integral_congr
    intro s hs
    rw [uIcc_of_le huv] at hs
    exact congrArg (fun x : ℝ => x^2)
      (partialU_congr (p := (s,p.2)) he (hT ⟨hs.1,hs.2,le_rfl⟩))

end CriticalCollapse.Ria279
