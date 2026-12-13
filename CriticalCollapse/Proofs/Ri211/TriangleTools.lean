module

public import CriticalCollapse.Proofs.Ri211.EnergySlicing

@[expose] public section
namespace CriticalCollapse.Ri211
open Set MeasureTheory CentreExt LocRi191

/-- Graph node RIA-ES: monotone integration of
continuous source majorants on the closed centre triangle. -/
theorem riaEs_triangle_mono {u v : ℝ} (huv : u ≤ v) {f g : ℝ × ℝ → ℝ}
    (hf : ContinuousOn f (centreTriangle u v)) (hg : ContinuousOn g (centreTriangle u v))
    (hle : ∀ p ∈ centreTriangle u v, f p ≤ g p) :
    (∫ s in u..v, ∫ t in s..v, f (s,t)) ≤ ∫ s in u..v, ∫ t in s..v, g (s,t) := by
  apply intervalIntegral.integral_mono_on huv (riaIe_inner_integrable huv hf) (riaIe_inner_integrable huv hg)
  intro s hs
  have hm : MapsTo (fun t => (s,t)) (Icc s v) (centreTriangle u v) := fun t ht => ⟨hs.1,ht.1,ht.2⟩
  exact intervalIntegral.integral_mono_on hs.2 ((hf.comp (by fun_prop) hm).intervalIntegrable_of_Icc hs.2)
    ((hg.comp (by fun_prop) hm).intervalIntegrable_of_Icc hs.2) (fun t ht => hle _ (hm ht))

/-- Graph node RIA-ES: numerical coefficients can
be extracted from the source iterated triangle integral. -/
theorem riaEs_triangle_const_mul (u v C : ℝ) (f : ℝ × ℝ → ℝ) :
    (∫ s in u..v, ∫ t in s..v, C*f (s,t)) = C*(∫ s in u..v, ∫ t in s..v, f (s,t)) := by
  simp_rw [intervalIntegral.integral_const_mul]

end CriticalCollapse.Ri211
