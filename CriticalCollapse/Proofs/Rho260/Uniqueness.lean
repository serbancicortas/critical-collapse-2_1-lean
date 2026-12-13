module

public import CriticalCollapse.Proofs.Rho254.Restrict
public import CriticalCollapse.Proofs.GtCore148.GT19

@[expose] public section
namespace CriticalCollapse.Rho260
open Set CentreExt GtCore148 GtMisc

/-- Graph node GT-CT-MAIN, uniqueness: two C2 regular-centre model developments of the
same scalar datum on the full restricted triangle agree everywhere. -/
theorem modelDevelopment_unique {Λ V : ℝ} {f : ℝ → ℝ}
    {Ω r φ Ω' r' φ' : ℝ × ℝ → ℝ}
    (h : IsDevelopment 2 Λ (V/2) f (centreTriangle 0 V) Ω r φ)
    (h' : IsDevelopment 2 Λ (V/2) f (centreTriangle 0 V) Ω' r' φ') :
    EqOn (fieldTuple Ω r φ) (fieldTuple Ω' r' φ') (centreTriangle 0 V) := by
  intro p hp
  have hcut : p.2 ≤ 2*(V/2) := by linarith [hp.2.2]
  exact gt19_domainOfDependence h h' (R := V/2) (fun _ _ => rfl) ⟨⟨hp,hp⟩,hcut⟩

end CriticalCollapse.Rho260
