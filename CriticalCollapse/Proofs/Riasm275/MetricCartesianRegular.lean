module

public import CriticalCollapse.Proofs.Riasm275.MetricCartesianContinuous

@[expose] public section
namespace CriticalCollapse.Riasm275.MetricBridge
open Set

/-- Graph node RIA-SG, regular-chart bridge (arXiv v1 L.810): the actual
Cartesian chart metric is C² on the noncentral source domain, using
within-domain source regularity and the smooth positive radial chart. -/
theorem cartesianMetric_contDiff_offCentre {D : Set (ℝ × ℝ)} {Ω r : ℝ × ℝ → ℝ}
    (hΩ : ContDiffOn ℝ 2 Ω D) (hr : ContDiffOn ℝ 2 r D) (X Y : Fin 3 → ℝ) :
    ContDiffOn ℝ 2 (fun p => cartesianMetric Ω r p X Y)
      {p : Fin 3 → ℝ | p ∈ cartesianDomain D ∧ cartesianRadius p ≠ 0} := by
  let S := {p : Fin 3 → ℝ | p ∈ cartesianDomain D ∧ cartesianRadius p ≠ 0}
  have hsquare : ContDiffOn ℝ 2 (fun p : Fin 3 → ℝ => p 1^2+p 2^2) S := by fun_prop
  have hρ : ContDiffOn ℝ 2 cartesianRadius S := by
    apply hsquare.sqrt
    intro p hp h
    exact hp.2 (by simp [cartesianRadius,h])
  have h0 : ∀ p ∈ S, cartesianRadius p ≠ 0 := fun _ hp => hp.2
  have hi := hρ.inv h0
  have htime : ContDiffOn ℝ 2 (fun p : Fin 3 → ℝ => p 0) S := by fun_prop
  have horbit : ContDiffOn ℝ 2 cartesianOrbitPoint S := (htime.sub hρ).prodMk (htime.add hρ)
  have hm : MapsTo cartesianOrbitPoint S D := fun _ hp => hp.1
  have hA := hΩ.comp horbit hm
  have hR := hr.comp horbit hm
  have hB := (hR.mul hi).pow 2
  have hC := (hA.sub hB).mul (hi.pow 2)
  have hX : ContDiffOn ℝ 2 (fun p : Fin 3 → ℝ => p 1*X 1+p 2*X 2) S := by fun_prop
  have hY : ContDiffOn ℝ 2 (fun p : Fin 3 → ℝ => p 1*Y 1+p 2*Y 2) S := by fun_prop
  have H := (((hA.neg.mul (contDiffOn_const (c := X 0))).mul (contDiffOn_const (c := Y 0))).add
    (hB.mul (contDiffOn_const (c := X 1*Y 1+X 2*Y 2)))).add ((hC.mul hX).mul hY)
  have he : EqOn (fun p => cartesianMetric Ω r p X Y)
      (fun p => -Ω (cartesianOrbitPoint p)*X 0*Y 0+
        (r (cartesianOrbitPoint p)*(cartesianRadius p)⁻¹)^2*(X 1*Y 1+X 2*Y 2)+
        (Ω (cartesianOrbitPoint p)-(r (cartesianOrbitPoint p)*(cartesianRadius p)⁻¹)^2)*
          ((cartesianRadius p)⁻¹)^2*(p 1*X 1+p 2*X 2)*(p 1*Y 1+p 2*Y 2)) S := by
    intro p hp
    simp [cartesianMetric,hp.2,cartesianForm,div_eq_mul_inv]
  exact H.congr he

end CriticalCollapse.Riasm275.MetricBridge
