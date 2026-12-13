module

public import CriticalCollapse.Proofs.Riasm275.MetricCartesianScalar
public import CriticalCollapse.Proofs.Riasm275.MetricLapseExpansion

@[expose] public section
namespace CriticalCollapse.Riasm275.MetricBridge
open Set Filter Topology

/-- Paper L751: the Cartesian radial covector, totalized by zero on
the axis. It is the differential of rho away from the axis. -/
noncomputable def cartesianRadialCovector (p : Fin 3 → ℝ) : (Fin 3 → ℝ) →L[ℝ] ℝ :=
  (p 1 / cartesianRadius p) • ContinuousLinearMap.proj 1 +
    (p 2 / cartesianRadius p) • ContinuousLinearMap.proj 2

/-- Graph node RIA-SG, regular-chart bridge (arXiv v1 L.810): the actual
Cartesian radius has the radial-unit-vector differential off the axis. -/
theorem cartesianRadius_hasFDeriv {p : Fin 3 → ℝ} (hp : cartesianRadius p ≠ 0) :
    HasFDerivAt cartesianRadius (cartesianRadialCovector p) p := by
  have hsq : p 1 ^ 2 + p 2 ^ 2 ≠ 0 := by
    intro h
    exact hp (by simp [cartesianRadius,h])
  have h1 : HasFDerivAt (𝕜 := ℝ) (fun q : Fin 3 → ℝ => q 1)
      (ContinuousLinearMap.proj 1) p := hasFDerivAt_apply 1 p
  have h2 : HasFDerivAt (𝕜 := ℝ) (fun q : Fin 3 → ℝ => q 2)
      (ContinuousLinearMap.proj 2) p := hasFDerivAt_apply 2 p
  have H := ((h1.pow 2).add (h2.pow 2)).sqrt hsq
  convert H using 1
  · rfl
  · ext X
    simp [cartesianRadialCovector,cartesianRadius,div_eq_mul_inv]
    ring

/-- Graph node RIA-SG, regular-chart bridge (arXiv v1 L.810): the first
Cartesian coordinate derivative of a lifted orbit-space field is its
time partial plus its radial partial times a radial unit component. All
source derivatives remain within the orbit domain. -/
theorem orbitLift_partial_off {D : Set (ℝ × ℝ)} {f : ℝ × ℝ → ℝ}
    {p : Fin 3 → ℝ} (_hp : p ∈ cartesianDomain D)
    (hE : UniqueDiffWithinAt ℝ (cartesianDomain D) p)
    (hf : DifferentiableWithinAt ℝ f D (cartesianOrbitPoint p))
    (h0 : cartesianRadius p ≠ 0) (l : Fin 3) :
    fderivWithin ℝ (fun q => f (cartesianOrbitPoint q)) (cartesianDomain D) p
      (Pi.single l 1) =
      (partialU D f (cartesianOrbitPoint p)+partialV D f (cartesianOrbitPoint p)) *
        (Pi.single l 1 : Fin 3 → ℝ) 0 +
      (partialV D f (cartesianOrbitPoint p)-partialU D f (cartesianOrbitPoint p)) *
        radialProjection p (Pi.single l 1) := by
  have hρ := cartesianRadius_hasFDeriv h0
  have horbit := ((hasFDerivAt_apply 0 p).sub hρ).prodMk
    ((hasFDerivAt_apply 0 p).add hρ)
  have H := (hf.hasFDerivWithinAt.comp p horbit.hasFDerivWithinAt
    (show MapsTo cartesianOrbitPoint (cartesianDomain D) D from fun _ h => h)).fderivWithin hE
  change fderivWithin ℝ (f ∘ cartesianOrbitPoint) (cartesianDomain D) p _ = _
  rw [H,ContinuousLinearMap.comp_apply,Calc.fderivWithin_eq_partials]
  simp [cartesianRadialCovector,radialProjection]
  ring

/-- Graph node RIA-SG, regular-chart bridge (arXiv v1 L.810,L817-L820):
a source field whose first jet vanishes on the centre lifts with the
same first derivative formula there. No derivative of the orbit map at
its nonsmooth axis is assumed. -/
theorem orbitLift_partial {D : Set (ℝ × ℝ)} {f : ℝ × ℝ → ℝ}
    (hE : UniqueDiffOn ℝ (cartesianDomain D)) (hf : DifferentiableOn ℝ f D)
    (haxis : ∀ t, (t,t) ∈ D → fderivWithin ℝ f D (t,t) = 0)
    {p : Fin 3 → ℝ} (hp : p ∈ cartesianDomain D) (l : Fin 3) :
    fderivWithin ℝ (fun q => f (cartesianOrbitPoint q)) (cartesianDomain D) p
      (Pi.single l 1) =
      (partialU D f (cartesianOrbitPoint p)+partialV D f (cartesianOrbitPoint p)) *
        (Pi.single l 1 : Fin 3 → ℝ) 0 +
      (partialV D f (cartesianOrbitPoint p)-partialU D f (cartesianOrbitPoint p)) *
        radialProjection p (Pi.single l 1) := by
  by_cases h0 : cartesianRadius p = 0
  · obtain ⟨hx,hy⟩ := coordinate_abs_le_radius p
    rw [h0] at hx hy
    have hx0 : p 1 = 0 := abs_nonpos_iff.mp hx
    have hy0 : p 2 = 0 := abs_nonpos_iff.mp hy
    have he : p = ![p 0,0,0] := by ext i; fin_cases i <;> simp [hx0,hy0]
    have horbit : cartesianOrbitPoint p = (p 0,p 0) := by simp [cartesianOrbitPoint,h0]
    have hpd : (p 0,p 0) ∈ D := by
      change cartesianOrbitPoint p ∈ D at hp
      simpa only [horbit] using hp
    have hfd := haxis (p 0) hpd
    have hder : HasFDerivWithinAt (𝕜 := ℝ) f 0 D (p 0,p 0) := by
      simpa only [hfd] using (hf _ hpd).hasFDerivWithinAt
    have H := (compose_orbit_zero hder).fderivWithin
      (by simpa only [← he] using hE p hp)
    rw [← he] at H
    rw [H,horbit]
    simp [partialU,partialV,hfd]
  · exact orbitLift_partial_off hp (hE _ hp) (hf _ hp) h0 l

/-- Graph node RIA-SG, regular-chart bridge (arXiv v1 L.810,L817-L820):
an orbit field with vanishing first axis jet lifts to a differentiable
Cartesian field on the whole chart domain. -/
theorem orbitLift_differentiable {D : Set (ℝ × ℝ)} {f : ℝ × ℝ → ℝ}
    (hf : DifferentiableOn ℝ f D)
    (haxis : ∀ t, (t,t) ∈ D → fderivWithin ℝ f D (t,t) = 0) :
    DifferentiableOn ℝ (fun p => f (cartesianOrbitPoint p)) (cartesianDomain D) := by
  intro p hp
  by_cases h0 : cartesianRadius p = 0
  · obtain ⟨hx,hy⟩ := coordinate_abs_le_radius p
    rw [h0] at hx hy
    have hx0 : p 1 = 0 := abs_nonpos_iff.mp hx
    have hy0 : p 2 = 0 := abs_nonpos_iff.mp hy
    have he : p = ![p 0,0,0] := by ext i; fin_cases i <;> simp [hx0,hy0]
    have hpd : (p 0,p 0) ∈ D := by
      change cartesianOrbitPoint p ∈ D at hp
      simpa [cartesianOrbitPoint,h0] using hp
    have hder : HasFDerivWithinAt (𝕜 := ℝ) f 0 D (p 0,p 0) := by
      simpa only [haxis (p 0) hpd] using (hf _ hpd).hasFDerivWithinAt
    simpa only [← he] using (compose_orbit_zero hder).differentiableWithinAt
  · have hρ := cartesianRadius_hasFDeriv h0
    have horbit := ((hasFDerivAt_apply 0 p).sub hρ).prodMk
      ((hasFDerivAt_apply 0 p).add hρ)
    exact (hf _ hp).comp p horbit.differentiableAt.differentiableWithinAt
      (show MapsTo cartesianOrbitPoint (cartesianDomain D) D from fun _ h => h)

/-- Graph node RIA-SG, regular-chart bridge (arXiv v1 L.810,L817-L820):
if the source Hessian vanishes at a centre point and its first jet
vanishes along the axis, every first Cartesian partial of its lift has
zero derivative there. This proves an actual iterated derivative. -/
theorem orbitLift_second_zero {D : Set (ℝ × ℝ)} {f : ℝ × ℝ → ℝ} {t : ℝ}
    (hD : UniqueDiffOn ℝ D) (hE : UniqueDiffOn ℝ (cartesianDomain D))
    (hf : ContDiffOn ℝ 2 f D) (hp : (t,t) ∈ D)
    (haxis : ∀ s, (s,s) ∈ D → fderivWithin ℝ f D (s,s) = 0)
    (hsecond : fderivWithin ℝ (fderivWithin ℝ f D) D (t,t) = 0)
    (l : Fin 3) :
    HasFDerivWithinAt (𝕜 := ℝ)
      (fun p => fderivWithin ℝ (fun q => f (cartesianOrbitPoint q))
        (cartesianDomain D) p (Pi.single l 1)) 0
      (cartesianDomain D) ![t,0,0] := by
  have hd := ((hf.fderivWithin hD (m := 1) (by norm_num)).differentiableOn one_ne_zero)
    (t,t) hp
  have hu : HasFDerivWithinAt (𝕜 := ℝ) (partialU D f) 0 D (t,t) := by
    have H := hd.hasFDerivWithinAt.clm_apply (hasFDerivWithinAt_const (1,0) (t,t) D)
    convert (show HasFDerivWithinAt (𝕜 := ℝ) _ 0 D (t,t) from by simpa [hsecond] using H) using 1
    rfl
  have hv : HasFDerivWithinAt (𝕜 := ℝ) (partialV D f) 0 D (t,t) := by
    have H := hd.hasFDerivWithinAt.clm_apply (hasFDerivWithinAt_const (0,1) (t,t) D)
    convert (show HasFDerivWithinAt (𝕜 := ℝ) _ 0 D (t,t) from by simpa [hsecond] using H) using 1
    rfl
  have htime := compose_orbit_zero (show HasFDerivWithinAt (𝕜 := ℝ) _ 0 D (t,t) from by simpa using hu.fun_add hv)
  have hrad := compose_orbit_zero (show HasFDerivWithinAt (𝕜 := ℝ) _ 0 D (t,t) from by simpa using hv.fun_sub hu)
  have hval : partialV D f (t,t)-partialU D f (t,t) = 0 := by
    simp [partialU,partialV,haxis t hp]
  have hrem := zero_derivative_mul_bounded hrad
    (by simpa [cartesianOrbitPoint,cartesianRadius] using hval)
    (fun p (_ : p ∈ cartesianDomain D) => radialProjection_bound p (Pi.single l 1))
  have H := (htime.mul_const ((Pi.single l 1 : Fin 3 → ℝ) 0)).add hrem
  have he : EqOn
      (fun p => fderivWithin ℝ (fun q => f (cartesianOrbitPoint q))
        (cartesianDomain D) p (Pi.single l 1))
      (fun p => (partialU D f (cartesianOrbitPoint p)+partialV D f (cartesianOrbitPoint p)) *
        (Pi.single l 1 : Fin 3 → ℝ) 0 +
        (partialV D f (cartesianOrbitPoint p)-partialU D f (cartesianOrbitPoint p)) *
          radialProjection p (Pi.single l 1)) (cartesianDomain D) :=
    fun _ h => orbitLift_partial hE (hf.differentiableOn (by norm_num)) haxis h l
  have hpE : ![t,0,0] ∈ cartesianDomain D := by
    simpa [cartesianDomain,cartesianOrbitPoint,cartesianRadius] using hp
  have HH : HasFDerivWithinAt (𝕜 := ℝ)
      (fun p => (partialU D f (cartesianOrbitPoint p)+partialV D f (cartesianOrbitPoint p)) *
        (Pi.single l 1 : Fin 3 → ℝ) 0 +
        (partialV D f (cartesianOrbitPoint p)-partialU D f (cartesianOrbitPoint p)) *
          radialProjection p (Pi.single l 1)) 0 (cartesianDomain D) ![t,0,0] := by
    convert H using 1; simp
  exact HH.congr he (he hpE)

end CriticalCollapse.Riasm275.MetricBridge
