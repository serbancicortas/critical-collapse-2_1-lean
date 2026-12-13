module

public import CriticalCollapse.Proofs.Riasm275.MetricOrbitDifferential
public import CriticalCollapse.Proofs.Riasm275.MetricRadialDivision

@[expose] public section
namespace CriticalCollapse.Riasm275.MetricBridge
open Set Filter Topology

/-- Graph node RIA-SG, regular-chart bridge (arXiv v1 L.810): a divided
radial remainder is differentiable on the source domain when its
removable axis differentials have been established. -/
theorem radialQuotient_differentiable {D : Set (ℝ × ℝ)} {f : ℝ × ℝ → ℝ}
    (hf : DifferentiableOn ℝ f D)
    (ha : ∀ t, (t,t) ∈ D → HasFDerivWithinAt (𝕜 := ℝ) (radialQuotient f) 0 D (t,t)) :
    DifferentiableOn ℝ (radialQuotient f) D := by
  intro q hq
  by_cases h0 : radialCoordinate q = 0
  · have he : q = (q.1,q.1) := by
      have h : q.1 = q.2 := by unfold radialCoordinate at h0; linarith
      ext <;> simp [h]
    simpa only [← he] using (ha q.1 (by simpa only [← he] using hq)).differentiableWithinAt
  · have hρ := (radialCoordinate_hasFDeriv q).differentiableAt.differentiableWithinAt (s := D)
    have H := (hf q hq).mul (hρ.inv h0)
    convert H using 1
    funext z
    simp [radialQuotient_eq,div_eq_mul_inv]

/-- Graph node RIA-SG, regular-chart bridge (arXiv v1 L.810): the two
frozen null derivatives of a divided radial remainder have the usual
quotient formulas, including their removable zero-axis values. -/
theorem radialQuotient_partials {D : Set (ℝ × ℝ)} {f : ℝ × ℝ → ℝ}
    (hD : UniqueDiffOn ℝ D) (hf : DifferentiableOn ℝ f D)
    (ha : ∀ t, (t,t) ∈ D → HasFDerivWithinAt (𝕜 := ℝ) (radialQuotient f) 0 D (t,t)) :
    EqOn (partialU D (radialQuotient f))
      (fun q => partialU D f q/radialCoordinate q+f q/(2*radialCoordinate q^2)) D ∧
    EqOn (partialV D (radialQuotient f))
      (fun q => partialV D f q/radialCoordinate q-f q/(2*radialCoordinate q^2)) D := by
  have H (q : ℝ × ℝ) (hq : q ∈ D) (i : Fin 3) (hi : i ≠ 2) :
      coordinatePartial D i (radialQuotient f) q =
        coordinatePartial D i f q/radialCoordinate q-
          f q/radialCoordinate q^2*coordinatePartial D i radialCoordinate q := by
    by_cases h0 : radialCoordinate q = 0
    · have he : q = (q.1,q.1) := by
        have h : q.1 = q.2 := by unfold radialCoordinate at h0; linarith
        ext <;> simp [h]
      have hfd := (ha q.1 (by simpa only [← he] using hq)).fderivWithin
        (by simpa only [← he] using hD q hq)
      rw [← he] at hfd
      fin_cases i <;> simp [coordinatePartial,partialU,partialV,hfd,h0]
    · have hρ := (radialCoordinate_hasFDeriv q).differentiableAt.differentiableWithinAt (s := D)
      have hinv : DifferentiableWithinAt ℝ (fun z => (radialCoordinate z)⁻¹) D q := hρ.inv h0
      have he : EqOn (radialQuotient f) (fun z => f z*(radialCoordinate z)⁻¹) D := by
        intro z _
        simp [radialQuotient_eq,div_eq_mul_inv]
      rw [coordinatePartial_congr he hq i,coordinatePartial_mul (hD q hq) (hf q hq) hinv i,
        coordinatePartial_inv (hD q hq) hρ h0 i]
      field_simp
      ring
  constructor
  · intro q hq
    have h := H q hq 0 (by decide)
    rw [coordinatePartial_radial (hD q hq)] at h
    simp only [coordinatePartial,↓reduceIte] at h
    convert h using 1; ring
  · intro q hq
    have h := H q hq 1 (by decide)
    rw [coordinatePartial_radial (hD q hq)] at h
    simp only [coordinatePartial,show (1 : Fin 3) ≠ 0 by decide,↓reduceIte] at h
    convert h using 1; ring

/-- Graph node RIA-SG, regular-chart bridge (arXiv v1 L.810,L807-L823):
the divided radius remainder has zero actual Cartesian second derivative
when its three divided source first-partial remainders have zero first
derivative. These are explicit analytic helper inputs, not node premises. -/
theorem orbitQuotient_second_zero {D : Set (ℝ × ℝ)} {f : ℝ × ℝ → ℝ} {t : ℝ}
    (hD : UniqueDiffOn ℝ D) (hE : UniqueDiffOn ℝ (cartesianDomain D))
    (hf : DifferentiableOn ℝ f D) (hp : (t,t) ∈ D)
    (ha : ∀ s, (s,s) ∈ D → HasFDerivWithinAt (𝕜 := ℝ) (radialQuotient f) 0 D (s,s))
    (hU : HasFDerivWithinAt (𝕜 := ℝ) (radialQuotient (partialU D f)) 0 D (t,t))
    (hV : HasFDerivWithinAt (𝕜 := ℝ) (radialQuotient (partialV D f)) 0 D (t,t))
    (hF : HasFDerivWithinAt (𝕜 := ℝ) (fun q => f q/radialCoordinate q^2) 0 D (t,t))
    (l : Fin 3) :
    HasFDerivWithinAt (𝕜 := ℝ)
      (fun p => fderivWithin ℝ (fun q => radialQuotient f (cartesianOrbitPoint q))
        (cartesianDomain D) p (Pi.single l 1)) 0 (cartesianDomain D) ![t,0,0] := by
  have hqdiff : DifferentiableOn ℝ (radialQuotient f) D := by
    intro q hq
    by_cases h0 : radialCoordinate q = 0
    · have he : q = (q.1,q.1) := by
        have h : q.1 = q.2 := by unfold radialCoordinate at h0; linarith
        ext <;> simp [h]
      simpa only [← he] using (ha q.1 (by simpa only [← he] using hq)).differentiableWithinAt
    · have hρ := (radialCoordinate_hasFDeriv q).differentiableAt.differentiableWithinAt (s := D)
      have H := (hf q hq).mul (hρ.inv h0)
      convert H using 1
      funext z
      simp [radialQuotient_eq,div_eq_mul_inv]
  have hqaxis (s : ℝ) (hs : (s,s) ∈ D) : fderivWithin ℝ (radialQuotient f) D (s,s) = 0 :=
    (ha s hs).fderivWithin (hD (s,s) hs)
  obtain ⟨hu,hv⟩ := radialQuotient_partials hD hf ha
  have hsum : HasFDerivWithinAt (𝕜 := ℝ)
      (fun q => partialU D (radialQuotient f) q+partialV D (radialQuotient f) q) 0 D (t,t) := by
    have H : HasFDerivWithinAt (𝕜 := ℝ)
        (fun q => radialQuotient (partialU D f) q+radialQuotient (partialV D f) q) 0 D (t,t) := by
      convert hU.fun_add hV using 1; simp
    have he : EqOn
        (fun q => partialU D (radialQuotient f) q+partialV D (radialQuotient f) q)
        (fun q => radialQuotient (partialU D f) q+radialQuotient (partialV D f) q) D := by
      intro q hq
      dsimp only
      rw [hu hq,hv hq,radialQuotient_eq,radialQuotient_eq]
      ring
    exact H.congr he (he hp)
  have hdiff : HasFDerivWithinAt (𝕜 := ℝ)
      (fun q => partialV D (radialQuotient f) q-partialU D (radialQuotient f) q) 0 D (t,t) := by
    have H : HasFDerivWithinAt (𝕜 := ℝ)
        (fun q => radialQuotient (partialV D f) q-radialQuotient (partialU D f) q-
          f q/radialCoordinate q^2) 0 D (t,t) := by
      convert (hV.fun_sub hU).fun_sub hF using 1; simp
    have he : EqOn
        (fun q => partialV D (radialQuotient f) q-partialU D (radialQuotient f) q)
        (fun q => radialQuotient (partialV D f) q-radialQuotient (partialU D f) q-
          f q/radialCoordinate q^2) D := by
      intro q hq
      dsimp only
      rw [hu hq,hv hq,radialQuotient_eq,radialQuotient_eq]
      simp only [div_eq_mul_inv,mul_inv_rev]
      ring
    exact H.congr he (he hp)
  have ht := compose_orbit_zero hsum
  have hr := compose_orbit_zero hdiff
  have hval : (fun p => partialV D (radialQuotient f) (cartesianOrbitPoint p)-
      partialU D (radialQuotient f) (cartesianOrbitPoint p)) ![t,0,0] = 0 := by
    simp [cartesianOrbitPoint,cartesianRadius,partialU,partialV,hqaxis t hp]
  have hrem := zero_derivative_mul_bounded hr hval
    (fun p (_ : p ∈ cartesianDomain D) => radialProjection_bound p (Pi.single l 1))
  have HH : HasFDerivWithinAt (𝕜 := ℝ)
      (fun p => (partialU D (radialQuotient f) (cartesianOrbitPoint p)+
          partialV D (radialQuotient f) (cartesianOrbitPoint p))*(Pi.single l 1 : Fin 3 → ℝ) 0+
        (partialV D (radialQuotient f) (cartesianOrbitPoint p)-
          partialU D (radialQuotient f) (cartesianOrbitPoint p))*radialProjection p (Pi.single l 1))
      0 (cartesianDomain D) ![t,0,0] := by
    convert (ht.mul_const ((Pi.single l 1 : Fin 3 → ℝ) 0)).add hrem using 1; simp
  have he := fun p (hpd : p ∈ cartesianDomain D) => orbitLift_partial hE hqdiff hqaxis hpd l
  have hpE : ![t,0,0] ∈ cartesianDomain D := by
    simpa [cartesianDomain,cartesianOrbitPoint,cartesianRadius] using hp
  exact HH.congr he (he _ hpE)

end CriticalCollapse.Riasm275.MetricBridge
