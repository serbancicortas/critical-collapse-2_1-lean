module

public import CriticalCollapse.Proofs.Riasm275.MetricLapseJet
public import CriticalCollapse.Proofs.Riasm275.MetricRadialDivision
public import CriticalCollapse.Proofs.Riasm275.MetricCartesianFactor

@[expose] public section
namespace CriticalCollapse.Riasm275.MetricBridge
open Set Filter Topology Ri211 Riabc272

/-- Graph node RIA-SG, regular-chart bridge (arXiv v1 L.810,L763-L769,
L817-L820): the actual Cartesian lapse remainder divided by rho has
zero first differential at the centre. This controls the differentiated
angular factor, including at the initial centre. -/
theorem lapseRemainder_div_first_zero_region {Λ c K uIn : ℝ} (hΛ : Λ < 0) (hc : 3/4 ≤ c^2)
    (hc1 : c^2 < 1) (hK : 0 < K) (huIn : uIn < 0)
    (hcut : |uIn| ≤ bootstrapThreshold Λ (c^2) K)
    {Ω r φ : ℝ × ℝ → ℝ}
    (hs : IsDoubleNullSolution 2 Λ (regionK (c^2) K uIn) Ω r φ)
    (hpos : ∀ p ∈ regionK (c^2) K uIn, p.1 < p.2 → 0 < r p)
    (hcentre : ∀ t, (t,t) ∈ regionK (c^2) K uIn → r (t,t) = 0 ∧
      partialV (regionK (c^2) K uIn) r (t,t) = 1/2 ∧
      Ω (t,t) = 1 ∧ φ (t,t) = phiCenterLog c t)
    {t : ℝ} (ht : t ∈ Ico uIn 0) :
    let D := regionK (c^2) K uIn
    let a := 2*partialU D φ (t,t)*partialV D φ (t,t)-Λ
    HasFDerivWithinAt (𝕜 := ℝ)
      (fun p => (Ω (cartesianOrbitPoint p)-(1+a*(p 1^2+p 2^2)))/cartesianRadius p)
      0 (cartesianDomain D) ![t,0,0] := by
  let D := regionK (c^2) K uIn
  let a := 2*partialU D φ (t,t)*partialV D φ (t,t)-Λ
  let F := fun q => Ω q-(1+a*radialCoordinate q^2)
  have hP1 := riaBc_threshold_p1 hΛ hc hc1 hK huIn hcut
  have hp : (t,t) ∈ D := riaSg_diagonal_mem (sq_nonneg c) hK huIn hP1 ht
  have hm : ContDiff ℝ 2 (fun q => 1+a*radialCoordinate q^2) := by
    unfold radialCoordinate
    fun_prop
  have hF : ContDiffOn ℝ 2 F D := hs.2.2.1.sub hm.contDiffOn
  obtain ⟨hU,hV⟩ := lapse_residual_partials hs.2.1 hs.2.2.1 a
  have hdata := riaBc_global_centerData hΛ hc hc1 hK huIn hcut hs hpos hcentre
  have hz (q : ℝ × ℝ) (hq : q ∈ D) : F (centreProjection q) = 0 := by
    have hpj := centreProjection_mem_region (sq_nonneg c) hK hq
    have hΩ := (hcentre ((q.1+q.2)/2) hpj).2.2.1
    simp [F,centreProjection,radialCoordinate,hΩ]
  have hdf (s : ℝ) (hsd : (s,s) ∈ D) : fderivWithin ℝ F D (s,s) = 0 := by
    obtain ⟨_,_,_,_,_,hu,hv⟩ := hdata.2 (s,s) hsd rfl
    rw [Calc.fderivWithin_eq_partials,hU hsd,hV hsd]
    simp [hu,hv,radialCoordinate]
  obtain ⟨h11,h12,h22⟩ := lapse_second_region hΛ hc hc1 hK huIn hcut hs hpos hcentre ht
  have h21 := Calc.partialV_partialU_comm hs.2.1
    (region_subset_closure_interior (sq_nonneg c) hK huIn hP1) hs.2.2.1 hp
  have hsecond : fderivWithin ℝ (fderivWithin ℝ F D) D (t,t) = 0 := by
    apply lapse_residual_second_zero hs.2.1 hs.2.2.1 hp
    · dsimp [a,D]; linarith
    · dsimp [a,D]; linarith
    · rw [h21]; dsimp [a,D]; linarith
    · dsimp [a,D]; linarith
  have H := compose_orbit_zero (radialQuotient_hasFDeriv_zero hs.2.1
    (convex_region (sq_nonneg c) hK.le) hF (fun q hq => hq.2.2.1)
    (fun q hq => centreProjection_mem_region (sq_nonneg c) hK hq) hz hp (hdf t hp) hsecond)
  convert H using 1
  funext p
  rw [radialQuotient_eq]
  have hρ : radialCoordinate (cartesianOrbitPoint p) = cartesianRadius p := by
    unfold radialCoordinate cartesianOrbitPoint
    ring
  simp only [F,hρ,cartesianRadius_sq]
  rfl

end CriticalCollapse.Riasm275.MetricBridge
